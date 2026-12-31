module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Setup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.RegularityCalculusForRawFields
public import OAI.Analysis.Calculus.InverseFunction.CompactPerturbation
public import OAI.Analysis.Calculus.JointSpatial.ParametricInverse
public import OAI.Analysis.Calculus.JetBounds.Inverse
public import OAI.Analysis.VectorCalculus.Pullback
public import OAI.Analysis.VectorCalculus.TimeDerivative
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices
public import OAI.Analysis.Calculus.JetBounds.Taylor
public import OAI.Analysis.Calculus.JetBounds.HolderComposition
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton

/-!
# Moving-label calculus for the viscous chamber solver

Fields that are `Good` (qualitative regularity);
label maps (`Moves`): in particular inversion,
changing frames for one- and two-forms,
and the physical Leray projection in moved coordinates.
We also develop the elementary calculus of support in
the label wall (`Wall.Kept`), estimates on the `Wall`
cutoff functions and qualitative preservation of `Good`
by potentials on uniformly supported data.

For inversion, `SpatialContDiffOn` on the right-time topology gives derivative
continuity. We adjoin derivative bounds (uniform on spatial compacta)
by inverse jet estimates. This also works in the presence of auxiliary
parameters — invert a triangular map.

* `Moves.bijective`, `.good_inv`, `.carry_apply`, `.good_carry`,
  `.good_placed`
* `Good.inv_joint` for parameters
* Also convenience `Good` lemmas for vectors and matrices.
-/

open OAI.Analysis.Calculus.InverseFunction OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public section
open Filter Set Metric Function
open scoped Topology ContDiff Analysis.NormEstimates.FastNormed FastVector

namespace PressureFeedback.ChamberPackets

/-! ## Inversion -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The input for bounding inverse-map derivatives is a bound on
the inverse matrices: qualitative version. -/
lemma good_inverse {f g : ℝ → E → E} (hf : Good f)
    (hl : ∀ t, LeftInverse (g t) (f t)) (hr : ∀ t, RightInverse (g t) (f t))
    (hm : ∀ K, IsCompact K → ∃ L, IsCompact L ∧ ∀ t, MapsTo (g t) K L)
    (hi : ∀ t x, (fderiv ℝ (f t) x).IsInvertible)
    (hu : Good (fun t x => (fderiv ℝ (f t) x).inverse)) :
    Good g := by
  have hc : SpatialContDiffOn ∞ (fun t : TimeR => g t.time) (univ ×ˢ univ) :=
    hf.cxROn.cx.inverse (by simp) le_rfl isOpen_univ isOpen_univ
      (fun _ _ y _ => ⟨trivial, hr _ y⟩) (fun _ _ _ _ => hi _ _)
      fun _ _ => (hl _).injective.injOn
  refine .of_cxROn ⟨hc, ?_⟩
  intro K _ hk k
  obtain ⟨L, hL, h⟩ := hm K hk
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨I, hI⟩ := hu.bdd₀ hL
  obtain ⟨J, hJ⟩ := hf.jet k 1 1 hL
  refine ⟨C + (max 2 (max I J)) ^ (6*k), fun t _ x hx => ?_⟩
  have hx' := h t.time hx
  exact (((hJ _ _ hx').weaken (le_max_of_le_right (le_max_right I _))).rightInverse_unit
    (((hc.contDiff (mem_univ t)).of_le (nat_le_infty k)).contDiffAt)
    (Eventually.of_forall (hr _)) (hi _ _).inverse_apply_self
    (le_max_of_le_right (le_max_of_le_left (hI _ _ hx'))) (le_max_left ..)).weaken
    (add_le_add_left (hC _ hx') _)

private lemma invertible_triangular (A : E × F →L[ℝ] E × F)
    (h : ContinuousLinearMap.snd ℝ E F ∘L A = ContinuousLinearMap.snd ℝ E F)
    (hi : ((ContinuousLinearMap.fst ℝ E F ∘L A) ∘L
      ContinuousLinearMap.inl ℝ E F).IsInvertible) :
    A.IsInvertible := by
  suffices hj : Injective A.toLinearMap by
    exact ⟨(LinearEquiv.ofBijective _ ⟨hj, LinearMap.injective_iff_surjective.mp hj⟩)
      |>.toContinuousLinearEquiv, rfl⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ (ha : A (x, y) = 0)
  have : y = 0 := by simpa [ha] using DFunLike.congr_fun h.symm (x, y)
  subst y
  exact Prod.ext (hi.injective (by rw [show (0 : E × F).1 = 0 from rfl, map_zero]; simp [ha])) rfl

lemma Good.inverse_of_closed {f g : ℝ → E → E} (hf : Good f)
    (hl : ∀ t, LeftInverse (g t) (f t)) (hr : ∀ t, RightInverse (g t) (f t))
    (hm : ∀ K, IsCompact K → ∃ L, IsCompact L ∧ ∀ t, MapsTo (g t) K L)
    {S : Set (E →L[ℝ] E)} (hc : IsClosed S) (hs : ∀ t x, _root_.fderiv ℝ (f t) x ∈ S)
    (hi : ∀ A ∈ S, A.IsInvertible) : Good g :=
  good_inverse hf hl hr hm (fun t x => hi _ (hs t x))
    (hf.fderiv.postAt hc hs fun _ ha => (hi _ ha).contDiffAt_map_inverse)

lemma Good.clm_inverse {d : ℕ} {f : ℝ → E → Mat d d ℝ} (hf : Good f)
    {c : ℝ} (hc : 0 < c) (hm : ∀ t x, c ≤ (f t x).det) :
    Good (fun t x => (f t x).inverse) :=
  hf.postAt (isClosed_le continuous_const ContinuousLinearMap.continuous_det) hm
    fun _ ha => (mat_isInvertible.mpr (hc.trans_le ha).ne').contDiffAt_map_inverse

end

lemma label_bijective {X : R3 → R3} (hx : ContDiff ℝ ∞ X)
    (hi : ∀ x, (fderiv ℝ X x).det ≠ 0)
    {r : ℝ} (he : ∀ x, r < ‖x‖ → X x = x) : Bijective X :=
  bijective_compact_local hx (by simp) (fun x => mat_isInvertible.mpr (hi x))
    (isCompact_closedBall 0 r) fun x h => he x (by simpa using h)

namespace Moves

variable {X : ℝ → R3 → R3}

lemma det_pos (hx : Moves X) (t x) : 0 < (fderiv ℝ (X t) x).det := by
  obtain ⟨_, hc, h⟩ := hx.pos
  exact hc.trans_le (h t x)

lemma bijective (hx : Moves X) (t) : Bijective (X t) := by
  obtain ⟨_, h⟩ := hx.outer
  exact label_bijective (hx.good.smooth t) (fun x => (hx.det_pos t x).ne') (h t)

lemma isInvertible (hx : Moves X) (t x) : (fderiv ℝ (X t) x).IsInvertible :=
  mat_isInvertible.mpr (hx.det_pos t x).ne'

lemma left (hx : Moves X) (t) : LeftInverse (invFun (X t)) (X t) :=
  leftInverse_invFun (hx.bijective t).injective

lemma right (hx : Moves X) (t) : RightInverse (invFun (X t)) (X t) :=
  rightInverse_invFun (hx.bijective t).surjective

lemma inv_apply (hx : Moves X) (t x) : invFun (X t) (X t x) = x := hx.left t x

lemma apply_inv (hx : Moves X) (t x) : X t (invFun (X t) x) = x := hx.right t x

lemma inv_eq (hx : Moves X) {t x} (h : X t x = x) : invFun (X t) x = x := by
  simpa only [h] using hx.inv_apply t x

lemma inv_mem_union (hx : Moves X) {t r} (he : ∀ x, r < ‖x‖ → X t x = x)
    {K : Set R3} : MapsTo (invFun (X t)) K (K ∪ closedBall 0 r) := by
  intro y hy
  rcases lt_or_ge r ‖invFun (X t) y‖ with h | h
  · rw [← he _ h, hx.apply_inv]
    exact .inl hy
  · exact .inr (mem_closedBall_zero_iff.mpr h)

lemma good_inverse_jac (hx : Moves X) :
    Good (fun t x => (fderiv ℝ (X t) x).inverse) := by
  obtain ⟨_, hc, h⟩ := hx.pos
  exact hx.good.fderiv.clm_inverse hc h

lemma good_inv (hx : Moves X) : Good (fun t => invFun (X t)) := by
  refine good_inverse hx.good hx.left hx.right ?_ hx.isInvertible hx.good_inverse_jac
  obtain ⟨r, he⟩ := hx.outer
  exact fun _ hk => ⟨_, hk.union (isCompact_closedBall 0 r), fun t => hx.inv_mem_union (he t)⟩

lemma fderiv_inv_apply (hx : Moves X) (t x) :
    fderiv ℝ (invFun (X t)) (X t x) = (fderiv ℝ (X t) x).inverse := by
  have h := fderiv_comp x (hx.good_inv.diff t _) (hx.good.diff t x)
  rw [(hx.left t).id, fderiv_id] at h
  conv => lhs; rw [← ContinuousLinearMap.comp_id (fderiv ..),
    ← (hx.isInvertible t x).self_comp_inverse,
    ← ContinuousLinearMap.comp_assoc, ← h, ContinuousLinearMap.id_comp]

lemma fderiv_inv (hx : Moves X) (t y) :
    fderiv ℝ (invFun (X t)) y = (fderiv ℝ (X t) (invFun (X t) y)).inverse := by
  simpa [hx.apply_inv] using hx.fderiv_inv_apply t (invFun (X t) y)

lemma good_det (hx : Moves X) :
    Good (fun t x => (fderiv ℝ (X t) x).det) := hx.good.fderiv.post contDiff_det

lemma inv_outer (hx : Moves X) : ∃ r, ∀ t x, r < ‖x‖ → invFun (X t) x = x := by
  obtain ⟨r, h⟩ := hx.outer
  exact ⟨r, fun t x hx' => hx.inv_eq (h t x hx')⟩

lemma inv (hx : Moves X) : Moves (fun t => invFun (X t)) := by
  refine ⟨hx.good_inv, hx.inv_outer, ?_⟩
  obtain ⟨r, hr⟩ := hx.outer
  obtain ⟨M, h⟩ := hx.good_det.bdd₀ (isCompact_closedBall 0 r)
  refine ⟨(max 1 M)⁻¹, by positivity, fun t y => ?_⟩
  rw [hx.fderiv_inv, det_inverse]
  simp only [← one_div]
  apply one_div_le_one_div_of_le (hx.det_pos t _)
  generalize invFun (X t) y = x
  rcases le_or_gt ‖x‖ r with h' | h'
  · exact le_max_of_le_right ((le_abs_self _).trans (h t x (mem_closedBall_zero_iff.mpr h')))
  have he : X t =ᶠ[𝓝 x] id := (continuous_norm.continuousAt.eventually (lt_mem_nhds h')).mono
    (fun y => hr t y)
  rw [he.fderiv_eq, fderiv_id]
  exact mat_det_one.le.trans (le_max_left ..)

lemma good_placed {p} (hx : Moves X) (hp : Good p) :
    Good (fun t => placed (X t) (p t)) :=
  (hx.good_inverse_jac.map (transpCLM ℝ)).clm hp

lemma good_carry {η} (hx : Moves X) (hη : Good η) : Good (fun t => carry (X t) (η t)) := by
  unfold carry pullTwo
  simp_rw [jacobian_eq_fderiv, ofRealMat_real]
  exact (hx.good_inv.fderiv.post contDiff_adjug).clm (hη.comp hx.good_inv)

lemma carry_apply (hx : Moves X) (t η x) :
    carry (X t) η (X t x) =
      (fderiv ℝ (X t) x).det⁻¹ • fderiv ℝ (X t) x (η x) := by
  have hi := hx.isInvertible t x
  rw [carry, pullTwo, jacobian_eq_fderiv, ofRealMat_real, hx.inv_apply, hx.fderiv_inv_apply,
    adjug_eq_inverse (mat_isInvertible.mp hi.inverse), hi.inverse_inverse, det_inverse]
  rfl

lemma placed_comp_inv (hx : Moves X) (t p) :
    placed (X t) p ∘ invFun (X t) = pullOne (invFun (X t)) p := by
  funext
  rw [comp_apply, placed, pullOne, jacobian_eq_fderiv, ofRealMat_real, hx.fderiv_inv]

lemma curl_placed (hx : Moves X) (t) {p} (hp : Differentiable ℝ p) :
    curl (placed (X t) p ∘ invFun (X t)) = carry (X t) (curl p) := by
  rw [hx.placed_comp_inv]
  exact funext fun _ => curl_pullOne
    ((hx.good_inv.smooth t).contDiffAt.of_le (by decide)) (hp _)

lemma project_placed (hx : Moves X) (t) {p} (hp : Differentiable ℝ p) :
    project (X t) (placed (X t) p) = vortex (X t) (curl p) := by
  rw [project, vortex, hx.curl_placed t hp]

end Moves

/-! ## Inversion with extra parameters -/

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
variable {f : ℝ → R3 × E → R3}

lemma Moves.slice (hf : Good f)
    (he : ∃ r, ∀ t x b, r < ‖x‖ → f t (x, b) = x)
    (hp : ∃ ε, 0 < ε ∧ ∀ t x b, ε ≤ (fderiv ℝ (fun y => f t (y, b)) x).det)
    (b : E) : Moves (fun t x => f t (x, b)) where
  good := hf.comp (Good.id.prodMk (.const b))
  outer := he.imp fun _ h t x => h t x b
  pos := hp.imp fun _ h => ⟨h.1, fun t x => h.2 t x b⟩

/-- Invert a family of maps, good jointly in an extra parameter. -/
lemma Good.inv_joint (hf : Good f)
    (he : ∃ r, ∀ t x b, r < ‖x‖ → f t (x, b) = x)
    (hp : ∃ ε, 0 < ε ∧ ∀ t x b, ε ≤ (_root_.fderiv ℝ (fun y => f t (y, b)) x).det) :
    Good (fun t (p : R3 × E) => invFun (fun x => f t (x, p.2)) p.1) := by
  have hm := Moves.slice hf he hp
  obtain ⟨r, hr⟩ := he
  obtain ⟨ε, hε, hp⟩ := hp
  let F t (p : R3 × E) := (f t p, p.2)
  let G t (p : R3 × E) := (invFun (fun x => f t (x, p.2)) p.1, p.2)
  let a := ContinuousLinearMap.fst ℝ R3 E
  let b := ContinuousLinearMap.snd ℝ R3 E
  let i := ContinuousLinearMap.inl ℝ R3 E
  have hF : Good F := hf.prodMk (.of_contDiff contDiff_snd)
  suffices Good G from this.map a
  -- Feed a closed set of invertible derivatives: triangular matrices with
  -- identity parameter block and determinant gap.
  refine hF.inverse_of_closed
    (S := {A | b ∘L A = b} ∩ {A | ε ≤ ((a ∘L A) ∘L i).det}) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun t p => Prod.ext ((hm p.2).inv_apply t p.1) rfl
  · exact fun t p => Prod.ext ((hm p.2).apply_inv t p.1) rfl
  · intro K hk
    refine ⟨_, ((hk.image continuous_fst).union (isCompact_closedBall 0 r)).prod
      (hk.image continuous_snd), fun t p hx => ?_⟩
    exact ⟨(hm p.2).inv_mem_union (fun x => hr t x p.2) ⟨p, hx, rfl⟩, p, hx, rfl⟩
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_le continuous_const (ContinuousLinearMap.continuous_det.comp
        (show Continuous (fun A => (a ∘L A) ∘L i) by fun_prop)))
  · intro t p
    have hd := (hF.diff t p).hasFDerivAt
    have he : _root_.fderiv ℝ (fun x => f t (x, p.2)) p.1 = (a ∘L _root_.fderiv ℝ (F t) p) ∘L i :=
      (hd.fst.comp _ (hasFDerivAt_prodMk_left ..)).fderiv
    exact ⟨hd.snd.unique hasFDerivAt_snd, by simpa [he] using hp t p.1 p.2⟩
  · exact fun A h => invertible_triangular _ h.1 (mat_isInvertible.mpr (hε.trans_le h.2).ne')

end

/-! ## Common vector/matrix operations -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- In particular this gives `curl`, gradient, divergence, etc. -/
lemma Good.diffOp {d : ℕ} [CompleteSpace G] {f : ℝ → V d → G}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {o} {A : Fin d → G →L[ℝ] H} {C} (hf : Good f) (h : IsDiffOp o A C) :
    Good (fun t => o (f t)) :=
  (hf.fderiv.map (diffCLM A)).congr fun _ => h.clm_eq _

variable {d m : ℕ}

lemma Good.pd [CompleteSpace G] {f : ℝ → V d → G} (hf : Good f) (i : Fin d) :
    Good (fun t => partialDeriv i (f t)) :=
  hf.diffOp (partialDeriv_op ℝ i)

lemma Good.curl {f : ℝ → R3 → R3} (hf : Good f) : Good (fun t => curl (f t)) :=
  hf.diffOp curl_op

lemma Good.divg {f : ℝ → V d → V d} (hf : Good f) : Good (fun t => coordDivergence (f t)) :=
  hf.diffOp coordDivergence_op

lemma Good.transp {f : ℝ → E → Mat m d ℝ} (hf : Good f) :
    Good (fun t x => transp (f t x)) :=
  hf.map (transpCLM ℝ)

lemma Good.adjug {f : ℝ → E → Mat d d ℝ} (hf : Good f) :
    Good (fun t x => adjug (f t x)) :=
  hf.post contDiff_adjug

lemma Good.det {f : ℝ → E → Mat d d ℝ} (hf : Good f) :
    Good (fun t x => (f t x).det) :=
  hf.post contDiff_det

lemma Good.cross {f g : ℝ → E → R3} (hf : Good f) (hg : Good g) :
    Good (fun t x => cross (f t x) (g t x)) :=
  hf.bilin hg (crossCLM ℝ)

end

/-!
## Leray projection in moved coordinates

Linearity and the physical divergence and curl equations, for
smooth compactly supported data.
-/

section
variable {X : ℝ → R3 → R3}
  {m n : R3 → R3}

theorem project_zero (Y) : project Y 0 = 0 := by
  change biotSavart 0 (curl 0) ∘ Y = 0
  rw [curl_op.zero, biotSavart_zero]
  rfl

theorem project_smul (Y) (a : ℝ) (m) :
    project Y (a • m) = a • project Y m := by
  change biotSavart 0 (curl (a • (m ∘ invFun Y))) ∘ Y = _
  rw [curl_op.const_smul_pi, biotSavart_smul]
  rfl

namespace Moves

variable (hx : Moves X) (t : ℝ)
include hx

theorem compact_physical (hm : HasCompactSupport m) :
    HasCompactSupport (m ∘ invFun (X t)) :=
  .of_support_subset_isCompact (hm.image (hx.good.smooth t).continuous) fun y hy =>
    ⟨_, subset_closure (show invFun (X t) y ∈ support m from hy), hx.apply_inv t y⟩

theorem smooth_physical (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (m ∘ invFun (X t)) :=
  hm.comp (hx.good_inv.smooth t)

variable [KernelTheory]

theorem smooth_project (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    ContDiff ℝ ∞ (project (X t) m) :=
  (contDiff_biotSavart (k := ⊤) (contDiff_curl (hx.smooth_physical t hm) (by decide))
    (.inr (hasCompactSupport_diffOp (hf := (hx.compact_physical t hc)) curl_op))).comp
      (hx.good.smooth t)

theorem project_add (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n)
    (hc : HasCompactSupport m) (hd : HasCompactSupport n) :
    project (X t) (m + n) = project (X t) m + project (X t) n := by
  change biotSavart 0 (curl (m ∘ invFun (X t) + n ∘ invFun (X t))) ∘ X t = _
  rw [biotSavart_curl_add (hx.smooth_physical t hm) (hx.smooth_physical t hn)
    (.inr ⟨hx.compact_physical t hc, hx.compact_physical t hd⟩)]
  rfl

theorem project_sub (hm : ContDiff ℝ ∞ m) (hn : ContDiff ℝ ∞ n)
    (hc : HasCompactSupport m) (hd : HasCompactSupport n) :
    project (X t) (m - n) = project (X t) m - project (X t) n := by
  apply eq_sub_of_add_eq
  rw [← hx.project_add t (m := m - n) (hm.sub hn) hn (hc.sub hd) hd, sub_add_cancel]

omit [KernelTheory] in
theorem project_physical (m) :
    project (X t) m ∘ invFun (X t) = biotSavart 0 (curl (m ∘ invFun (X t))) := by
  rw [project, comp_assoc, (hx.right t).id, comp_id]

theorem div_project (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    coordDivergence (project (X t) m ∘ invFun (X t)) = 0 := by
  rw [hx.project_physical]
  exact coordDivergence_biotSavart (contDiff_curl (hx.smooth_physical t hm) (by decide))
    (.inr (hasCompactSupport_diffOp (hf := (hx.compact_physical t hc)) curl_op))

theorem curl_project (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m) :
    curl (project (X t) m ∘ invFun (X t)) = curl (m ∘ invFun (X t)) := by
  rw [hx.project_physical]
  have h := hx.smooth_physical t hm
  exact curl_biotSavart_solenoidal (contDiff_curl h
    (by decide)) (hasCompactSupport_diffOp (hf := (hx.compact_physical t hc)) curl_op)
    (funext fun _ => coordDivergence_curl (h.contDiffAt.of_le (by decide)))

end Moves
end

/-! ## Supported wall fields -/

section
variable {E F : Type*}

namespace Wall

variable {w : Wall} {q r : ℝ}

section
variable [Zero E] {f : ℝ → R3 → E}

lemma Kept.weaken (hf : w.Kept q f) (hd : 0 < w.D) (h : q ≤ r) : w.Kept r f :=
  fun t x hx => hf t x ((mul_le_mul_of_nonneg_right h hd.le).trans_lt hx)

lemma rim_mono : Monotone rim :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h (by norm_num)) _

lemma rim_le {l : ℝ} (hl : l ≤ 1) : rim l ≤ 1.69 := (rim_mono hl).trans (by norm_num [rim])

lemma In.relax (hf : w.In q f) (hd : 0 < w.D) (h : q ≤ r) : w.In r f :=
  Kept.weaken hf hd (rim_mono h)

lemma In.here (hf : w.In q f) (hd : 0 < w.D) (h : q ≤ 1) : w.Here f :=
  Kept.weaken hf hd ((rim_le h).trans (by norm_num))

lemma Kept.of_imp [Zero F] (hf : w.Kept q f) {g : ℝ → R3 → F}
    (h : ∀ t x, f t x = 0 → g t x = 0) : w.Kept q g :=
  fun t x hx => h t x (hf t x hx)

lemma Kept.zero : w.Kept q (0 : ℝ → R3 → E) := fun _ _ _ => rfl

lemma Kept.time (hf : w.Kept q f) (τ : ℝ → ℝ) : w.Kept q (fun t => f (τ t)) :=
  fun t => hf (τ t)

lemma Kept.gate (hf : w.Kept q f) (a : ℝ) : w.Kept q (gate a f) := by
  intro t x hx; unfold ChamberPackets.gate
  split <;> [exact hf t x hx; rfl]

lemma Kept.step (hf : w.Kept q f) (a : ℝ) : w.Kept q (step a f) :=
  (hf.time fun _ => a).gate a

lemma Kept.eventuallyEq (hf : w.Kept q f) (t) {x} (hx : q * w.D < ‖x‖) :
    f t =ᶠ[𝓝 x] 0 :=
  (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun y => hf t y

lemma Kept.support (hf : w.Kept q f) (t) :
    support (f t) ⊆ closedBall 0 (q * w.D) :=
  fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (hf t x h))

lemma Kept.tsupport (hf : w.Kept q f) (t) :
    tsupport (f t) ⊆ closedBall 0 (q * w.D) :=
  closure_minimal (hf.support t) isClosed_closedBall

lemma Kept.compact (hf : w.Kept q f) (t) : HasCompactSupport (f t) :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (hf.tsupport t)

end

section
variable [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f g : ℝ → R3 → E}

lemma Kept.add (hf : w.Kept q f) (hg : w.Kept q g) : w.Kept q (f + g) :=
  fun t x h => by simp [hf t x h, hg t x h]

lemma Kept.neg (hf : w.Kept q f) : w.Kept q (-f) :=
  hf.of_imp (by simp)

lemma Kept.sub (hf : w.Kept q f) (hg : w.Kept q g) : w.Kept q (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Kept.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → R3 → E}
    (hf : ∀ i ∈ s, w.Kept q (f i)) : w.Kept q (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Kept.add) .zero hf

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma Kept.smul {a : ℝ → R3 → ℝ} (ha : w.Kept q a) (f : ℝ → R3 → E) :
    w.Kept q (a • f) :=
  ha.of_imp fun t x h => show a t x • f t x = 0 by rw [h, zero_smul]

lemma Kept.smul_left (hf : w.Kept q f) (a : ℝ → R3 → ℝ) :
    w.Kept q (a • f) :=
  hf.of_imp fun t x h => show a t x • f t x = 0 by rw [h, smul_zero]

lemma Kept.const_smul (hf : w.Kept q f) (a : ℝ) : w.Kept q (a • f) :=
  hf.of_imp (by simp +contextual)

lemma Kept.clm (hf : w.Kept q f) (L : ℝ → R3 → E →L[ℝ] F) :
    w.Kept q (fun t x => L t x (f t x)) :=
  hf.of_imp (by simp +contextual)

lemma Kept.fderiv (hf : w.Kept q f) : w.Kept q (fun t => fderiv ℝ (f t)) := by
  intro t x hx; dsimp only; rw [(hf.eventuallyEq t hx).fderiv_eq]; simp

lemma Kept.diffOp (hf : w.Kept q f) {o} {A : Fin 3 → E →L[ℝ] F} {C}
    (h : IsDiffOp o A C) : w.Kept q (fun t => o (f t)) := by
  intro t x hx; dsimp only; rw [h.congr (hf.eventuallyEq t hx), h.zero]; rfl

lemma Kept.prim (hf : w.Kept q f) (a b : ℝ) : w.Kept q (prim a b f) := by
  intro t x hx
  simp [ChamberPackets.prim, hf _ x hx]

end

lemma Kept.curl {f : ℝ → R3 → R3} (hf : w.Kept q f) : w.Kept q (fun t => curl (f t)) :=
  hf.diffOp curl_op

lemma Kept.cross {f : ℝ → R3 → R3} (hf : w.Kept q f) (g : ℝ → R3 → R3) :
    w.Kept q (fun t x => cross (f t x) (g t x)) := hf.of_imp (by simp +contextual)

lemma Kept.cross_left {f : ℝ → R3 → R3} (hf : w.Kept q f) (g : ℝ → R3 → R3) :
    w.Kept q (fun t x => Analysis.VectorCalculus.cross (g t x) (f t x)) :=
      hf.of_imp (by simp +contextual)

lemma Kept.placed {f : ℝ → R3 → R3} (hf : w.Kept q f) (X : ℝ → R3 → R3) :
    w.Kept q (fun t => placed (X t) (f t)) := hf.clm _

/-! ## Shutters -/

lemma shutter_bounds (w : Wall) (q r t x) : w.shutter q r t x ∈ Icc (0:ℝ) 1 :=
  ⟨cutBall_nonneg, cutBall_le_one⟩

lemma shutter_good (w : Wall) (q r) : Good (w.shutter q r) :=
  .of_contDiff contDiff_cutBall

lemma shutter_one (hd : 0 < w.D) (h : q < r) (t) {x} (hx : ‖x‖ ≤ q * w.D) :
    w.shutter q r t x = 1 :=
  cutBall_one (by gcongr) (by simpa using hx)

lemma shutter_zero (hd : 0 < w.D) (hq : 0 ≤ q) (h : q < r) (t) {x} (hx : r * w.D ≤ ‖x‖) :
    w.shutter q r t x = 0 :=
  cutBall_zero (by positivity) (by gcongr) (by simpa using hx)

lemma shutter_kept (hd : 0 < w.D) (hq : 0 ≤ q) (h : q < r) :
    w.Kept r (w.shutter q r) :=
  fun t _ hx => shutter_zero hd hq h t hx.le

lemma shutter_around (hd : 0 < w.D) (h : q < r) (t) {x} (hx : ‖x‖ < q * w.D) :
    w.shutter q r t =ᶠ[𝓝 x] 1 :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono
    fun _ hy => shutter_one hd h t hy.le

lemma Kept.shutter [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → R3 → E}
    (hf : w.Kept q f) (hd : 0 < w.D) (h : q < r) : w.shutter q r • f = f := by
  funext t x
  change w.shutter q r t x • f t x = f t x
  by_cases hx : ‖x‖ ≤ q * w.D
  · simp [shutter_one hd h t hx]
  · simp [hf t x (not_le.mp hx)]

variable (p : CostBounds) [p.Ready] {k : ℕ}

/-- Cutoff estimate in the Hölder jet norm; here even a radius proportional
to the wall-parameter margin works. -/
lemma shutter_holder (hd : 1 ≤ w.D) (hq : 0 ≤ q) (h : q < r) (hk : k ≤ 501) (t) :
    HolderJetOn k (1/2) ((r-q) / 10000000) (w.shutter q r t) univ 20000 := by
  have hk' : (k:ℝ) ≤ 501 := by exact_mod_cast hk
  have : 0 < r-q := sub_pos.mpr h
  have : 0 < w.D := by positivity
  refine (((((jetOn_cutBall (by positivity) (by gcongr)).lower 1).shrink ?_).holder
    convex_univ (by constructor <;> norm_num) (by positivity)).weaken (by linarith))
  rw [← sub_mul]
  push_cast
  field_simp
  linarith

lemma shutter_strong (hd : 1 ≤ w.D) (hq : 0 ≤ q) (h : q + 0.0001 ≤ r)
    (hk : k ≤ 500) : Strong p k (w.shutter q r) p.L :=
  ⟨w.shutter_good q r, fun t =>
    (((shutter_holder hd hq (by linarith) (by omega) t).shrink (by norm_num)
      ((show p.V⁻¹ ≤ 0.00000000001 by spend []).trans (by linarith))).weaken (by spend []))⟩

lemma shutter_fderiv_strong (hd : 1 ≤ w.D) (hq : 0 ≤ q) (h : q + 0.0001 ≤ r)
    (hk : k ≤ 500) :
    Strong p k (fun t => fderiv ℝ (w.shutter q r t)) p.L := by
  refine ⟨(w.shutter_good q r).fderiv, fun t => ?_⟩
  have hk' : (k:ℝ) ≤ 500 := by exact_mod_cast hk
  refine ((((shutter_holder hd hq (by linarith) (by omega) t).shrink (by norm_num)
    (show 0.00000000001 ≤ _ by linarith)).fderiv (by norm_num)).shrink (by norm_num)
    (by spend [])).weaken ?_
  spend [hk']

lemma taper_one (hd : 0 < w.D) (t) {x} (hx : ‖x‖ ≤ 1.70 * w.D) : w.taper t x = 1 :=
  shutter_one hd (by norm_num) t hx

lemma taper_kept (hd : 0 < w.D) : w.Kept 1.71 w.taper :=
  shutter_kept hd (by norm_num) (by norm_num)

lemma lens_one (hd : 0 < w.D) (t) {x} (hx : ‖x‖ ≤ 1.73 * w.D) : w.lens t x = 1 :=
  shutter_one hd (by norm_num) t hx

lemma lens_kept (hd : 0 < w.D) : w.Kept 1.74 w.lens :=
  shutter_kept hd (by norm_num) (by norm_num)

lemma shade_one (hd : 0 < w.D) (t) {x} (hx : ‖x‖ ≤ 1.75 * w.D) : w.shade t x = 1 :=
  shutter_one hd (by norm_num) t hx

lemma shade_kept (hd : 0 < w.D) : w.Kept 1.76 w.shade :=
  shutter_kept hd (by norm_num) (by norm_num)

end Wall

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → E → F}

lemma Good.jet_global (hf : Good f) {K : Set E} (hk : IsCompact K)
    (hs : ∀ t, support (f t) ⊆ K) (k : ℕ) (σ r : ℝ) :
    ∃ M, ∀ t, JetBoundOn k σ r (f t) univ M := by
  obtain ⟨C, h⟩ := hf.jet k σ r hk
  exact ⟨max C 0, fun t => ((h t).weaken (le_max_left ..)).global
    (closure_minimal (hs t) hk.isClosed) (le_max_right ..)⟩

lemma Good.strong (hf : Good f) {K : Set E} (hk : IsCompact K)
    (hs : ∀ t, support (f t) ⊆ K) (p : CostBounds) [p.Ready] (k : ℕ) :
    ∃ M, Strong p k f M := by
  obtain ⟨C, h⟩ := hf.jet_global hk hs (k+1) 1 p.V⁻¹
  exact ⟨_, hf, fun t => (h t).holder convex_univ (by constructor <;> norm_num) (by spend [])⟩

end

/-! ## Potential regularity -/

variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {K : ℝ → R3 → E →L[ℝ] F} {s C : ℝ}
  [KernelTheory]

/-- A potential of a field with fixed compact spatial support, with parameters. -/
lemma Good.kconv_joint (hK : RieszBound s C K) (hs : 0 < s) {f : ℝ → R3 × P → E} (hf : Good f)
    {B : Set R3} (hb : IsCompact B) (hc : ∀ t p, support (slice (f t) p) ⊆ B) (L : ℝ) :
    Good (fun t (p : R3 × P) => kconv (K L) (slice (f t) p.2) p.1) := by
  apply Good.of_cxROn
  refine CxBOn.of_pointwise isOpen_univ ?_ ?_
  swap
  -- Right-time continuity: freeze the extra parameter.
  · rintro ⟨x, p⟩ _
    have h : Good (fun t => slice (f t) p) := hf.comp (Good.id.prodMk (.const p))
    exact (hK.cx_conv hs h.cxROn.cx (.inr ⟨_, hb, fun _ _ => hc _ p⟩)).fiber (mem_univ x)
  -- Fixed-time derivatives, including in the extra parameter: uniform
  -- estimate integrating in a ball of radius D around any observation
  -- point, chosen large enough to contain the spatial support of the data.
  intro U _ hu k
  obtain ⟨R, hR⟩ := (hb.prod hu).exists_bound_of_continuousOn
    (show Continuous (fun q => dist q.1 q.2.1) by fun_prop).continuousOn
  let D := max R 1
  obtain ⟨A, hA⟩ := hf.jet k 1 1 (((isCompact_closedBall (0 : R3) D).prod hu).image
    (show Continuous (fun q => (-q.1, 0) + q.2) by fun_prop))
  refine ⟨_, fun t _ p hp =>
    hK.jetNorm_param hs (L := L) (x := Prod.fst) (f := fun p => slice (f t.time) p.2)
      ?_ contDiff_fst (show 0 < D by unfold D; positivity) (.inr ?_) (A := A) ?_⟩
  · exact ((hf.smooth _).of_le (nat_le_infty k)).comp
      (contDiff_snd.prodMk contDiff_fst.snd)
  · exact fun p' y hy => le_max_of_le_left ((le_abs_self _).trans
      (hR (y, p) ⟨hc _ p'.2 hy, hp⟩))
  · intro y hy
    refine ((hA t.time ((-y, 0) + p)
      ⟨(y, p), ⟨mem_closedBall_zero_iff.mpr hy, hp⟩, rfl⟩).shift).congr ?_
    refine Eventually.of_forall ?_
    rintro ⟨x', b'⟩
    simp [slice, add_comm, sub_eq_add_neg]

lemma Good.kconv (hK : RieszBound s C K) (hs : 0 < s) {f : ℝ → R3 → E} (hf : Good f)
    {B : Set R3} (hb : IsCompact B) (hc : ∀ t, support (f t) ⊆ B) (L : ℝ) :
    Good (fun t => kconv (K L) (f t)) :=
  ((hf.comp (.of_contDiff contDiff_fst)).kconv_joint hK hs hb
    (fun t _ => hc t) L).comp (Good.id.prodMk (.const (0:ℝ)))

variable {f : ℝ → R3 → R3} {B : Set R3}

lemma Good.bs (hf : Good f) (hb : IsCompact B) (hc : ∀ t, support (f t) ⊆ B) (L : ℝ) :
    Good (fun t => biotSavart L (f t)) :=
  hf.kconv (bsKernel_bound (𝕜 := ℝ)) zero_lt_one hb hc L

lemma Good.newtonDiv_joint {f : ℝ → R3 × P → R3} (hf : Good f)
    (hb : IsCompact B) (hc : ∀ t p, support (slice (f t) p) ⊆ B) (L : ℝ) :
    Good (fun t (p : R3 × P) => newtonDiv L (slice (f t) p.2) p.1) :=
  hf.kconv_joint newtonDivKernel_bound zero_lt_one hb hc L

variable {X : ℝ → R3 → R3}

omit [KernelTheory] in
lemma Moves.inv_support (hx : Moves X) (hb : IsCompact B) (hc : ∀ t, support (f t) ⊆ B) :
    ∃ B', IsCompact B' ∧ ∀ t, support (f t ∘ invFun (X t)) ⊆ B' := by
  obtain ⟨R, h⟩ := hx.good.bdd₀ hb
  exact ⟨_, isCompact_closedBall 0 R, fun t x hne => by
    simpa [hx.apply_inv] using h t (invFun (X t) x) (hc t hne)⟩

omit [KernelTheory] in
lemma Moves.carry_support (hx : Moves X) (hb : IsCompact B) (hc : ∀ t, support (f t) ⊆ B) :
    ∃ B', IsCompact B' ∧ ∀ t, support (carry (X t) (f t)) ⊆ B' := by
  obtain ⟨_, hb', hc'⟩ := hx.inv_support hb hc
  exact ⟨_, hb', fun t x hne => hc' t (fun (h : f t _ = 0) => hne (by simp [carry, pullTwo, h]))⟩

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
