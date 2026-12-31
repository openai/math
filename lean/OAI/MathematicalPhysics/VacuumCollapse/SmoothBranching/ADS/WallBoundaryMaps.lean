module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms

/-!
# Maps of reflecting spacetimes

`Wall.Imm` between basic conformal manifolds expresses all the map properties:
physical local isometry, respecting the marking, ambient diffeomorphism
locally through the boundary. We prove the calculus of such maps:
conformality all the way to the face (with full regularity
of the factor), local inversion, transfer of the Dirichlet condition
and Einstein equation, and transport of causal properties.

Also:

* Pullbacks; changing defining function (`Wall.GaugeChange`)
* Maps of compact subsets with margin (`Wall.Copy`)
* Changing marking (`IsWarp`) and time reversal
* Connectivity and rigidity (propagation of agreement in a connected component)

Where indicated, transport of Einstein uses `CurvatureAPI`, causal
transport `Lor.PathCalc`, rigidity `Lor.GeoAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ## Near a subset -/

section
variable {n : ℕ} {M N : Mfd n} {k : ℕ∞ω} {f : M → N} {U : Set M}

lemma CdNear.exists_oph [Nonempty M] (hf : CdNear M N k f U) (hk : 1 ≤ k)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) (hi : InjOn f U)
    (ho : ∀ x ∈ U, map f (𝓝[U] x) = 𝓝[f '' U] (f x)) :
    ∃ e : OpenPartialHomeomorph M N, ⇑e = f ∧ U ⊆ e.source ∧
      CdOn M N k e e.source ∧ CdOn N M k e.symm e.target := by
  let P (y : N) (g : N → M) := ∀ x ∈ U, f x = y → g ∘ f =ᶠ[𝓝 x] id
  have hex : ∀ y ∈ f '' U, ∃ g, ∀ᶠ z in 𝓝 y, z ∈ f '' U → P z g := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, heq, -⟩ := (hf.cdAt hx).local_inverse hk (hd _ hx)
    refine ⟨e.symm, eventually_nhdsWithin_iff.mp ?_⟩
    rw [← ho x hx, eventually_map]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (e.open_source.mem_nhds he)]
      with z hz hz'
    intro x' hx' he'
    rw [hi hx' hz he']
    filter_upwards [e.open_source.eventually_mem hz'] with y hy
    rw [Function.comp_apply, heq hy, e.left_inv hy, id_eq]
  have hun : ∀ y ∈ f '' U, ∀ a b, P y a → P y b → a =ᶠ[𝓝 y] b := by
    rintro _ ⟨x, hx, rfl⟩ a b ha hb
    rw [← (hf.cdAt hx).map_nhds_eq hk (hd _ hx)]
    exact (ha x hx rfl).trans (hb x hx rfl).symm
  obtain ⟨g, hg⟩ := glue_germs P hex hun
  let S := {x | CdAt M N k f x ∧ (jac M N f x).det ≠ 0 ∧ g (f x) = x}
  have hs : U ⊆ interior S := by
    intro x hx
    obtain ⟨a, ha, he⟩ := hg _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr ((hf.eventually hx).and
      (((hf.cdAt hx).eventually_det_ne hk (hd _ hx)).and
        ((he.comp_tendsto (hf.cdAt hx).continuousAt).trans (ha x hx rfl))))
  have hc : CdOn M N k f (interior S) := fun _ hx => (interior_subset hx).1.cdWithinAt
  have hi' : LeftInvOn g f (interior S) := fun _ hx => (interior_subset hx).2.2
  obtain ⟨e, he, hs', h⟩ := exists_openPartialHomeomorph_of_injOn hk isOpen_interior hc
    (fun _ hx => (interior_subset hx).2.1) hi'.injOn
  exact ⟨e, he, hs' ▸ hs, by rw [he, hs']; exact hc, h⟩

end

lemma exists_open_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K A : Set X} {f : X → Y} (hk : IsCompact K) (hi : InjOn f K)
    (hc : ∀ x ∈ K, ContinuousWithinAt f A x)
    (hl : ∀ x ∈ K, ∃ S ∈ 𝓝[A] x, InjOn f S) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ InjOn f (O ∩ A) := by
  let G := {p : X × X | p ∈ A ×ˢ A → f p.1 = f p.2 → p.1 = p.2}
  have h : K ×ˢ K ⊆ interior G := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    apply eventually_nhdsWithin_iff.mp
    by_cases he : f x = f y
    · obtain rfl := show x = y from hi hx hy he
      obtain ⟨S, hs, hi'⟩ := hl x hx
      rw [nhdsWithin_prod_eq]
      filter_upwards [prod_mem_prod hs hs] with p hp using hi' hp.1 hp.2
    · have ht := (hc x hx).prodMap (hc y hy)
      filter_upwards [ht.eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem he)]
        with p hp he' using (hp he').elim
  obtain ⟨u, v, ou, ov, hu, hv, hs⟩ := generalized_tube_lemma hk hk isOpen_interior h
  exact ⟨_, ou.inter ov, subset_inter hu hv, fun x hx y hy =>
    interior_subset (hs (mk_mem_prod hx.1.1 hy.1.2)) ⟨hx.2, hy.2⟩⟩

/-- Regularity in an ambient neighborhood. -/
def RegNear {M : Mfd 4} (g : Lor M) (k : ℕ∞ω) (U : Set M) : Prop :=
  ∃ O, U ⊆ O ∧ g.Regular k O

namespace RegNear
variable {M N : Mfd 4} {g g' : Lor M} {h : Lor N} {k : ℕ∞ω} {U : Set M} {T : Set N}

lemma pullback (hh : RegNear h k T) {f : M → N} (hr : Reg M 2)
    (hc : CdNear M N (k+1) f U) (hm : MapsTo f U T)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) : RegNear (h.pullback M f) k U := by
  obtain ⟨O, ho, hg⟩ := hh
  let A := {x | f x ∈ O ∧ CdAt M N (k+1) f x ∧ (jac M N f x).det ≠ 0}
  have hs : U ⊆ interior A := fun x hx => mem_interior_iff_mem_nhds.mpr
    (((hc.cdAt hx).continuousAt.eventually (hg.isOpen.eventually_mem (ho (hm hx)))).and
      ((hc.eventually hx).and ((hc.cdAt hx).eventually_det_ne le_add_self (hd x hx))))
  exact ⟨_, hs, hg.pullback hr isOpen_interior (fun _ hx => (interior_subset hx).1)
    (fun _ hx => (interior_subset hx).2.1.cdWithinAt) (fun _ hx => (interior_subset hx).2.2)⟩

lemma goodOn (hg : RegNear g k U) : g.GoodOn U := by
  obtain ⟨_, ho, hr⟩ := hg
  exact hr.toGoodOn.mono ho

lemma reg₂ (hg : RegNear g k U) : Reg M 2 := by
  obtain ⟨_, -, hr⟩ := hg
  exact hr.reg₂

lemma congr (hg : RegNear g k U) (he : ∀ x ∈ U, g'.cone =ᶠ[𝓝 x] g.cone) :
    RegNear g' k U := by
  obtain ⟨O, ho, hr⟩ := hg
  have hs : U ⊆ O ∩ interior {x | g'.cone x = g.cone x} :=
    fun x hx => ⟨ho hx, mem_interior_iff_mem_nhds.mpr (he x hx)⟩
  exact ⟨_, hs, (hr.mono (hr.isOpen.inter isOpen_interior) inter_subset_left).congr
    (fun _ hx => by have t := interior_subset hx.2; exact t)⟩

lemma scale (hg : RegNear g k U) {r : M → ℝ} (hr : CdNear M line k r U)
    (hp : ∀ x ∈ U, 0 < r x) : RegNear (rescale g r) k U := by
  obtain ⟨O, ho, hg⟩ := hg
  have hs : U ⊆ O ∩ interior {x | CdAt M line k r x ∧ 0 < r x} :=
    fun x hx => ⟨ho hx, mem_interior_iff_mem_nhds.mpr ((hr.eventually hx).and
      ((hr.cdAt hx).continuousAt.eventually (eventually_gt_nhds (hp x hx))))⟩
  exact ⟨_, hs, rescale_regular
    (hg.mono (hg.isOpen.inter isOpen_interior) inter_subset_left)
    (fun _ hx => (interior_subset hx.2).1.cdWithinAt) (fun _ hx => (interior_subset hx.2).2)⟩

end RegNear

/-! ## Canonical relative scale by volume -/

private def detRoot (a b : Mat 4 4) : ℝ := √√√√((b.det / a.det)^2)

private lemma detRoot_pos {a b : Mat 4 4} (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    0 < detRoot a b := by
  simp only [detRoot, Real.sqrt_pos]
  exact sq_pos_of_ne_zero (div_ne_zero hb ha)

private lemma detRoot_scale {a : Mat 4 4} {r : ℝ} (ha : a.det ≠ 0) (hr : 0 < r) :
    detRoot a (r^2 • a) = r := by
  rw [detRoot, Matrix.det_smul, mul_div_cancel_right₀ _ ha, Fintype.card_fin]
  rw [show (r^2)^4 = ((r^2)^2)^2 by rw [← pow_mul (r^2)]]
  repeat rw [Real.sqrt_sq (by positivity)]

private lemma detRoot_pull {a b J : Mat 4 4} (hd : J.det ≠ 0) :
    detRoot (pull a J) (pull b J) = detRoot a b := by
  rw [detRoot, det_pull, det_pull, mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  rfl

private lemma detRoot_smooth {k : ℕ∞ω} {a b : V 4 → Mat 4 4} {x : V 4}
    (ca : ContDiffAt ℝ k a x) (cb : ContDiffAt ℝ k b x)
    (ha : (a x).det ≠ 0) (hb : (b x).det ≠ 0) :
    ContDiffAt ℝ k (fun y => detRoot (a y) (b y)) x := by
  have hp := sq_pos_of_ne_zero (div_ne_zero hb ha)
  unfold detRoot
  exact (((((cb.matrix_det.div ca.matrix_det ha).pow 2).sqrt hp.ne').sqrt
    (by positivity)).sqrt (by positivity)).sqrt (by positivity)

private lemma detRoot_cdNear {M : Mfd 4} {g h : Lor M} {k : ℕ∞ω} {U : Set M}
    (hg : RegNear g k U) (hh : RegNear h k U) :
    CdNear M line k (fun x => detRoot (g.mat x) (h.mat x)) U := by
  obtain ⟨G, su, hg⟩ := hg
  obtain ⟨H, sv, hh⟩ := hh
  refine ⟨_, hg.isOpen.inter hh.isOpen, subset_inter su sv, fun x hx => CdAt.cdWithinAt ?_⟩
  let e := M.chart x
  have he : x ∈ e.source := M.mem x
  have ce : CdAt M (flat 4) k e x :=
    ((hg.reg.cdAt (hg.isOpen.mem_nhds hx.1)).chart he).of_le le_self_add
  have hc : CdAt (flat 4) line k
      (fun z => detRoot ((g.inChart e).mat z) ((h.inChart e).mat z)) (e x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr (detRoot_smooth
      (hg.smooth x hx.1 x he) (hh.smooth x hx.2 x he)
      (Lor.inChart_good (M.isChart x) he (hg.good x hx.1)).det_ne
      (Lor.inChart_good (M.isChart x) he (hh.good x hx.2)).det_ne)
  refine (hc.comp x ce).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.eventually_mem he] with y hy
  let J := jac (flat 4) M e.symm (e y)
  have hd : J.det ≠ 0 := (M.isChart x).det_jac_symm_ne (e.map_source hy)
  change _ = detRoot (pull (g.mat (e.symm (e y))) J) (pull (h.mat (e.symm (e y))) J)
  rw [detRoot_pull hd, e.left_inv hy]

namespace Wall

variable {M N P : Mfd 4} {W : Wall M} {X : Wall N} {Y : Wall P}
  {k l : ℕ∞ω} {U U' : Set M} {T T' : Set N} {S : Set P}
  {f f' : M → N} {g : N → P} {x : M}

lemma Basic.eventually_iff (h : W.Basic k U) {r : M → ℝ} (hc : CdNear M line k r U)
    (hp : ∀ x ∈ U, 0 ≤ r x) (hz : ∀ x ∈ W.face U, r x = 0)
    (hd : ∀ x ∈ W.face U, jac M line r x ≠ 0) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 ≤ r y := by
  rcases h.dichotomy hx with hi | hf
  · filter_upwards [isOpen_interior.eventually_mem hi] with y hy
    exact iff_of_true (interior_subset hy) (hp _ (interior_subset hy))
  have hz' : ∀ᶠ y in 𝓝 x, W.Ω y = 0 → r y = 0 :=
    (h.eventually_face hx).mono fun _ hy he => hz _ (hy.mpr he)
  have hp' : ∃ᶠ y in 𝓝 x, 0 < W.Ω y ∧ 0 ≤ r y :=
    (mem_closure_iff_frequently.mp (h.closure hx)).mono
      fun _ hy => ⟨h.pos hy, hp _ (interior_subset hy)⟩
  obtain ⟨q, -, he⟩ := exists_pos_div (k := 1) le_rfl (by decide)
    (((h.reg.of_le le_self_add).of_le h.low).eventually hx)
    ((h.cdNear.of_le h.low).eventually hx) ((hc.of_le h.low).eventually hx)
    (h.transverse _ hf) (hd _ hf) hf.2 hz' hp'
  filter_upwards [h.eventually hx, he] with y hy e
  rw [hy, e.2, mul_nonneg_iff_of_pos_left e.1]

lemma Basic.transverse_comp (h : X.Basic k T) (hx : f x ∈ X.face T)
    (hc : CdAt M N 1 f x) (hd : (jac M N f x).det ≠ 0) :
    jac M line (X.Ω ∘ f) x ≠ 0 := by
  rw [jac_comp x ((h.cdNear.cdAt hx.1).of_le h.one_le) hc]
  intro he
  apply h.transverse _ hx
  rw [← Matrix.mul_one (jac _ _ _ _), ← mat_mul_inv hd,
    ← Matrix.mul_assoc, he, Matrix.zero_mul]

/-- Oriented conformal map, pointwise condition. -/
def Conformal (W : Wall M) (X : Wall N) (f : M → N) (x : M) (a : ℝ) : Prop :=
  0 < a ∧ X.Ω (f x) = a * W.Ω x ∧
    (X.h.cone (f x)).pull (jac M N f x) = (W.h.cone x).scale (a^2)

namespace Imm

lemma maps (i : W.Imm X k U T f) (h : W.Basic k U) : MapsTo f U T :=
  fun _ hx => (h.dichotomy hx).elim (fun hp => interior_subset (i.phys.mapsTo hp))
    (fun hf => (i.face hf).1)

lemma cdAt_one (i : W.Imm X k U T f) (hx : x ∈ U) : CdAt M N 1 f x :=
  (i.cdNear.cdAt hx).of_le le_add_self

lemma conformal_interior (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T)
    (hx : x ∈ interior U) :
    W.Conformal X f x (X.Ω (f x) / W.Ω x) := by
  have hp := h.pos hx
  have hp' := h'.pos (i.phys.mapsTo hx)
  refine ⟨div_pos hp' hp, (div_mul_cancel₀ _ hp.ne').symm, ?_⟩
  have e := i.phys.cone x hx
  rw [g_cone hp, g_cone hp', Cone.pull_scale] at e
  rw [div_pow, div_eq_mul_inv, ← Cone.scale_scale, ← e, Cone.scale_scale,
    mul_inv_cancel₀ (pow_pos hp' 2).ne', Cone.scale_one]

lemma conformal (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T) :
    ∃ r : M → ℝ, CdNear M line k r U ∧ ∀ x ∈ U, W.Conformal X f x (r x) := by
  let b := X.h.pullback M f
  have hh : RegNear W.h k U := h.regularNear
  have hb : RegNear b k U :=
    RegNear.pullback h'.regularNear h.reg₂ i.cdNear (i.maps h) i.det
  let r x := detRoot (W.h.mat x) (b.mat x)
  have hp : ∀ x ∈ U, 0 < r x :=
    fun x hx => detRoot_pos (h.good hx).det_ne (hb.goodOn.good x hx).det_ne
  have hc : CdNear M line k r U := detRoot_cdNear hh hb
  have hi x (hx : x ∈ interior U) : W.Conformal X f x (r x) := by
    have e := i.conformal_interior h h' hx
    have m : b.mat x = (X.Ω (f x) / W.Ω x)^2 • W.h.mat x := congrArg Cone.g e.2.2
    unfold r
    rw [m, detRoot_scale (h.good (interior_subset hx)).det_ne e.1]
    exact e
  refine ⟨r, hc, fun x hx => ?_⟩
  rcases h.dichotomy hx with hj | hf
  · exact hi x hj
  refine ⟨hp x hx, by rw [(i.face hf).2, hf.2, mul_zero], ?_⟩
  have hc2 : CdNear M line k (fun y => r y ^ 2) U := by
    obtain ⟨O, ho, hs, hd⟩ := hc
    exact ⟨O, ho, hs, hd.pow _⟩
  have ha := hh.scale hc2 (fun y hy => pow_pos (hp y hy) _)
  by_contra ne
  have hn := eventually_nhdsWithin_iff.mp (hb.goodOn.eventually_ne ha.goodOn hx ne)
  obtain ⟨y, hy, he⟩ :=
    ((mem_closure_iff_frequently.mp (h.closure hx)).and_eventually hn).exists
  exact he (interior_subset hy) (hi y hy).2.2

lemma conformalAt (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T)
    (hx : x ∈ U) : ∃ a, W.Conformal X f x a := by
  obtain ⟨_, -, hr⟩ := i.conformal h h'
  exact ⟨_, hr x hx⟩

lemma of_conformal (h : W.Basic k U) (h' : X.Basic k T) (hm : MapsTo f U T)
    (hc : CdNear M N (k+1) f U)
    (hw : ∀ x ∈ U, ∃ a, W.Conformal X f x a)
    (he : EqOn (X.mark ∘ f) W.mark (W.face U)) : W.Imm X k U T f := by
  have hd x (hx : x ∈ U) : (jac M N f x).det ≠ 0 := by
    obtain ⟨a, hp, -, e⟩ := hw x hx
    exact (Cone.pull_good_iff.mp (e.symm ▸ (h.good hx).scale (pow_pos hp 2))).2
  refine ⟨hc, hd, ⟨isOpen_interior, ?_, hc.cdOn.mono interior_subset, ?_,
    fun x hx => hd _ (interior_subset hx)⟩, ?_, he⟩
  · intro x hx
    obtain ⟨a, hp, he, -⟩ := hw x (interior_subset hx)
    exact h'.interior_iff.mpr ⟨hm (interior_subset hx), he.symm ▸ mul_pos hp (h.pos hx)⟩
  · intro x hx
    obtain ⟨a, hp, he, e⟩ := hw x (interior_subset hx)
    have hp' : 0 < X.Ω (f x) := he.symm ▸ mul_pos hp (h.pos hx)
    rw [g_cone (h.pos hx), g_cone hp', Cone.pull_scale, e, Cone.scale_scale, he, mul_pow,
      mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_pos hp 2).ne', mul_one]
  · intro x hx
    obtain ⟨_, -, he, -⟩ := hw x hx.1
    exact ⟨hm hx.1, by rw [he, hx.2, mul_zero]⟩

lemma of_le (i : W.Imm X k U T f) (hl : l ≤ k) : W.Imm X l U T f :=
  ⟨i.cdNear.of_le (by gcongr), i.det, i.phys.of_le hl, i.face, i.mark⟩

lemma mono (i : W.Imm X k U T f) (hs : U' ⊆ U) (hm : MapsTo f U' T') :
    W.Imm X k U' T' f where
  cdNear := i.cdNear.mono hs
  det x hx := i.det x (hs hx)
  phys := i.phys.mono isOpen_interior (interior_mono hs) fun x hx => by
    rw [mem_interior_iff_mem_nhds, ← i.phys.map_nhds (interior_mono hs hx)]
    exact (isOpen_interior.eventually_mem hx).mono (fun _ hy => hm (interior_subset hy))
  face _ hx := ⟨hm hx.1, (i.face (face_mono hs hx)).2⟩
  mark := i.mark.mono (face_mono hs)

lemma restrict (i : W.Imm X k U T f) (hs : U' ⊆ U) (ht : T ⊆ T') :
    W.Imm X k U' T' f :=
  ⟨i.cdNear.mono hs, fun x hx => i.det x (hs hx),
    i.phys.mono isOpen_interior (interior_mono hs) (i.phys.mapsTo.mono
      (interior_mono hs) (interior_mono ht)), i.face.mono (face_mono hs) (face_mono ht),
    i.mark.mono (face_mono hs)⟩

lemma comp (j : X.Imm Y k T S g) (i : W.Imm X k U T f) (h : W.Basic k U) :
    W.Imm Y k U S (g ∘ f) where
  cdNear := j.cdNear.comp i.cdNear (i.maps h)
  det x hx := by
    rw [jac_comp x (j.cdAt_one (i.maps h hx)) (i.cdAt_one hx), Matrix.det_mul]
    exact mul_ne_zero (j.det _ (i.maps h hx)) (i.det _ hx)
  phys := j.phys.comp i.phys
  face := j.face.comp i.face
  mark _ hx := (j.mark (i.face hx)).trans (i.mark hx)

lemma congr (i : W.Imm X k U T f) (h : W.Basic k U) (hc : CdNear M N (k+1) f' U)
    (he : EqOn f' f U) : W.Imm X k U T f' where
  cdNear := hc
  det x hx := by
    rw [h.jac_congr hx ((hc.cdAt hx).of_le le_add_self) (i.cdAt_one hx)
      (he.eventuallyEq_of_mem self_mem_nhdsWithin)]
    exact i.det x hx
  phys := i.phys.congr (he.mono interior_subset)
  face _ hx := (he hx.1).symm ▸ i.face hx
  mark _ hx := (congrArg X.mark (he hx.1)).trans (i.mark hx)

/-! ### Local diffeomorphism up to the face -/

lemma eventually_mem_iff (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T)
    (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, y ∈ U ↔ f y ∈ T := by
  have he := h.eventually_iff (h'.cdNear.comp (i.cdNear.of_le le_self_add) (i.maps h))
    (fun _ hy => h'.nonneg (i.maps h hy))
    (fun _ hy => (i.face hy).2)
    (fun _ hy => h'.transverse_comp (i.face hy) (i.cdAt_one hy.1) (i.det _ hy.1)) hx
  filter_upwards [he, (i.cdAt_one hx).continuousAt.eventually
    (h'.eventually (i.maps h hx))] with y hy hy' using hy.trans hy'.symm

lemma map_nhds (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T)
    (hx : x ∈ U) : map f (𝓝[U] x) = 𝓝[T] (f x) := by
  have he : 𝓝[U] x = 𝓝[f ⁻¹' T] x :=
    nhdsWithin_eq_iff_eventuallyEqSet.mpr
      ((i.eventually_mem_iff h h' hx).mono fun _ hy => propext hy)
  rw [he, nhdsWithin, nhdsWithin, map_inf_principal_preimage,
    (i.cdAt_one hx).map_nhds_eq le_rfl (i.det x hx)]

lemma relOpen_image (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T) :
    RelOpen (f '' U) T := by
  refine ⟨(i.maps h).image_subset, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← i.map_nhds h h' hx]
  exact image_mem_map self_mem_nhdsWithin

lemma interior_image (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T) :
    interior (f '' U) = f '' interior U := by
  rw [(i.relOpen_image h h').interior_eq]
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hp⟩
    exact ⟨_, (h.dichotomy hx).resolve_right (fun hf => (h'.pos hp).ne' (i.face hf).2), rfl⟩
  · rintro _ ⟨x, hp, rfl⟩
    exact ⟨mem_image_of_mem _ (interior_subset hp), i.phys.mapsTo hp⟩

lemma face_image (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T) :
    X.face (f '' U) = f '' W.face U := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, he⟩
    exact ⟨_, (h.dichotomy hx).resolve_left
      (fun hp => (h'.pos (i.phys.mapsTo hp)).ne' he), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem _ hx.1, (i.face hx).2⟩

lemma dom_image (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T) :
    X.dom (f '' U) = W.dom U := by
  rw [dom, i.face_image h h', ← image_comp]
  exact i.mark.image_eq

lemma exists_emb (i : W.Imm X k U T f) (hx : x ∈ U) :
    ∃ U', x ∈ U' ∧ RelOpen U' U ∧ W.Emb X k U' T f := by
  obtain ⟨e, he, heq, -⟩ := (i.cdAt_one hx).local_inverse le_rfl (i.det x hx)
  exact ⟨U ∩ e.source, ⟨hx, he⟩, (RelOpen.refl U).inter_open e.open_source,
    i.restrict inter_subset_left subset_rfl, (e.injOn.congr heq.symm).mono inter_subset_right⟩

end Imm

lemma Basic.emb_id (h : W.Basic k U) : W.Emb W k U U id :=
  ⟨⟨h.reg, by simp only [jac_id, Matrix.det_one]; exact fun _ _ => one_ne_zero,
     h.phys.isoEmb_id.toLocalIso, mapsTo_id _, fun _ _ => rfl⟩, injOn_id _⟩

namespace Emb

lemma of_le (i : W.Emb X k U T f) (hl : l ≤ k) : W.Emb X l U T f :=
  ⟨i.toImm.of_le hl, i.injOn⟩

lemma mono (i : W.Emb X k U T f) (hs : U' ⊆ U) (hm : MapsTo f U' T') :
    W.Emb X k U' T' f :=
  ⟨i.toImm.mono hs hm, i.injOn.mono hs⟩

lemma restrict (i : W.Emb X k U T f) (hs : U' ⊆ U) (ht : T ⊆ T') :
    W.Emb X k U' T' f :=
  ⟨i.toImm.restrict hs ht, i.injOn.mono hs⟩

lemma comp (j : X.Emb Y k T S g) (i : W.Emb X k U T f) (h : W.Basic k U) :
    W.Emb Y k U S (g ∘ f) :=
  ⟨j.toImm.comp i.toImm h, j.injOn.comp i.injOn (i.maps h)⟩

lemma congr (i : W.Emb X k U T f) (h : W.Basic k U) (hc : CdNear M N (k+1) f' U)
    (he : EqOn f' f U) : W.Emb X k U T f' :=
  ⟨i.toImm.congr h hc he, i.injOn.congr he.symm⟩

lemma phys_emb (i : W.Emb X k U T f) : W.g.IsoEmb X.g k (interior U) (interior T) f :=
  ⟨i.phys, i.injOn.mono interior_subset⟩

lemma inverse (i : W.Emb X k U T f) (h : W.Basic k U) (h' : X.Basic k T) {r : N → M}
    (hi : LeftInvOn r f U) (hc : CdNear N M (k+1) r (f '' U)) :
    X.Emb W k (f '' U) U r where
  cdNear := hc
  det := by
    rintro _ ⟨x, hx, rfl⟩
    have cf := i.cdAt_one hx
    have cr := (hc.cdAt (mem_image_of_mem _ hx)).of_le le_add_self
    have he : EqOn (r ∘ f) id U := hi
    have hj := h.jac_congr hx (cr.comp x cf) (M.reg_one x)
      (he.eventuallyEq_of_mem self_mem_nhdsWithin)
    rw [jac_comp x cr cf, jac_id] at hj
    have e := congrArg Matrix.det hj
    rw [Matrix.det_mul, Matrix.det_one] at e
    exact left_ne_zero_of_mul_eq_one e
  phys := by
    rw [i.interior_image h h']
    exact (i.phys_emb.inverse (hi.mono interior_subset)).toLocalIso
  face := by
    rw [i.face_image h h']
    rintro _ ⟨x, hx, rfl⟩
    rwa [hi hx.1]
  mark := by
    rw [i.face_image h h']
    rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, hi hx.1]
    exact (i.mark hx).symm
  injOn := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [hi hx, hi hy] at e
    rw [e]

lemma exists_oph [Nonempty M] (i : W.Emb X k U T f) (h : W.Basic k U) (h' : X.Basic k T) :
    ∃ e : OpenPartialHomeomorph M N, ⇑e = f ∧ U ⊆ e.source ∧
      CdOn M N (k+1) e e.source ∧ CdOn N M (k+1) e.symm e.target ∧
      X.Emb W k (f '' U) U e.symm := by
  obtain ⟨e, rfl, hu, cf, cr⟩ := i.cdNear.exists_oph le_add_self i.det i.injOn
    (fun x hx => (i.map_nhds h h' hx).trans
      ((i.relOpen_image h h').nhds_eq (mem_image_of_mem _ hx)).symm)
  exact ⟨e, rfl, hu, cf, cr, i.inverse h h' (e.leftInvOn.mono hu)
    ⟨_, e.open_target, (e.mapsTo.mono_left hu).image_subset, cr⟩⟩

lemma exists_inverse [Nonempty M] (i : W.Emb X k U T f) (h : W.Basic k U) (h' : X.Basic k T) :
    ∃ r, X.Emb W k (f '' U) U r ∧ LeftInvOn r f U := by
  obtain ⟨e, rfl, hu, -, -, hi⟩ := i.exists_oph h h'
  exact ⟨_, hi, e.leftInvOn.mono hu⟩

end Emb

/-! ## Transport -/

namespace Imm

variable (i : W.Imm X k U T f) (h : W.Basic k U) (h' : X.Basic k T)
include i h h'

lemma time_iff (hx : x ∈ U) {v : V 4} :
    X.h.time (f x) (jac M N f x *ᵥ v) ↔ W.h.time x v := by
  obtain ⟨a, -, -, he⟩ := i.conformalAt h h' hx
  rw [Lor.time, ← Cone.pull_time, he, Cone.scale_time]

lemma causal_iff (hx : x ∈ U) {v : V 4} :
    X.h.causal (f x) (jac M N f x *ᵥ v) ↔ W.h.causal x v := by
  obtain ⟨a, hp, -, he⟩ := i.conformalAt h h' hx
  rw [Lor.causal, ← Cone.pull_causal _ (i.det _ hx), he, Cone.scale_causal _ (pow_pos hp 2)]

section
variable [Lor.PathCalc] {y : M}

lemma temporalAt (hx : x ∈ U) {t : N → ℝ} (ht : X.h.TemporalAt t (f x)) :
    W.h.TemporalAt (t ∘ f) x :=
  ht.pull (i.cdAt_one hx) fun _ hv hn => ⟨(i.causal_iff h h' hx).mpr hv,
    mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (i.det x hx)) hn⟩

lemma map_causal' (hs : U' ⊆ U) (hm : MapsTo f U' T') (hc : W.h.Causal U' x y) :
    X.h.Causal T' (f x) (f y) :=
  hc.map hm (fun _ hx => i.cdAt_one (hs hx)) (fun _ hx _ => (i.causal_iff h h' (hs hx)).mpr)

lemma map_chron' (hs : U' ⊆ U) (hm : MapsTo f U' T') (hc : W.h.Chron U' x y) :
    X.h.Chron T' (f x) (f y) :=
  hc.map hm (fun _ hx => i.cdAt_one (hs hx)) (fun _ hx _ => (i.time_iff h h' (hs hx)).mpr)

lemma map_causal (hc : W.h.Causal U x y) : X.h.Causal T (f x) (f y) :=
  i.map_causal' h h' subset_rfl (i.maps h) hc

lemma map_chron (hc : W.h.Chron U x y) : X.h.Chron T (f x) (f y) :=
  i.map_chron' h h' subset_rfl (i.maps h) hc

end

lemma first {L : Mfd 3} {σ : L → M} {z : L} (hz : σ z ∈ U)
    (hc : CdAt L M 1 σ z) :
    ∃ a : ℝ, 0 < a ∧ X.h.first L (f ∘ σ) z = a • W.h.first L σ z := by
  obtain ⟨a, hp, -, he⟩ := i.conformalAt h h' hz
  have he' : pull (X.h.mat (f (σ z))) (jac M N f (σ z)) =
      a^2 • W.h.mat (σ z) := congrArg Cone.g he
  refine ⟨_, pow_pos hp 2, ?_⟩
  change pull (X.h.mat (f (σ z))) (jac _ _ _ _) = _
  rw [jac_comp z (i.cdAt_one hz) hc, pull_mul, he', smul_pull]
  rfl

lemma isParam {D : Set cyl} {σ : cyl → M} (p : W.IsParam k U D σ) :
    X.IsParam k T D (f ∘ σ) where
  isOpen := p.isOpen
  maps := i.face.comp p.maps
  mark q hq := (i.mark (p.maps hq)).trans (p.mark q hq)
  cd := (i.cdNear.of_le le_self_add).cdOn.comp p.cd (fun _ hq => (p.maps hq).1)
  conformal q hq := by
    obtain ⟨a, ha, he⟩ := i.first h h' (p.maps hq).1 ((p.cdAt hq).of_le h.one_le)
    obtain ⟨b, hb, he'⟩ := p.conformal q hq
    exact ⟨_, mul_pos ha hb, by rw [he, he', smul_smul]⟩
  time q hq := by
    have hx := (p.maps hq).1
    rw [Function.comp_apply, jac_comp q (i.cdAt_one hx) ((p.cdAt hq).of_le h.one_le),
      ← Matrix.mulVec_mulVec, i.time_iff h h' hx]
    exact p.time q hq

end Imm

lemma Dirichlet.transfer (h' : X.Dirichlet k T) (h : W.Basic k U)
    (i : W.Imm X k U T f) : W.Dirichlet k U where
  toBasic := h
  param_exists x hx := by
    have : Nonempty M := ⟨x⟩
    obtain ⟨A, ha, ho, j⟩ := i.exists_emb hx.1
    have hA := h.mono ho
    have d := h'.mono (j.relOpen_image hA h'.toBasic)
    obtain ⟨r, hr, hi⟩ := j.exists_inverse hA h'.toBasic
    obtain ⟨_, _, p, q, hq, he⟩ := d.param_exists (f x)
      ⟨mem_image_of_mem _ ha, (i.face hx).2⟩
    exact ⟨_, _, (hr.restrict subset_rfl ho.subset).isParam d.toBasic h p, q, hq,
      (congrArg r he).trans (hi ha)⟩

lemma Dirichlet.image (h : W.Dirichlet k U) (h' : X.Basic k T)
    (i : W.Imm X k U T f) : X.Dirichlet k (f '' U) := by
  have b := h'.mono (i.relOpen_image h.toBasic h')
  have j := i.mono subset_rfl (mapsTo_image f U)
  refine ⟨b, ?_⟩
  rw [i.face_image h.toBasic h']
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, _, p, q, hq, rfl⟩ := h.param_exists _ hx
  exact ⟨_, _, j.isParam h.toBasic b p, q, hq, rfl⟩

section
variable [CurvatureAPI]

lemma Local.transfer (h' : X.Local k T) (h : W.Basic k U)
    (i : W.Imm X k U T f) : W.Local k U :=
  ⟨h'.toDirichlet.transfer h i, i.phys.einstein h.low h'.einstein h.reg₂⟩

lemma Local.image (h : W.Local k U) (h' : X.Basic k T)
    (i : W.Imm X k U T f) : X.Local k (f '' U) := by
  refine ⟨h.toDirichlet.image h' i, ?_⟩
  rw [i.interior_image h.toBasic h']
  exact i.phys.einstein_image h.low h.einstein h'.reg₂

lemma Good.transfer (h' : X.Good k T) (h : W.Basic k U)
    (i : W.Emb X k U T f) : W.Good k U := by
  refine ⟨h'.toLocal.transfer h i.toImm, fun x hx y hy he => i.injOn hx.1 hy.1
    (h'.injOn (i.face hx) (i.face hy) ?_)⟩
  exact (i.mark hx).trans (he.trans (i.mark hy).symm)

lemma Good.image (h : W.Good k U) (h' : X.Basic k T)
    (i : W.Imm X k U T f) : X.Good k (f '' U) := by
  refine ⟨h.toLocal.image h' i, ?_⟩
  rw [i.face_image h.toBasic h']
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  exact congrArg f (h.injOn hx hy ((i.mark hx).symm.trans (he.trans (i.mark hy))))

end

/-! ## Pullback -/

def pullback (X : Wall N) (M : Mfd 4) (f : M → N) : Wall M where
  h := X.h.pullback M f
  Ω := X.Ω ∘ f
  mark := X.mark ∘ f

lemma Basic.pullback (h : X.Basic k T) (hr : Reg M 2)
    (ho : RelOpen U (f ⁻¹' T)) (hc : CdNear M N (k+1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (X.pullback M f).Basic k U where
  low := h.low
  high := h.high
  isOpen := by
    refine ⟨fun _ hx => h.nonneg (ho.subset hx), fun x hx => ?_⟩
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp (ho.mem x hx),
      (hc.cdAt hx).continuousAt.eventually (h.eventually (ho.subset hx))]
      with y hy hz using fun hp => hy (hz.mpr hp)
  regularNear := RegNear.pullback h.regularNear hr hc ho.subset hd
  cdNear := h.cdNear.comp (hc.of_le le_self_add) ho.subset
  transverse x hx := h.transverse_comp ⟨ho.subset hx.1, hx.2⟩
    ((hc.cdAt hx.1).of_le le_add_self) (hd x hx.1)

lemma Basic.pullback_imm (h : X.Basic k T) (hr : Reg M 2)
    (ho : RelOpen U (f ⁻¹' T)) (hc : CdNear M N (k+1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (X.pullback M f).Imm X k U T f :=
  Imm.of_conformal (h.pullback hr ho hc hd) h ho.subset hc
    (fun x _ => ⟨1, zero_lt_one, (one_mul _).symm, by rw [one_pow, Cone.scale_one]; rfl⟩)
    (fun _ _ => rfl)

lemma Local.pullback [CurvatureAPI] (h : X.Local k T) (hr : Reg M 2)
    (ho : RelOpen U (f ⁻¹' T)) (hc : CdNear M N (k+1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (X.pullback M f).Local k U :=
  h.transfer (h.toBasic.pullback hr ho hc hd) (h.pullback_imm hr ho hc hd)

lemma Dirichlet.pullback (h : X.Dirichlet k T) (hr : Reg M 2)
    (ho : RelOpen U (f ⁻¹' T)) (hc : CdNear M N (k+1) f U)
    (hd : ∀ x ∈ U, (jac M N f x).det ≠ 0) :
    (X.pullback M f).Dirichlet k U :=
  h.transfer (h.toBasic.pullback hr ho hc hd) (h.pullback_imm hr ho hc hd)

/-- A new compactification (same ambient manifold and positive region).
The metric and defining function need not agree via a common smooth
rescaling on the *other* side. -/
structure GaugeChange (W W' : Wall M) (k : ℕ∞ω) (U : Set M) : Prop where
  regularNear : RegNear W'.h k U
  cdNear : CdNear M line k W'.Ω U
  scale : ∀ x ∈ U, ∃ a : ℝ, 0 < a ∧ W'.Ω x = a * W.Ω x ∧
    W'.h.cone x = (W.h.cone x).scale (a^2)
  mark : EqOn W'.mark W.mark (W.face U)

namespace GaugeChange

variable {W' : Wall M}

lemma basic (e : W.GaugeChange W' k U) (h : W.Basic k U) : W'.Basic k U := by
  let r x := detRoot (W.h.mat x) (W'.h.mat x)
  have hr : CdNear M line k r U := detRoot_cdNear h.regularNear e.regularNear
  have he x (hx : x ∈ U) : 0 < r x ∧ W'.Ω x = r x * W.Ω x := by
    obtain ⟨_, hp, he, hm⟩ := e.scale x hx
    have hm' : W'.h.mat x = _ := congrArg Cone.g hm
    unfold r
    rw [hm', Cone.scale_g, detRoot_scale (h.good hx).det_ne hp]
    exact ⟨hp, he⟩
  have hd x (hx : x ∈ W.face U) : jac M line W'.Ω x ≠ 0 := by
    have c := (hr.cdAt hx.1).of_le h.one_le
    have d := (h.cdNear.cdAt hx.1).of_le h.one_le
    rw [h.jac_congr hx.1 ((e.cdNear.cdAt hx.1).of_le h.one_le) (c.mul d)
      (eventually_mem_nhdsWithin.mono fun y hy => (he y hy).2)]
    rw [jac_of_mul d c hx.2 (Eventually.of_forall fun _ => rfl)]
    exact smul_ne_zero (he x hx.1).1.ne' (h.transverse x hx)
  have hp x (hx : x ∈ U) : 0 ≤ W'.Ω x :=
    (he x hx).2.symm ▸ mul_nonneg (he x hx).1.le (h.nonneg hx)
  have hz x (hx : x ∈ U) : W'.Ω x = 0 ↔ W.Ω x = 0 := by
    rw [(he x hx).2, mul_eq_zero, or_iff_right (he x hx).1.ne']
  refine ⟨h.low, h.high, ⟨fun _ hx => hp _ hx, ?_⟩, e.regularNear, e.cdNear,
    fun x hx => hd x ⟨hx.1, (hz x hx.1).mp hx.2⟩⟩
  exact fun _ hx => eventually_nhdsWithin_iff.mpr
    ((h.eventually_iff e.cdNear hp (fun x hf => (hz x hf.1).mpr hf.2) hd hx).mono
      fun _ hy => hy.mpr)

lemma emb (e : W.GaugeChange W' k U) (h : W.Basic k U) :
    W.Emb W' k U U id := by
  refine ⟨Imm.of_conformal h (e.basic h) (mapsTo_id _) h.reg ?_ e.mark, injOn_id _⟩
  intro x hx
  obtain ⟨a, hp, he, hm⟩ := e.scale x hx
  exact ⟨a, hp, he, by rw [id_eq, jac_id, Cone.pull_one, hm]⟩

lemma dirichlet (e : W.GaugeChange W' k U) (h : W.Dirichlet k U) :
    W'.Dirichlet k U := by
  simpa only [image_id] using h.image (e.basic h.toBasic) (e.emb h.toBasic).toImm

lemma isLocal [CurvatureAPI] (e : W.GaugeChange W' k U) (h : W.Local k U) :
    W'.Local k U := by
  simpa only [image_id] using h.image (e.basic h.toBasic) (e.emb h.toBasic).toImm

lemma good [CurvatureAPI] (e : W.GaugeChange W' k U) (h : W.Good k U) :
    W'.Good k U := by
  simpa only [image_id] using h.image (e.basic h.toBasic) (e.emb h.toBasic).toImm

end GaugeChange

/-! ## Margins -/

namespace Around

variable {K K' : Set M}

lemma mono (h : W.Around k K) (hs : K' ⊆ K) : W.Around k K' := by
  obtain ⟨_, h, hu⟩ := h
  exact ⟨_, h, hs.trans hu⟩

lemma reg (h : W.Around k K) : CdNear M M (k+1) id K := by
  obtain ⟨_, h, hu⟩ := h
  exact h.reg.mono hu

lemma goodOn (h : W.Around k K) : W.h.GoodOn K := by
  obtain ⟨_, h, hu⟩ := h
  exact h.goodOn.mono hu

lemma nonneg (h : W.Around k K) (hx : x ∈ K) : 0 ≤ W.Ω x := by
  obtain ⟨_, h, hu⟩ := h
  exact h.nonneg (hu hx)

lemma low (h : W.Around k K) : 2 ≤ k := by obtain ⟨_, h, -⟩ := h; exact h.low

lemma high (h : W.Around k K) : k ≤ ∞ := by obtain ⟨_, h, -⟩ := h; exact h.high

lemma of_le (h : W.Around k K) (hl : 2 ≤ l) (hle : l ≤ k) : W.Around l K := by
  obtain ⟨_, h, hu⟩ := h
  exact ⟨_, h.of_le hl hle, hu⟩

end Around

/-- Maximal domain of local validity (no injectivity imposed). -/
def region (W : Wall M) (k : ℕ∞ω) : Set M := {x | ∃ U, W.Local k U ∧ x ∈ U}

lemma Local.around (h : W.Local k U) : W.Around k U := ⟨U, h, subset_rfl⟩

lemma Local.subset_region (h : W.Local k U) : U ⊆ W.region k := fun _ hx => ⟨_, h, hx⟩

lemma local_region (hl : 2 ≤ k) (hk : k ≤ ∞) (hr : Reg M 2) :
    W.Local k (W.region k) := by
  apply Local.of_cover hl hk hr
  rintro x ⟨_, h, hx⟩
  exact ⟨_, hx, h.subset_region, h⟩

namespace Around
variable {K K' : Set M}

lemma region (h : W.Around k K) : W.Local k (W.region k) := by
  obtain ⟨_, h, -⟩ := h
  exact local_region h.low h.high h.reg₂

lemma subset_region (h : W.Around k K) : K ⊆ W.region k := by
  obtain ⟨_, h, hu⟩ := h
  exact hu.trans h.subset_region

lemma union (h : W.Around k K) (h' : W.Around k K') : W.Around k (K ∪ K') :=
  ⟨_, h.region, union_subset h.subset_region h'.subset_region⟩

lemma compact_face (h : W.Around k K) (hc : IsCompact K) : IsCompact (W.face K) := by
  obtain ⟨U, h, hu⟩ := h
  have he : W.face K = K \ interior U := by
    ext x
    refine ⟨fun hx => ⟨hx.1, fun hn => (h.pos hn).ne' hx.2⟩, fun hx => ?_⟩
    exact ⟨hx.1, ((h.dichotomy (hu hx.1)).resolve_left hx.2).2⟩
  rw [he]
  exact hc.inter_right isOpen_interior.isClosed_compl

lemma compact_dom (h : W.Around k K) (hc : IsCompact K) : IsCompact (W.dom K) :=
  (h.compact_face hc).image_of_continuousOn
    (h.region.cd_mark.continuousOn.mono (face_mono h.subset_region))

lemma good_margin (h : W.Around k K) (hc : IsCompact K)
    (hi : InjOn W.mark (W.face K)) : ∃ U, W.Good k U ∧ K ⊆ U := by
  have hcf := h.compact_face hc
  obtain ⟨U, h, hu⟩ := h
  obtain ⟨O, ho, hs, hi⟩ := exists_open_injOn hcf hi
    (fun _ hx => h.cd_mark.continuousOn _ (face_mono hu hx))
    (fun _ hx => h.locally_inj (face_mono hu hx))
  refine ⟨U ∩ (O ∪ interior U),
    ⟨h.mono ((RelOpen.refl U).inter_open (ho.union isOpen_interior)), hi.mono ?_⟩, ?_⟩
  · rintro x ⟨⟨hx, hx' | hx'⟩, he⟩
    · exact ⟨hx', hx, he⟩
    · exact ((h.pos hx').ne' he).elim
  · intro x hx
    refine ⟨hu hx, ?_⟩
    rcases h.dichotomy (hu hx) with hp | hf
    · exact Or.inr hp
    · exact Or.inl (hs ⟨hx, hf.2⟩)

end Around

namespace Copy
variable {K K' : Set M} {L : Set N}

lemma around (c : W.Copy X k K f) : W.Around k K := by
  obtain ⟨_, _, h, -, hu, -⟩ := c
  exact ⟨_, h, hu⟩

lemma image (c : W.Copy X k K f) : X.Around k (f '' K) := by
  obtain ⟨_, _, h, h', hu, i⟩ := c
  exact ⟨_, h', ((i.maps h.toBasic).mono_left hu).image_subset⟩

lemma mono (c : W.Copy X k K f) (hs : K' ⊆ K) : W.Copy X k K' f := by
  obtain ⟨_, _, h, h', hu, i⟩ := c
  exact ⟨_, _, h, h', hs.trans hu, i⟩

lemma of_le (c : W.Copy X k K f) (hl : 2 ≤ l) (hle : l ≤ k) :
    W.Copy X l K f := by
  obtain ⟨_, _, h, h', hu, i⟩ := c
  exact ⟨_, _, h.of_le hl hle, h'.of_le hl hle, hu, i.of_le hle⟩

lemma restrict (c : W.Copy X k K f) (ho : X.Open T) (hm : MapsTo f K T) :
    ∃ A, W.Local k A ∧ K ⊆ A ∧ W.Emb X k A T f := by
  obtain ⟨U, _, h, h', hu, i⟩ := c
  have ha := ho.preimage i.cdNear.continuousOn
    (fun _ hx => h'.nonneg (i.maps h.toBasic hx))
  exact ⟨_, h.mono ha, fun _ hx => ⟨hu hx, hm hx⟩, i.mono ha.subset (fun _ hx => hx.2)⟩

lemma comp (d : X.Copy Y k L g) (c : W.Copy X k K f) (hm : MapsTo f K L) :
    W.Copy Y k K (g ∘ f) := by
  obtain ⟨_, _, h', h'', hl, j⟩ := d
  obtain ⟨_, h, hu, i⟩ := c.restrict h'.isOpen (hm.mono_right hl)
  exact ⟨_, _, h, h'', hu, j.comp i h.toBasic⟩

lemma exists_oph [Nonempty M] (c : W.Copy X k K f) :
    ∃ e : OpenPartialHomeomorph M N, ⇑e = f ∧ K ⊆ e.source ∧
      CdOn M N (k+1) e e.source ∧ CdOn N M (k+1) e.symm e.target ∧
      X.Copy W k (f '' K) e.symm := by
  obtain ⟨_, _, h, h', hu, i⟩ := c
  obtain ⟨_, he, hs, cf, cr, j⟩ := i.exists_oph h.toBasic h'.toBasic
  exact ⟨_, he, hu.trans hs, cf, cr, _, _, h'.mono (i.relOpen_image h.toBasic h'.toBasic),
    h, image_mono hu, j⟩

lemma injOn (c : W.Copy X k K f) : InjOn f K := by
  obtain ⟨_, _, -, -, hu, i⟩ := c
  exact i.injOn.mono hu

lemma cdNear (c : W.Copy X k K f) : CdNear M N (k+1) f K := by
  obtain ⟨_, _, -, -, hu, i⟩ := c
  exact i.cdNear.mono hu

lemma det (c : W.Copy X k K f) (hx : x ∈ K) : (jac M N f x).det ≠ 0 := by
  obtain ⟨_, _, -, -, hu, i⟩ := c
  exact i.det x (hu hx)

lemma conformalAt (c : W.Copy X k K f) (hx : x ∈ K) :
    ∃ a, W.Conformal X f x a := by
  obtain ⟨_, _, h, h', hu, i⟩ := c
  exact i.conformalAt h.toBasic h'.toBasic (hu hx)

lemma face_image (c : W.Copy X k K f) : X.face (f '' K) = f '' W.face K := by
  have hz (x) (hx : x ∈ K) : X.Ω (f x) = 0 ↔ W.Ω x = 0 := by
    obtain ⟨_, hp, he, -⟩ := c.conformalAt hx
    rw [he, mul_eq_zero, or_iff_right hp.ne']
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, he⟩
    exact ⟨_, ⟨hx, (hz x hx).mp he⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem _ hx.1, (hz x hx.1).mpr hx.2⟩

lemma mark (c : W.Copy X k K f) (hx : x ∈ W.face K) : X.mark (f x) = W.mark x := by
  obtain ⟨_, _, -, -, hu, i⟩ := c
  exact i.mark (face_mono hu hx)

lemma dom_image (c : W.Copy X k K f) : X.dom (f '' K) = W.dom K := by
  rw [dom, c.face_image, ← image_comp]
  exact EqOn.image_eq (fun _ hx => c.mark hx)

/-- Congruence on the closed half-germ. -/
lemma congr (c : W.Copy X k K f) (hc : CdNear M N (k+1) f' K)
    (he : ∀ x ∈ K, f' =ᶠ[𝓝[{y | 0 ≤ W.Ω y}] x] f) :
    W.Copy X k K f' := by
  obtain ⟨U, _, h, h', hu, i⟩ := c
  obtain ⟨O, ho, hs, hd⟩ := hc
  let A := interior {y | 0 ≤ W.Ω y → f' y = f y}
  have ha : K ⊆ A :=
    fun x hx => mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp (he x hx))
  have hu' : RelOpen (U ∩ (O ∩ A)) U := (RelOpen.refl U).inter_open (ho.inter isOpen_interior)
  have b := h.mono hu'
  refine ⟨_, _, b, h', subset_inter hu (subset_inter hs ha),
    (i.restrict hu'.subset subset_rfl).congr b.toBasic
      ⟨O, ho, fun _ hx => hx.2.1, hd⟩ ?_⟩
  exact fun _ hx => (interior_subset hx.2.2) (b.nonneg hx)

end Copy

lemma Around.copy_id {K : Set M} (h : W.Around k K) : W.Copy W k K id := by
  obtain ⟨_, h, hu⟩ := h
  exact ⟨_, _, h, h, hu, h.emb_id⟩

lemma Imm.copy {K : Set M} (i : W.Imm X k U T f) (h : W.Local k U) (h' : X.Local k T)
    (hu : K ⊆ U) (hc : IsCompact K) (hi : InjOn f K) : W.Copy X k K f := by
  have hl x (hx : x ∈ K) : ∃ A ∈ 𝓝[U] x, InjOn f A := by
    obtain ⟨_, hx', ho, j⟩ := i.exists_emb (hu hx)
    exact ⟨_, ho.mem x hx', j.injOn⟩
  obtain ⟨O, ho, hs, hi⟩ := exists_open_injOn hc hi
    (fun x hx => i.cdNear.continuousOn x (hu hx)) hl
  exact ⟨_, _, h.mono (RelOpen.open_inter ho (RelOpen.refl U)), h', subset_inter hs hu,
    i.restrict inter_subset_right subset_rfl, hi⟩

lemma copy_of_agree {K : Set M} {W' : Wall M}
    (h : W.Around k K) (h' : W'.Around k K)
    (he : ∀ x ∈ K, ∀ᶠ y in 𝓝[{y | 0 ≤ W.Ω y}] x,
      W'.h.cone y = W.h.cone y ∧ W'.Ω y = W.Ω y ∧
        (W.Ω y = 0 → W'.mark y = W.mark y)) :
    W.Copy W' k K id := by
  obtain ⟨U, h, hu⟩ := h
  obtain ⟨U', h', hu'⟩ := h'
  let G := {y | 0 ≤ W.Ω y → y ∈ U' ∧ W'.h.cone y = W.h.cone y ∧ W'.Ω y = W.Ω y ∧
      (W.Ω y = 0 → W'.mark y = W.mark y)}
  have hs : K ⊆ interior G := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp (he x hx), h'.eventually (hu' hx)]
      with y hy hz
    exact fun hp => ⟨hz.mpr ((hy hp).2.1.symm ▸ hp), hy hp⟩
  have b := h.mono ((RelOpen.refl U).inter_open (isOpen_interior (s := G)))
  have t := fun y (hy : y ∈ U ∩ interior G) => (interior_subset hy.2) (h.nonneg hy.1)
  refine ⟨_, _, b, h', subset_inter hu hs, Imm.of_conformal b.toBasic h'.toBasic
    (fun _ hx => (t _ hx).1) b.reg ?_ (fun _ hx => (t _ hx.1).2.2.2 hx.2), injOn_id _⟩
  intro x hx
  obtain ⟨_, hc, he, -⟩ := t x hx
  exact ⟨1, zero_lt_one, he.trans (one_mul _).symm,
    by rw [id_eq, jac_id, Cone.pull_one, one_pow, Cone.scale_one, hc]⟩

lemma Imm.of_local (h : W.Basic k U) (h' : X.Basic k T)
    (p : ∀ x ∈ U, ∃ A, x ∈ A ∧ W.Basic k A ∧ W.Imm X k A T f) :
    W.Imm X k U T f := by
  refine Imm.of_conformal h h' ?_ (cdNear_iff.mpr ?_) ?_ ?_
  · intro x hx
    obtain ⟨_, ha, b, i⟩ := p x hx
    exact i.maps b ha
  · intro x hx
    obtain ⟨_, ha, -, i⟩ := p x hx
    exact i.cdNear.eventually ha
  · intro x hx
    obtain ⟨_, ha, b, i⟩ := p x hx
    exact i.conformalAt b h' ha
  · intro x hx
    obtain ⟨_, ha, -, i⟩ := p x hx.1
    exact i.mark ⟨ha, hx.2⟩

lemma Copy.of_pointwise {K : Set M} (hc : IsCompact K) (hi : InjOn f K) (hne : K.Nonempty)
    (p : ∀ x ∈ K, W.Copy X k {x} f) : W.Copy X k K f := by
  obtain ⟨x, hx⟩ := hne
  have h := (p x hx).around.region
  have h' := (p x hx).image.region
  let A := {y | ∃ U, y ∈ U ∧ W.Local k U ∧ W.Imm X k U (X.region k) f}
  have hs : K ⊆ A := by
    intro y hy
    obtain ⟨_, _, h, h', hu, i⟩ := p y hy
    exact ⟨_, hu rfl, h, i.toImm.restrict subset_rfl h'.subset_region⟩
  have ha : W.Local k A := by
    apply Local.of_cover h.low h.high h.reg₂
    rintro y ⟨_, hy, h, i⟩
    exact ⟨_, hy, fun _ hz => ⟨_, hz, h, i⟩, h⟩
  refine (Imm.of_local ha.toBasic h'.toBasic ?_).copy ha h' hs hc hi
  rintro y ⟨_, hy, h, i⟩
  exact ⟨_, hy, h.toBasic, i⟩

end Wall

/-! ## Marking changes -/

lemma cyl_time_axis (q : cyl) :
    (Cone.ofSlice (cylMetric q)).time (Pi.single 0 1) := by
  rw [Cone.ofSlice_time, bil_single, cylMetric_zero_zero]
  norm_num

namespace IsWarp

variable {b : cyl → cyl} {z : cyl → ℝ} (h : IsWarp b z)
include h

lemma det (q : cyl) : (jac cyl cyl b q).det ≠ 0 := by
  apply mulVec_injective_iff_det_ne.mp
  suffices (cyl.pullback cyl b cylMetric q).det ≠ 0 from Wall.injective_of_pull this
  rw [h.conformal, Matrix.det_smul]
  exact mul_ne_zero (pow_pos (pow_pos (h.pos q) _) _).ne' (sliced_cylMetric q).det_ne

lemma cone (q : cyl) :
    (Cone.ofSlice (cylMetric (b q))).pull (jac cyl cyl b q) =
      (Cone.ofSlice (cylMetric q)).scale (z q ^ 2) := by
  have hp := pow_pos (h.pos q) 2
  refine ((sliced_cylMetric _).good.pull (h.det q)).eq_of_time
    ((sliced_cylMetric q).good.scale hp) (h.conformal q) ?_ (cyl_time_axis q)
  rw [Cone.pull_time, Cone.ofSlice_time, ← bil_pull]
  have he : pull (cylMetric (b q)) (jac cyl cyl b q) = _ := h.conformal q
  rw [he, smul_bil, bil_single, cylMetric_zero_zero, mul_neg_one, Matrix.mulVec_single_one]
  exact ⟨neg_neg_of_pos hp, h.time q⟩

lemma time_iff (q : cyl) {v : V 3} :
    (Cone.ofSlice (cylMetric (b q))).time (jac cyl cyl b q *ᵥ v) ↔
      (Cone.ofSlice (cylMetric q)).time v := by
  rw [← Cone.pull_time, h.cone, Cone.scale_time]

omit h in
lemma of_cone (hc : Cd cyl cyl ∞ b) (hb : Function.Bijective b)
    (hp : ∀ q, 0 < z q)
    (he : ∀ q, (Cone.ofSlice (cylMetric (b q))).pull (jac cyl cyl b q) =
      (Cone.ofSlice (cylMetric q)).scale (z q ^ 2)) :
    IsWarp b z where
  cd := hc
  bij := hb
  pos := hp
  conformal q := congrArg Cone.g (he q)
  time q := by
    have ht : (Cone.ofSlice (cylMetric (b q))).time (jac cyl cyl b q *ᵥ Pi.single 0 1) := by
      rw [← Cone.pull_time, he]
      exact cyl_time_axis q
    rw [Matrix.mulVec_single_one] at ht
    exact ht.2

lemma cd_one : Cd cyl cyl 1 b := h.cd.of_le (by decide)

lemma comp {b' : cyl → cyl} {z' : cyl → ℝ} (h' : IsWarp b' z') :
    IsWarp (b ∘ b') (fun q => z (b' q) * z' q) := by
  refine of_cone (h.cd.comp h'.cd) (h.bij.comp h'.bij)
    (fun q => mul_pos (h.pos _) (h'.pos q)) fun q => ?_
  rw [jac_comp q h.cd_one.cdAt h'.cd_one.cdAt, Function.comp_apply,
    Cone.pull_mul, h.cone, Cone.pull_scale, h'.cone, Cone.scale_scale, mul_pow]

lemma inverse {a : cyl → cyl} (hl : Function.LeftInverse a b) :
    IsWarp a (fun q => (z (a q))⁻¹) := by
  have hr : Function.RightInverse a b := by
    intro q
    obtain ⟨p, rfl⟩ := h.bij.2 q
    rw [hl]
  have hc : Cd cyl cyl ∞ a := by
    obtain ⟨e, rfl, he, ce⟩ := h.cd.cdOn.inverse (by decide) isOpen_univ
      (fun q _ => h.det q) h.bij.1.injOn
    have eq : a = e.symm := by
      ext1 q
      obtain ⟨p, rfl⟩ := h.bij.2 q
      rw [hl, e.left_inv (by rw [← he]; trivial)]
    rw [eq]
    intro q
    obtain ⟨p, rfl⟩ := h.bij.2 q
    exact ce.cdAt (e.open_target.mem_nhds (e.map_source (by rw [← he]; trivial)))
  refine of_cone hc ⟨hr.injective, hl.surjective⟩
    (fun _ => inv_pos.mpr (h.pos _)) fun q => ?_
  have hj := jac_comp q h.cd_one.cdAt ((hc q).of_le (by decide : (1:ℕ∞ω) ≤ ∞))
  rw [show b ∘ a = id from funext hr, jac_id] at hj
  have he := congrArg (fun c : Cone 3 => c.pull (jac cyl cyl a q)) (h.cone (a q))
  rw [← Cone.pull_mul, ← hj, Cone.pull_one, hr, Cone.pull_scale] at he
  rw [inv_pow, he, Cone.scale_scale, inv_mul_cancel₀ (pow_pos (h.pos _) 2).ne', Cone.scale_one]

lemma invFun :
    IsWarp (Function.invFun b) (fun q => (z (Function.invFun b q))⁻¹) :=
  h.inverse (Function.leftInverse_invFun h.bij.1)

end IsWarp

lemma cylShift_comp (s t : ℝ) : cylShift s ∘ cylShift t = cylShift (t+s) := by
  ext1 q
  simp [cylShift, add_assoc]

lemma cylShift_zero : cylShift 0 = id := by ext1; simp [cylShift]

lemma cd_cylShift {k : ℕ∞ω} (s : ℝ) : Cd cyl cyl k (cylShift s) :=
  ((cd_fst reg_line).add cd_const).prodMk (cd_snd (sph.reg 2 _))

lemma jac_cylShift (s : ℝ) (q : cyl) : jac cyl cyl (cylShift s) q = 1 := by
  have h := (((hasJacAt_fst (M := line) (N := sph 2) (z := q)).add
    (hasJacAt_const (y := s))).prodMk hasJacAt_snd).jac
  rw [add_zero] at h
  have hi := ((hasJacAt_fst (M := line) (N := sph 2) (z := q)).prodMk hasJacAt_snd).jac
  exact h.trans (hi.symm.trans jac_id)

lemma isWarp_cylShift (s : ℝ) : IsWarp (cylShift s) (fun _ => 1) where
  cd := cd_cylShift s
  bij := by
    have hl : Function.LeftInverse (cylShift (-s)) (cylShift s) :=
      fun q => by simp [cylShift]
    have hr : Function.RightInverse (cylShift (-s)) (cylShift s) :=
      fun q => by simp [cylShift]
    exact ⟨hl.injective, hr.surjective⟩
  pos _ := zero_lt_one
  conformal q := by
    change pull _ (jac _ _ _ _) = _
    rw [jac_cylShift, pull_one, one_pow, one_smul]
    apply bil_ext
    intro v w
    rw [bil_cylMetric, bil_cylMetric]
    rfl
  time _ := by rw [jac_cylShift, Matrix.one_apply_eq]; exact zero_lt_one

lemma cylRev_rev (q : cyl) : cylRev (cylRev q) = q := by simp [cylRev]

lemma cylRev_involutive : Function.Involutive cylRev := cylRev_rev

lemma cd_cylRev {k : ℕ∞ω} : Cd cyl cyl k cylRev :=
  (cd_fst reg_line).neg.prodMk (cd_snd (sph.reg 2 _))

lemma jac_cylRev (q : cyl) (v : V 3) :
    jac cyl cyl cylRev q *ᵥ v = tx (-v 0) (sp v) := by
  have h : jac cyl cyl cylRev q = vstack (-fstMat 1 2) (sndMat 1 2) :=
    ((hasJacAt_fst (M := line)).neg.prodMk hasJacAt_snd).jac
  rw [h, vstack_mulVec, Matrix.neg_mulVec, fstMat_mulVec, sndMat_mulVec]
  funext i
  fin_cases i <;> rfl

lemma cylRev_pull (q : cyl) :
    pull (cylMetric (cylRev q)) (jac cyl cyl cylRev q) = cylMetric q := by
  apply bil_ext
  intro v w
  rw [bil_pull, jac_cylRev, jac_cylRev, bil_cylMetric, bil_cylMetric,
    tx_zero, tx_zero, sp_tx, sp_tx, neg_mul_neg]
  rfl

lemma jac_cylRev_axis (q : cyl) :
    jac cyl cyl cylRev q *ᵥ Pi.single 0 1 = -Pi.single 0 1 := by
  rw [jac_cylRev, sp_single_zero, tx_single_zero, Pi.single_eq_same, Pi.single_neg]

lemma cylRev_cone (q : cyl) :
    (Cone.ofSlice (cylMetric (cylRev q))).pull (jac cyl cyl cylRev q) =
      (Cone.ofSlice (cylMetric q)).reverse := by
  refine Cone.eq (cylRev_pull q) (fun v => ?_)
  rw [Cone.pull_time, Cone.reverse_time, Cone.ofSlice_time, Cone.ofSlice_time,
    ← bil_pull, cylRev_pull, jac_cylRev, tx_zero, bil_neg_neg]
  rfl

lemma IsWarp.rev {b : cyl → cyl} {z : cyl → ℝ} (h : IsWarp b z) :
    IsWarp (cylRev ∘ b ∘ cylRev) (z ∘ cylRev) := by
  refine .of_cone (cd_cylRev.comp (h.cd.comp cd_cylRev))
    (cylRev_involutive.bijective.comp (h.bij.comp cylRev_involutive.bijective))
    (fun _ => h.pos _) fun q => ?_
  rw [jac_comp q cd_cylRev.cdAt (h.cd_one.comp cd_cylRev).cdAt,
    jac_comp q h.cd_one.cdAt cd_cylRev.cdAt]
  simp only [Function.comp_apply]
  rw [Cone.pull_mul, cylRev_cone, Cone.pull_mul, Cone.pull_reverse, Cone.pull_reverse,
    h.cone, Cone.pull_scale, cylRev_cone, Cone.scale_reverse, Cone.reverse_reverse]

namespace Wall

variable {M N : Mfd 4} {W : Wall M} {X : Wall N} {k : ℕ∞ω}
  {U : Set M} {T : Set N} {b : cyl → cyl} {z : cyl → ℝ} {f : M → N}
  {D : Set cyl} {p : cyl → M}

lemma ext {W' : Wall M} (hh : W.h = W'.h) (ho : W.Ω = W'.Ω) (hm : W.mark = W'.mark) :
    W = W' := by cases W; cases W'; congr

lemma remark_id (W : Wall M) : W.remark id = W := rfl

lemma remark_comp (W : Wall M) (a b : cyl → cyl) :
    W.remark (a ∘ b) = (W.remark b).remark a := rfl

lemma reverse_g (W : Wall M) : W.reverse.g = W.g.reverse := rfl

lemma reverse_reverse (W : Wall M) : W.reverse.reverse = W :=
  ext (Lor.reverse_reverse _) rfl (funext fun _ => cylRev_rev _)

lemma reverse_remark (W : Wall M) (b : cyl → cyl) :
    (W.remark b).reverse = W.reverse.remark (cylRev ∘ b ∘ cylRev) :=
  ext rfl rfl (funext fun x => congrArg (cylRev ∘ b) (cylRev_rev (W.mark x)).symm)

lemma remark_dom (W : Wall M) (b : cyl → cyl) (U : Set M) :
    (W.remark b).dom U = b '' W.dom U :=
  image_comp b W.mark (W.face U)

lemma reverse_dom (W : Wall M) (U : Set M) :
    W.reverse.dom U = cylRev '' W.dom U :=
  image_comp cylRev W.mark (W.face U)

lemma Basic.remark (h : W.Basic k U) (b : cyl → cyl) : (W.remark b).Basic k U :=
  { h with }

lemma Basic.reverse (h : W.Basic k U) : W.reverse.Basic k U := by
  obtain ⟨_, ho, hr⟩ := h.regularNear
  exact { h with regularNear := ⟨_, ho, hr.reverse⟩ }

lemma first_precomp {L L' : Mfd 3} {σ : L → M} {a : L' → L} {x : L'}
    (g : Lor M) (hc : CdAt L M 1 σ (a x)) (ha : CdAt L' L 1 a x) :
    g.first L' (σ ∘ a) x = pull (g.first L σ (a x)) (jac L' L a x) := by
  change pull _ (jac _ _ _ _) = _
  rw [jac_comp _ hc ha, pull_mul]
  rfl

lemma IsParam.remark (hp : W.IsParam k U D p) (h : W.Basic k U)
    (hb : IsWarp b z) {a : cyl → cyl} (hi : Function.LeftInverse a b) :
    (W.remark b).IsParam k U (a ⁻¹' D) (p ∘ a) where
  isOpen := hp.isOpen.preimage (hb.inverse hi).cd.continuous
  maps _ hq := hp.maps hq
  mark q hq := by
    obtain ⟨q, rfl⟩ := hb.bij.2 q
    change b (W.mark (p (a (b q)))) = _
    rw [hp.mark _ hq, hi q]
  cd := hp.cd.comp ((hb.inverse hi).cd.of_le h.high).cdOn (mapsTo_preimage _ _)
  conformal q hq := by
    have ha := hb.inverse hi
    obtain ⟨r, hr, he⟩ := hp.conformal _ hq
    have e : pull (cylMetric (a q)) (jac cyl cyl a q) = _ := ha.conformal q
    refine ⟨_, mul_pos hr (pow_pos (ha.pos q) 2), ?_⟩
    change W.h.first cyl (p ∘ a) q = _
    rw [first_precomp _ ((hp.cdAt hq).of_le h.one_le) ha.cd_one.cdAt,
      he, smul_pull, e, smul_smul]
  time q hq := by
    have ha := hb.inverse hi
    rw [jac_comp q ((hp.cdAt hq).of_le h.one_le) ha.cd_one.cdAt,
      ← Matrix.mulVec_mulVec]
    exact (hp.time_iff h hq _).mpr ((ha.time_iff q).mpr (cyl_time_axis q))

lemma IsParam.reverse (hp : W.IsParam k U D p) (h : W.Basic k U) :
    W.reverse.IsParam k U (cylRev ⁻¹' D) (p ∘ cylRev) where
  isOpen := hp.isOpen.preimage (cd_cylRev (k := k)).continuous
  maps _ hq := hp.maps hq
  mark q hq := (congrArg cylRev (hp.mark _ hq)).trans (cylRev_rev q)
  cd := hp.cd.comp cd_cylRev.cdOn (mapsTo_preimage _ _)
  conformal q hq := by
    obtain ⟨r, hr, he⟩ := hp.conformal _ hq
    refine ⟨r, hr, ?_⟩
    change W.h.first cyl (p ∘ cylRev) q = _
    rw [first_precomp _ ((hp.cdAt hq).of_le h.one_le) cd_cylRev.cdAt,
      he, smul_pull, cylRev_pull]
  time q hq := by
    change W.h.time (p (cylRev q)) (-(jac cyl M (p ∘ cylRev) q *ᵥ _))
    rw [jac_comp q ((hp.cdAt hq).of_le h.one_le) cd_cylRev.cdAt,
      ← Matrix.mulVec_mulVec, jac_cylRev_axis, Matrix.mulVec_neg, neg_neg]
    exact hp.time _ hq

lemma Dirichlet.remark (h : W.Dirichlet k U) (hb : IsWarp b z) :
    (W.remark b).Dirichlet k U where
  toBasic := h.toBasic.remark b
  param_exists x hx := by
    obtain ⟨D, p, hp, q, hq, rfl⟩ := h.param_exists _ hx
    have hi := Function.leftInverse_invFun hb.bij.1
    exact ⟨_, _, hp.remark h.toBasic hb hi, b q,
      show Function.invFun b (b q) ∈ D from (hi q).symm ▸ hq, congrArg p (hi q)⟩

lemma Dirichlet.reverse (h : W.Dirichlet k U) : W.reverse.Dirichlet k U where
  toBasic := h.toBasic.reverse
  param_exists x hx := by
    obtain ⟨D, p, hp, q, hq, rfl⟩ := h.param_exists _ hx
    exact ⟨_, _, hp.reverse h.toBasic, cylRev q,
      show cylRev (cylRev q) ∈ D from (cylRev_rev q).symm ▸ hq,
      congrArg p (cylRev_rev q)⟩

lemma Local.remark (h : W.Local k U) (hb : IsWarp b z) : (W.remark b).Local k U :=
  ⟨h.toDirichlet.remark hb, h.einstein⟩

lemma Local.reverse (h : W.Local k U) : W.reverse.Local k U :=
  ⟨h.toDirichlet.reverse, h.einstein.reverse⟩

lemma Good.remark (h : W.Good k U) (hb : IsWarp b z) : (W.remark b).Good k U :=
  ⟨h.toLocal.remark hb, fun _ hx _ hy he => h.injOn hx hy (hb.bij.1 he)⟩

lemma Good.reverse (h : W.Good k U) : W.reverse.Good k U :=
  ⟨h.toLocal.reverse, fun _ hx _ hy he => h.injOn hx hy (cylRev_involutive.injective he)⟩

lemma Imm.remark (i : W.Imm X k U T f) (b : cyl → cyl) :
    (W.remark b).Imm (X.remark b) k U T f :=
  ⟨i.cdNear, i.det, i.phys, i.face, fun _ hx => congrArg b (i.mark hx)⟩

lemma Imm.reverse (i : W.Imm X k U T f) : W.reverse.Imm X.reverse k U T f :=
  ⟨i.cdNear, i.det, i.phys.reverse, i.face, fun _ hx => congrArg cylRev (i.mark hx)⟩

lemma Emb.remark (i : W.Emb X k U T f) (b : cyl → cyl) :
    (W.remark b).Emb (X.remark b) k U T f :=
  ⟨i.toImm.remark b, i.injOn⟩

lemma Emb.reverse (i : W.Emb X k U T f) : W.reverse.Emb X.reverse k U T f :=
  ⟨i.toImm.reverse, i.injOn⟩

variable {K : Set M}

lemma Around.remark (h : W.Around k K) (hb : IsWarp b z) : (W.remark b).Around k K := by
  obtain ⟨_, h, hu⟩ := h
  exact ⟨_, h.remark hb, hu⟩

lemma Around.reverse (h : W.Around k K) : W.reverse.Around k K := by
  obtain ⟨_, h, hu⟩ := h
  exact ⟨_, h.reverse, hu⟩

lemma Copy.remark (c : W.Copy X k K f) (hb : IsWarp b z) :
    (W.remark b).Copy (X.remark b) k K f := by
  obtain ⟨_, _, h, h', hu, i⟩ := c
  exact ⟨_, _, h.remark hb, h'.remark hb, hu, i.remark b⟩

lemma Copy.reverse (c : W.Copy X k K f) :
    W.reverse.Copy X.reverse k K f := by
  obtain ⟨_, _, h, h', hu, i⟩ := c
  exact ⟨_, _, h.reverse, h'.reverse, hu, i.reverse⟩

/-! ## Connectivity and rigidity -/

namespace Basic

lemma connected_patch (h : W.Basic k U) {x : M} (hx : x ∈ U) :
    ∃ A, x ∈ A ∧ RelOpen A U ∧ IsPreconnected (interior A) := by
  rcases h.dichotomy hx with hp | hf
  · have ho : IsOpen (connectedComponentIn (interior U) x) :=
      isOpen_interior.connectedComponentIn
    refine ⟨_, mem_connectedComponentIn hp, ⟨(connectedComponentIn_subset _ _).trans
      interior_subset, fun _ hy => nhdsWithin_le_nhds (ho.mem_nhds hy)⟩, ?_⟩
    rw [ho.interior_eq]
    exact isPreconnected_connectedComponentIn
  obtain ⟨e, he, -, heq, heU⟩ := h.chart hf
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source he)
  let B := Metric.ball (e x) r
  let S := e.source ∩ e ⁻¹' B
  have ho : IsOpen S := e.isOpen_inter_preimage Metric.isOpen_ball
  have ha := (RelOpen.refl U).inter_open ho
  refine ⟨U ∩ S, ⟨hx, he, Metric.mem_ball_self hr⟩, ha, ?_⟩
  let f : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let H := {z | 0 < f z}
  have hc : Convex ℝ (B ∩ H) :=
    (convex_ball ..).inter (convex_halfSpace_gt f.isLinear _)
  suffices interior (U ∩ S) = e.symm '' (B ∩ H) by
    rw [this]
    exact hc.isPreconnected.image _ (e.continuousOn_symm.mono (inter_subset_left.trans hs))
  rw [interior_inter, ho.interior_eq]
  apply Subset.antisymm
  · rintro y ⟨hp, hy, hb⟩
    exact ⟨e y, ⟨hb, (show 0 < e y 0 from (heq y).symm ▸ h.pos hp)⟩, e.left_inv hy⟩
  · rintro _ ⟨z, ⟨hb, hp⟩, rfl⟩
    have hy := e.map_target (hs hb)
    have hp' : 0 < W.Ω (e.symm z) := by rw [← heq, e.right_inv (hs hb)]; exact hp
    exact ⟨h.interior_iff.mpr ⟨(heU _ hy).mpr hp'.le, hp'⟩, hy,
      (show e (e.symm z) ∈ B by rw [e.right_inv (hs hb)]; exact hb)⟩

lemma interior_preconnected (h : W.Basic k U) (hc : IsPreconnected U) :
    IsPreconnected (interior U) := by
  intro A B oa ob cov ha hb
  have hu : U ⊆ _root_.closure (interior U ∩ A) ∪ _root_.closure (interior U ∩ B) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left cov]
    exact h.closure
  obtain ⟨x, hx, hxa, hxb⟩ := isPreconnected_closed_iff.mp hc _ _
    isClosed_closure isClosed_closure hu
    (ha.mono (fun _ hy => ⟨interior_subset hy.1, subset_closure hy⟩))
    (hb.mono (fun _ hy => ⟨interior_subset hy.1, subset_closure hy⟩))
  obtain ⟨V, hxv, ho, hv⟩ := h.connected_patch hx
  have ne {D} (hd : x ∈ _root_.closure (interior U ∩ D)) : (interior V ∩ D).Nonempty := by
    obtain ⟨y, hy, hy'⟩ := ((mem_closure_iff_frequently.mp hd).and_eventually
      (eventually_nhdsWithin_iff.mp (ho.mem x hxv))).exists
    rw [ho.interior_eq]
    exact ⟨y, ⟨hy' (interior_subset hy.1), hy.1⟩, hy.2⟩
  exact (hv A B oa ob ((interior_mono ho.subset).trans cov) (ne hxa) (ne hxb)).mono
    (fun _ hy => ⟨interior_mono ho.subset hy.1, hy.2⟩)

lemma component (h : W.Basic k U) (x : M) : RelOpen (connectedComponentIn U x) U := by
  refine ⟨connectedComponentIn_subset .., fun y hy => ?_⟩
  obtain ⟨V, hy', ho, hv⟩ := h.connected_patch (connectedComponentIn_subset _ _ hy)
  have hc := hv.subset_closure interior_subset (h.mono ho).closure
  exact mem_of_superset (ho.mem _ hy')
    (by rw [connectedComponentIn_eq hy]; exact hc.subset_connectedComponentIn hy' ho.subset)

end Basic

namespace Imm
variable [Lor.GeoAPI] {x : M} {f' : M → N}

lemma eqOn (i : W.Imm X k U T f) (i' : W.Imm X k U T f')
    (h : W.Basic k U) (h' : X.Basic k T) (hc : IsPreconnected U)
    (hx : x ∈ interior U) (he : f x = f' x) (hj : jac M N f x = jac M N f' x) :
    EqOn f f' U := by
  have hi := (i.phys.of_le h.one_le).eqOn (i'.phys.of_le h.one_le)
    (h.phys.of_le h.low) (h'.phys.of_le h.low) (h.interior_preconnected hc) hx he hj
  intro y hy
  exact tendsto_nhds_unique_of_frequently_eq (i.cdAt_one hy).continuousAt
    (i'.cdAt_one hy).continuousAt
    ((mem_closure_iff_frequently.mp (h.closure hy)).mono fun _ hy => hi hy)

lemma eqOn_of_germ (i : W.Imm X k U T f) (i' : W.Imm X k U T f')
    (h : W.Basic k U) (h' : X.Basic k T) (hc : IsPreconnected U)
    (hx : x ∈ U) (he : f =ᶠ[𝓝[U] x] f') : EqOn f f' U := by
  obtain ⟨y, hy, he'⟩ := ((mem_closure_iff_frequently.mp (h.closure hx)).and_eventually
    (eventually_nhdsWithin_iff.mp he).eventually_nhds).exists
  have he'' : f =ᶠ[𝓝 y] f' :=
    (he'.and (isOpen_interior.eventually_mem hy)).mono fun _ hz => hz.1 (interior_subset hz.2)
  exact i.eqOn i' h h' hc hy he''.self_of_nhds (jac_congr he'')

lemma rigid (i : W.Imm X k U T f) (i' : W.Imm X k U T f')
    (h : W.Basic k U) (h' : X.Basic k T)
    (hs : K ⊆ U) (hc : IsPreconnected K)
    (hx : x ∈ K) (he : f =ᶠ[𝓝[U] x] f') {y : M} (hy : y ∈ K) :
    f =ᶠ[𝓝[U] y] f' := by
  have o := h.component x
  have sk := hc.subset_connectedComponentIn hx hs
  have e := (i.restrict o.subset subset_rfl).eqOn_of_germ
    (i'.restrict o.subset subset_rfl) (h.mono o) h' isPreconnected_connectedComponentIn
    (sk hx) (by rw [o.nhds_eq (sk hx)]; exact he)
  exact e.eventuallyEq_of_mem (o.mem y (sk hy))

end Imm

lemma Copy.rigid [Lor.GeoAPI] {f' : M → N}
    (c : W.Copy X k K f) (c' : W.Copy X k K f')
    (hc : IsPreconnected K) {x : M} (hx : x ∈ K)
    (he : f =ᶠ[𝓝[{y | 0 ≤ W.Ω y}] x] f') {y : M} (hy : y ∈ K) :
    f =ᶠ[𝓝[{y | 0 ≤ W.Ω y}] y] f' := by
  obtain ⟨U, _, h, b, hu, i⟩ := c
  obtain ⟨U', _, h', b', hu', i'⟩ := c'
  have o := h.isOpen.inter h'.isOpen
  rw [← o.nhds_eq ⟨hu hy, hu' hy⟩]
  rw [← o.nhds_eq ⟨hu hx, hu' hx⟩] at he
  exact (i.toImm.restrict inter_subset_left b.subset_region).rigid
    (i'.toImm.restrict inter_subset_right b'.subset_region)
    (h.mono (o.mono inter_subset_left h.isOpen.subset)).toBasic
    b.around.region.toBasic (subset_inter hu hu') hc hx he hy

end Wall

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
