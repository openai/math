module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Regular
public import OAI.Analysis.VectorCalculus.LieDerivative
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.Fourier.RectangularTorus.Periodize


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets

open Set Function RN
open scoped ContDiff FastNormed FastVector

variable {X Z b b' : Wind} {I : Set ℝ}

namespace Moves
variable (h : Moves X)
include h

lemma cx_inv (hX : SpatialContDiffOn ∞ X (I ×ˢ univ)) :
    SpatialContDiffOn ∞ (fun t => invFun (X t)) (I ×ˢ univ) :=
  hX.inverse (by simp) le_rfl isOpen_univ isOpen_univ
    (fun t _ y _ => ⟨trivial, h.right t y⟩) (fun t _ _ _ => h.isInvertible t _)
    fun t _ => (h.left t).injective.injOn

lemma cx_carry (hX : SpatialContDiffOn ∞ X (I ×ˢ univ)) (hb : SpatialContDiffOn ∞ b (I ×ˢ univ)) :
    SpatialContDiffOn ∞ (fun t => carry (X t) (b t)) (I ×ˢ univ) := by
  have hi := h.cx_inv hX
  unfold carry pullTwo
  simp_rw [jacobian_eq_fderiv, ofRealMat_real]
  exact ((hi.fderiv (by decide : (∞:ℕ∞ω) + 1 ≤ ∞)).postcomp _ contDiff_adjug).clm_apply
    (hb.comp hi (fun _ hx => ⟨hx.1, trivial⟩))

lemma divg_carry (hb : Good b) (t) (hd : coordDivergence (b t) = 0) :
    coordDivergence (carry (X t) (b t)) = 0 := by
  funext x
  rw [carry, coordDivergence_pullTwo
    ((h.good_inv.smooth t).contDiffAt.of_le (by decide)) (hb.diff ..),
    hd, Pi.zero_apply, mul_zero]
  rfl

lemma carry_pullTwo (t) (w) :
    carry (X t) (pullTwo (X t) w) = w := by
  funext x
  rw [carry, ← pullTwo_comp (h.good.diff t _) (h.good_inv.diff t _),
    show (fun y => X t (invFun (X t) y)) = id from funext (h.apply_inv t),
    pullTwo_id]

lemma placed_pullOne (t) (w) :
    placed (X t) (pullOne (X t) w) ∘ invFun (X t) = w := by
  funext x
  rw [h.placed_comp_inv, ← pullOne_comp (h.good.diff t _) (h.good_inv.diff t _),
    show (fun y => X t (invFun (X t) y)) = id from funext (h.apply_inv t),
    pullOne_id]

end Moves

/-- Spatial velocity gradient. -/
def RN.strain (X Z : Wind) : Tensor := dx Z * invT (dx X)

/-- Trace of that gradient. -/
def RN.expansion (X Z : Wind) : Scalar := fun t x => mtrace (strain X Z t x)

namespace Moves

variable (h : Moves X)
include h

lemma strain_eq (hZ : Good Z) (t x) :
    strain X Z t x = fderiv ℝ (Z t ∘ invFun (X t)) (X t x) := by
  rw [fderiv_comp _ (hZ.diff ..) (h.good_inv.diff ..), h.fderiv_inv_apply, h.inv_apply]
  rfl

lemma strain_mul (Z t x) : strain X Z t x * dx X t x = dx Z t x := by
  change (dx Z t x * (dx X t x).inverse) * _ = _
  rw [mul_assoc, mat_inverse_mul (show (dx X t x).det ≠ 0 from (h.det_pos t x).ne'), mul_one]

lemma expansion_eq (hZ : Good Z) (t x) :
    expansion X Z t x = coordDivergence (Z t ∘ invFun (X t)) (X t x) := by
  rw [expansion, h.strain_eq hZ, ← jacobian_eq_fderiv, mtrace_jacobian]

lemma expansion_zero (hd : Drift X Z) : expansion X Z = 0 := by
  funext t x
  have eq : pullTwo (X t) (Z t ∘ invFun (X t)) = (adj (dx X) ⊡ Z) t := by
    funext y
    rw [pullTwo, comp_apply, h.inv_apply, jacobian_eq_fderiv, ofRealMat_real]; rfl
  have hv := hd.good.comp h.good_inv
  have hg := congrFun (hd.div t) x
  rw [← eq, coordDivergence_pullTwo ((h.good.smooth t).contDiffAt.of_le (by decide))
    (show DifferentiableAt ℝ (Z t ∘ invFun (X t)) _ from hv.diff t _)] at hg
  rw [h.expansion_eq hd.good]
  rw [jacobian_eq_fderiv] at hg
  exact (mul_eq_zero.mp hg).resolve_left (h.det_pos t x).ne'

lemma good_strain (hZ : Good Z) : Good (strain X Z) :=
  hZ.dx.bilin h.good_matrix (ContinuousLinearMap.compL ℝ R3 R3 R3)

lemma good_expansion (hZ : Good Z) : Good (expansion X Z) :=
  (h.good_strain hZ).map (mtraceCLM ℝ)

/-- Right derivative on labels. -/
lemma dt_density (hZ : Good Z) (hd : HasDtR X Z I) (ho : I.OrdConnected) :
    HasDtR (density X) (-(expansion X Z * density X)) I := by
  have hj := HasDtR.dx hd h.good hZ ho
  intro x
  refine ⟨(ContinuousLinearMap.continuous_det.comp_continuousOn (hj x).cont).inv₀
    (fun t _ => (h.det_pos t x).ne'), fun t ht => ?_⟩
  have hv := hasDerivWithinAt_det_mul
    (((hj x).deriv t ht).congr_deriv (h.strain_mul Z t x).symm)
  have hn : (dx X t x).det ≠ 0 := (h.det_pos t x).ne'
  refine (hv.inv hn).congr_deriv ?_
  change _ = -(mtrace (strain X Z t x) * (dx X t x).det⁻¹)
  field_simp

/-- Time derivative of the carried two-form evaluated on a moving label. -/
private lemma along (hZ : Good Z) (hd : HasDtR X Z I) (ho : I.OrdConnected)
    (hb : HasDtR b b' I) {t} (ht : t ∈ I) (x) :
    HasDerivWithinAt (fun s => carry (X s) (b s) (X s x))
      (carry (X t) (b' t) (X t x)
        + strain X Z t x (carry (X t) (b t) (X t x))
        - expansion X Z t x • carry (X t) (b t) (X t x))
      (I ∩ Ici t) t := by
  simp only [h.carry_apply]
  have h₁ := (HasDtR.dx hd h.good hZ ho x).deriv t ht
  have h₂ := (h.dt_density hZ hd ho x).deriv t ht
  refine (h₂.smul (h₁.clm_apply ((hb x).deriv t ht))).congr_deriv ?_
  let ρ := density X t x
  let A := strain X Z t x
  let D := expansion X Z t x
  let G := dx X t x
  change _ = ρ • G (b' t x) + A (ρ • G (b t x)) - D • (ρ • G (b t x))
  rw [map_smul, smul_add, ← mul_smul, ← h.strain_mul]
  rw [sub_eq_add_neg, ← neg_smul, add_comm (ρ • G (b' t x))]
  rfl

/-- Differentiate at fixed spatial location. -/
lemma dt_carry (hZ : Good Z) (hd : HasDtR X Z I) (ho : I.OrdConnected)
    (hb : Good b) (hb' : HasDtR b b' I) :
    HasDtR (fun t => carry (X t) (b t))
      (fun t => carry (X t) (b' t)
        - lieTwo (Z t ∘ invFun (X t)) (carry (X t) (b t))) I := by
  -- First get Cx of the carried field, then use the chain rule in reverse along X.
  have hc := h.cx_carry (h.good.cxOn fun x => (hd x).cont) (hb.cxOn fun x => (hb' x).cont)
  intro y
  refine ⟨hc.continuousOn.comp (f := fun t => (t, y))
    (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, trivial⟩),
    fun t ht => ?_⟩
  obtain ⟨x, rfl⟩ := (h.bijective t).surjective y
  refine ((hc.of_le (by decide)).chain_iff (g := fun s => X s x) ht Filter.univ_mem
    (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_left)
    ((hd x).deriv t ht) _).mp ?_
  refine (h.along hZ hd ho hb' ht x).congr_deriv ?_
  simp only [Pi.sub_apply, lieTwo, lieBracket, advect_eq_fderiv, comp_apply, h.inv_apply,
    h.expansion_eq hZ, h.strain_eq hZ]
  abel

/-- Physical current equation in conserved form. -/
lemma dt_carry_current (hZ : Good Z) (hd : HasDtR X Z I) (ho : I.OrdConnected)
    {j : Wind} (hb : Good b) (hdv : ∀ t, coordDivergence (b t) = 0)
    (hj : Good j) (hb' : HasDtR b (rot j) I) :
    HasDtR (fun t => carry (X t) (b t))
      (fun t => curl (placed (X t) ((drive X Z b + j) t) ∘ invFun (X t))) I := by
  refine (h.dt_carry hZ hd ho hb hb').congr (eqOn_refl ..) ?_
  intro t _
  let P := drive X Z b
  have e : placed (X t) ((P + j) t) ∘ invFun (X t) =
      placed (X t) (P t) ∘ invFun (X t) + placed (X t) (j t) ∘ invFun (X t) := by
    funext; simp [placed]
  beta_reduce
  unfold P at e
  rw [e, h.drive_eq, h.placed_pullOne]
  have hv : ContDiff ℝ ∞ (Z t ∘ invFun (X t)) :=
    (hZ.smooth t).comp (h.good_inv.smooth t)
  have hw := (h.good_carry hb).smooth t
  have hu : ContDiff ℝ ∞ (placed (X t) (j t) ∘ invFun (X t)) :=
    ((h.good_placed hj).smooth t).comp (h.good_inv.smooth t)
  funext y
  simp only [← Function.comp_apply (f := Z t)]
  rw [curl_op.add_pi ((contDiff_cross hv hw).differentiable (by decide) y)
    (hu.differentiable (by decide) y), h.curl_placed t (hj.diff t),
    ← neg_lieTwo_of_coordDivergence_zero (hv.differentiable (by decide) y)
      (hw.differentiable (by decide) y) (congrFun (h.divg_carry hb t (hdv t)) y)]
  rw [Pi.sub_apply, sub_eq_add_neg, add_comm]
  rfl

lemma pullTwo_carry (t) (w) : pullTwo (X t) (carry (X t) w) = w := by
  funext
  rw [carry, ← pullTwo_comp (h.good_inv.diff t _) (h.good.diff t _)]
  rw [show (fun y => invFun (X t) (X t y)) = id from funext (h.inv_apply t), pullTwo_id]

end Moves

/-! ## Carriage estimates -/

/-- Carry a two-form (time-dependent version). -/
def RN.carryTwo (X b : Wind) : Wind := fun t => carry (X t) (b t)

/-- Carry a one-form. -/
def RN.carryOne (X b : Wind) : Wind := fun t => placed (X t) (b t) ∘ invFun (X t)

namespace Moves
variable (h : Moves X)
include h

lemma carryTwo_eq (b : Wind) (t x) :
    carryTwo X b t (X t x) = adjug (dx X t x).inverse (b t x) := by
  rw [carryTwo, carry, pullTwo, jacobian_eq_fderiv, ofRealMat_real, h.fderiv_inv_apply, h.inv_apply]
  rfl

lemma carryOne_eq (b : Wind) (t x) :
    carryOne X b t (X t x) = transp (dx X t x).inverse (b t x) := by
  rw [carryOne, comp_apply, h.inv_apply]
  rfl

variable {S : Set R3} {t A B C : ℝ}

lemma carryTwo_support (hb : support (b t) ⊆ S) : support (carryTwo X b t) ⊆ X t '' S :=
  fun x hx => ⟨invFun (X t) x, hb (fun he => hx (by rw [carryTwo, carry, pullTwo, he, map_zero])),
    h.apply_inv t x⟩

lemma carryOne_support (hb : support (b t) ⊆ S) : support (carryOne X b t) ⊆ X t '' S :=
  fun x hx => ⟨invFun (X t) x, hb (fun he =>
    hx (by rw [carryOne, comp_apply, placed, he, map_zero])), h.apply_inv t x⟩

lemma jet_inv {k : ℕ} (hj : JetBoundOn k 1 1 (X t) S A)
    (hi : ∀ x ∈ S, ‖(dx X t x).inverse‖ ≤ A) (ha : 2 ≤ A)
    (hs : ∀ x ∈ S, ‖x‖ + A ^ (6 * k) ≤ B) :
    JetBoundOn k 1 1 (invFun (X t)) (X t '' S) B := by
  intro y hy
  have hx : invFun (X t) y ∈ S := by obtain ⟨x, hx, rfl⟩ := hy; rwa [h.inv_apply]
  exact ((hj _ hx).rightInverse_unit
    ((h.good_inv.smooth t).of_le (nat_le_infty k)).contDiffAt
    (.of_forall (h.right t)) (h.isInvertible t _).inverse_apply_self (hi _ hx) ha).weaken (hs _ hx)

lemma carry_norm (hb : support (b t) ⊆ S)
    (hi : ∀ x ∈ S, ‖(dx X t x).inverse‖ ≤ C) (hc : 0 ≤ C)
    (ha : ∀ x, ‖b t x‖ ≤ A) (y) :
    ‖carryTwo X b t y‖ ≤ (3 * C ^ 2) * A ∧
    ‖carryOne X b t y‖ ≤ C * A := by
  obtain ⟨x, rfl⟩ := (h.bijective t).2 y
  rw [h.carryTwo_eq, h.carryOne_eq]
  by_cases e : b t x = 0
  · have : 0 ≤ A := (norm_nonneg _).trans (ha x)
    rw [e, map_zero, map_zero, norm_zero]
    constructor <;> positivity
  have hix := hi x (hb e)
  exact ⟨ContinuousLinearMap.le_of_opNorm_le_of_le _
      ((norm_adjug₃_le _).trans (by gcongr)) (ha x),
    ContinuousLinearMap.le_of_opNorm_le_of_le _ ((norm_transp _).le.trans hix) (ha x)⟩

/-- Carry a bounded jet on label space supported in a compact set.
Allow a smaller jet radius on the form than on the motion. -/
lemma carry_jet {k : ℕ} {r : ℝ} (hS : IsCompact S)
    (hi : JetBoundOn k 1 1 (invFun (X t)) (X t '' S) B) (hB : 1 ≤ B)
    (hd : JetBoundOn k 1 1 (fderiv ℝ (invFun (X t))) (X t '' S) C) (hc : 0 ≤ C)
    (hb : support (b t) ⊆ S) (ha : JetBoundOn k 1 r (b t) univ A) (hr : r ∈ Icc 0 1) :
    JetBoundOn k 1 r (carryTwo X b t) univ (3 * C ^ 2 * (B ^ k * A)) ∧
    JetBoundOn k 1 r (carryOne X b t) univ (C * (B ^ k * A)) := by
  have j : JetBoundOn k 1 r (b t ∘ invFun (X t)) (X t '' S) (B ^ k * A) := by
    intro y hy
    refine (ha _ trivial).comp_scale (hi y hy).smooth hB ?_
    simpa [mul_comm r B] using (jetSeminorm_shrink hr.1 hr.2).trans
      (mul_le_mul_of_nonneg_left (hi y hy).hle hr.1)
  have hA := ha.nonneg univ_nonempty
  have w := (hS.image (h.good.smooth t).continuous).isClosed
  refine ⟨JetBoundOn.global ?_ (closure_minimal (h.carryTwo_support hb) w) (by positivity),
    JetBoundOn.global ?_ (closure_minimal (h.carryOne_support hb) w) (by positivity)⟩
  · unfold carryTwo carry pullTwo
    simp_rw [jacobian_eq_fderiv, ofRealMat_real]
    exact (hd.shrink hr.2).adjug3.clm_apply j
  · rw [carryOne, h.placed_comp_inv]
    unfold pullOne
    simp_rw [jacobian_eq_fderiv, ofRealMat_real]
    exact (hd.shrink hr.2).mat_transp.clm_apply j

end Moves

/-! ## Periodic current -/

lemma Good.periodize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Film E} (hu : Good u) {L r : ℝ} (hL : 0 < L) (hr : r < L / 2)
    (hs : ∀ t, support (u t) ⊆ Metric.closedBall 0 r) :
    Good (fun t => periodize L (u t)) := by
  refine .spatial fun x => ?_
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox hL x
  exact ⟨_, hu.comp (Good.id.add (.const (perShift L k))),
    (eventually_periodize_shift hL hr hk).mono fun _ h t => h _ (hs t)⟩

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.HasDtR.periodize_current
    {w J : Wind} {L r : ℝ}
    (hd : HasDtR w (rot J) I)
    (hL : 0 < L) (hr : r < L / 2)
    (hw : ∀ t ∈ I, support (w t) ⊆ Metric.closedBall 0 r)
    (hj : ∀ t ∈ I, support (J t) ⊆ Metric.closedBall 0 r) :
    HasDtR (fun t => periodize L (w t)) (rot (fun t => periodize L (J t))) I := by
  apply (HasDtR.periodize hd hL hr hw ?_).congr (eqOn_refl ..)
  · exact fun t ht => curl_periodize hL hr (hj t ht)
  · exact fun t ht => (subset_tsupport _).trans (curl_op.tsupport_subset.trans
      (closure_minimal (hj t ht) Metric.isClosed_closedBall))

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
