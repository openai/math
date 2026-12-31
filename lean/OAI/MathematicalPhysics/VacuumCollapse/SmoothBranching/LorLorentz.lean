module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Unoriented Lorentzian linear algebra

Negative timelike direction, positive spacelike hyperplane. The main inequality
is elementary: canceling the transverse components of two causal vectors
must give something spacelike or zero. This forces the sign of their pairing,
and the collinearity in the limiting case.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter Set Matrix
open scoped Topology

variable {m n : ℕ} {g : Mat n n} {u v w p : V n}

lemma ne_zero_of_bil_ne (h : bil g v v ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (bil_zero_left ..)

lemma ne_zero_of_bil_neg (h : bil g v v < 0) : v ≠ 0 :=
  ne_zero_of_bil_ne h.ne

lemma bil_smul_nonpos (h : bil g v v ≤ 0) (r : ℝ) : bil g (r • v) (r • v) ≤ 0 := by
  rw [bil_smul_smul]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h

lemma bil_smul_neg (h : bil g v v < 0) {r : ℝ} (hr : r ≠ 0) :
    bil g (r • v) (r • v) < 0 := by
  rw [bil_smul_smul]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) h

/-- Orthogonal component of v, perpendicular to u (use for non-null u). -/
def bilOrth (g : Mat n n) (u v : V n) : V n :=
  v - (bil g u v / bil g u u) • u

lemma bil_bilOrth (hu : bil g u u ≠ 0) (v : V n) :
    bil g u (bilOrth g u v) = 0 := by
  rw [bilOrth, bil_sub_right, bil_smul_right, div_mul_cancel₀ _ hu, sub_self]

lemma bilOrth_proj (hu : bil g u u ≠ 0) (v w : V n) :
    bil g (bilOrth g u v) (bilOrth g u w) = bil g v (bilOrth g u w) := by
  conv_lhs => arg 2; rw [bilOrth]
  rw [bil_sub_left, bil_smul_left, bil_bilOrth hu, mul_zero, sub_zero]

lemma bilOrth_self (hg : g.IsSymm) (hu : bil g u u ≠ 0) (v : V n) :
    bil g (bilOrth g u v) (bilOrth g u v) =
      bil g v v - bil g u v ^ 2 / bil g u u := by
  rw [bilOrth_proj hu, bilOrth, bil_sub_right, bil_smul_right, bil_comm hg v u, div_mul_eq_mul_div,
      ← sq]

lemma bilOrth_disc (hg : g.IsSymm) (hu : bil g u u ≠ 0) (v : V n) :
    bil g u v ^ 2 - bil g u u * bil g v v =
      -bil g u u * bil g (bilOrth g u v) (bilOrth g u v) := by
  rw [bilOrth_self hg hu, neg_mul, mul_sub, mul_div_cancel₀ _ hu, neg_sub]

lemma bilOrth_zero_iff (hu : bil g u u ≠ 0) :
    bilOrth g u v = 0 ↔ ∃ r : ℝ, v = r • u := by
  rw [bilOrth, sub_eq_zero]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨r, rfl⟩
    rw [bil_smul_right, mul_div_cancel_right₀ _ hu]

/-- Normalize a timelike vector. -/
def timeUnit (g : Mat n n) (v : V n) : V n :=
  (√(-bil g v v))⁻¹ • v

lemma bil_timeUnit (hv : bil g v v < 0) :
    bil g (timeUnit g v) (timeUnit g v) = -1 := by
  rw [timeUnit, bil_smul_smul, inv_pow, Real.sq_sqrt (neg_nonneg.mpr hv.le), inv_neg, neg_mul,
      inv_mul_cancel₀ hv.ne]

lemma mulVec_timeUnit (g : Mat n n) (A : Mat n m) (v : V m) :
    A *ᵥ timeUnit (pull g A) v = timeUnit g (A *ᵥ v) := by
  rw [timeUnit, timeUnit, mulVec_smul, bil_pull]

/-- The hyperplane annihilated by p is spacelike. -/
def SpacelikeKer (g : Mat n n) (p : V n) : Prop :=
  ∀ ⦃v⦄, p ⬝ᵥ v = 0 → v ≠ 0 → 0 < bil g v v

namespace SpacelikeKer

variable (h : SpacelikeKer g p)
include h

lemma dot_ne (hv : bil g v v ≤ 0) (hv0 : v ≠ 0) : p ⬝ᵥ v ≠ 0 :=
  fun e => (h e hv0).not_ge hv

/-- Cancel transverse components along v; if the resulting self-pairing
is nonpositive, the combination vanishes. -/
private lemma cancel (hg : g.IsSymm) (hv : bil g v v ≤ 0) (hv0 : v ≠ 0)
    (hw : bil g w w ≤ 0)
    (hn : 0 ≤ ((p ⬝ᵥ w) / (p ⬝ᵥ v)) * bil g v w) :
    w = ((p ⬝ᵥ w) / (p ⬝ᵥ v)) • v := by
  refine sub_eq_zero.mp (by_contra fun he => ?_)
  apply (h ?_ he).not_ge
  · rw [bil_sub_self hg, bil_smul_right, bil_comm hg w v]
    exact add_nonpos (sub_nonpos.mpr (hw.trans (mul_nonneg zero_le_two hn)))
      (bil_smul_nonpos hv _)
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (h.dot_ne hv hv0), sub_self]

lemma bil_nonpos (hg : g.IsSymm) (hv : bil g v v ≤ 0) (hw : bil g w w ≤ 0)
    (hv' : p ⬝ᵥ v ≤ 0) (hw' : p ⬝ᵥ w ≤ 0) : bil g v w ≤ 0 := by
  obtain rfl | hv0 := eq_or_ne v 0
  · exact (bil_zero_left ..).le
  have hr := div_nonneg_of_nonpos hw' hv'
  refine le_of_not_gt fun hpos => ?_
  rw [h.cancel hg hv hv0 hw (mul_nonneg hr hpos.le), bil_smul_right] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hr hv)

lemma collinear (hg : g.IsSymm) (hv : bil g v v ≤ 0) (hv0 : v ≠ 0)
    (hw : bil g w w ≤ 0) (he : bil g v w = 0) :
    ∃ r : ℝ, w = r • v :=
  ⟨_, h.cancel hg hv hv0 hw (by rw [he, mul_zero])⟩

lemma lorentz (hg : g.IsSymm) (hneg : ∃ v, bil g v v < 0) : Lorentz g := by
  refine ⟨hg, hneg, fun {v w} hv he hw0 => lt_of_not_ge fun hw => ?_⟩
  obtain ⟨r, rfl⟩ := h.collinear hg hv.le (ne_zero_of_bil_neg hv) hw he
  rw [bil_smul_right] at he
  exact hw0 (by rw [(mul_eq_zero.mp he).resolve_right hv.ne, zero_smul])

end SpacelikeKer

namespace Lorentz
open Extensions

variable (h : Lorentz g)
include h

protected lemma bil_comm (v w : V n) : bil g v w = bil g w v :=
  h.isSymm.bil_comm v w

lemma perp_nonneg (hv : bil g v v < 0) (he : bil g v w = 0) : 0 ≤ bil g w w := by
  obtain rfl | hw := eq_or_ne w 0
  · exact (bil_zero_left ..).ge
  exact (h.perp_pos hv he hw).le

lemma bil_ne (hv : bil g v v < 0) (hw : bil g w w ≤ 0) (hw0 : w ≠ 0) :
    bil g v w ≠ 0 :=
  fun e => (h.perp_pos hv e hw0).not_ge hw

lemma spacelikeKer (hv : bil g v v < 0) : SpacelikeKer g (g *ᵥ v) := by
  intro w he
  rw [← bil_eq_dot h.isSymm] at he
  exact h.perp_pos hv he

omit h in
lemma of_perp_pos (hg : g.IsSymm) (hv : bil g v v < 0)
    (hw : ∀ w, bil g v w = 0 → w ≠ 0 → 0 < bil g w w) : Lorentz g := by
  refine SpacelikeKer.lorentz (p := g *ᵥ v) ?_ hg ⟨v, hv⟩
  intro w he
  rw [← bil_eq_dot hg] at he
  exact hw w he

lemma aligned (hu : bil g u u < 0) (hv : bil g v v ≤ 0) (hw : bil g w w ≤ 0)
    (huv : bil g u v ≤ 0) (huw : bil g u w ≤ 0) : bil g v w ≤ 0 := by
  rw [bil_eq_dot h.isSymm] at huv huw
  exact (h.spacelikeKer hu).bil_nonpos h.isSymm hv hw huv huw

lemma collinear (hv : bil g v v ≤ 0) (hv0 : v ≠ 0) (hw : bil g w w ≤ 0)
    (he : bil g v w = 0) : ∃ r : ℝ, w = r • v := by
  obtain ⟨u, hu⟩ := h.exists_neg
  exact (h.spacelikeKer hu).collinear h.isSymm hv hv0 hw he

lemma perp_nonneg' (hv : bil g v v ≤ 0) (hv0 : v ≠ 0)
    (he : bil g v w = 0) : 0 ≤ bil g w w := by
  rw [h.bil_comm] at he
  exact le_of_not_gt fun hw => h.bil_ne hw hv hv0 he

/-- Reverse Cauchy-Schwarz. -/
lemma cauchy (hv : bil g v v ≤ 0) (w : V n) :
    bil g v v * bil g w w ≤ bil g v w ^ 2 := by
  obtain hv' | hv' := hv.lt_or_eq
  · rw [← sub_nonneg, bilOrth_disc h.isSymm hv'.ne]
    exact mul_nonneg (neg_nonneg.mpr hv) (h.perp_nonneg hv' (bil_bilOrth hv'.ne _))
  · rw [hv', zero_mul]
    exact sq_nonneg _

lemma cauchy_lt (hv : bil g v v < 0) (hw : ¬ ∃ r : ℝ, w = r • v) :
    bil g v v * bil g w w < bil g v w ^ 2 := by
  rw [← sub_pos, bilOrth_disc h.isSymm hv.ne]
  refine mul_pos (neg_pos.mpr hv) (h.perp_pos hv (bil_bilOrth hv.ne _) ?_)
  exact mt (bilOrth_zero_iff hv.ne).mp hw

lemma det_ne : g.det ≠ 0 := by
  obtain ⟨u, hu⟩ := h.exists_neg
  rw [← mulVec_injective_iff_det_ne, mulVec_injective_iff]
  intro v hv
  have hv' (w : V n) : bil g w v = 0 := by rw [bil, hv, dotProduct_zero]
  exact by_contra fun ne => h.bil_ne hu (hv' v).le ne (hv' u)

lemma inv_inv : g⁻¹⁻¹ = g := mat_inv_inv h.det_ne

protected lemma bil_raise_left (p w : V n) : bil g (g⁻¹ *ᵥ p) w = p ⬝ᵥ w :=
  SmoothBranching.bil_raise_left h.isSymm h.det_ne p w

protected lemma bil_raise_right (v q : V n) : bil g v (g⁻¹ *ᵥ q) = q ⬝ᵥ v :=
  SmoothBranching.bil_raise_right h.det_ne v q

protected lemma bil_raise (p q : V n) :
    bil g (g⁻¹ *ᵥ p) (g⁻¹ *ᵥ q) = bil g⁻¹ p q :=
  SmoothBranching.bil_raise h.isSymm h.det_ne p q

protected lemma bil_lower (v w : V n) :
    bil g⁻¹ (g *ᵥ v) (g *ᵥ w) = bil g v w :=
  SmoothBranching.bil_lower h.isSymm h.det_ne v w

lemma neZero : NeZero n := by
  obtain ⟨v, hv⟩ := h.exists_neg
  constructor
  rintro rfl
  exact ne_zero_of_bil_neg hv (funext fun i => i.elim0)

protected lemma smul {r : ℝ} (hr : 0 < r) : Lorentz (r • g) := by
  obtain ⟨v, hv⟩ := h.exists_neg
  refine of_perp_pos (v := v) (h.isSymm.smul _) ?_ ?_
  · rw [smul_bil]
    exact mul_neg_of_pos_of_neg hr hv
  · intro w
    rw [smul_bil, mul_eq_zero_iff_left hr.ne', smul_bil]
    exact fun he hw => mul_pos hr (h.perp_pos hv he hw)

lemma pull_of_injective {A : Mat n m} (hA : Function.Injective A.mulVec)
    (hneg : ∃ v, bil (pull g A) v v < 0) : Lorentz (pull g A) := by
  refine ⟨h.isSymm.pull _, hneg, fun {v w} => ?_⟩
  rw [bil_pull, bil_pull, bil_pull]
  exact fun hv he hw => h.perp_pos hv he (mulVec_ne_zero hA hw)

protected lemma pull {A : Mat n n} (hA : A.det ≠ 0) : Lorentz (pull g A) := by
  obtain ⟨v, hv⟩ := h.exists_neg
  refine h.pull_of_injective (mulVec_injective_iff_det_ne.mpr hA) ⟨A⁻¹ *ᵥ v, ?_⟩
  rwa [bil_pull, mulVec_inv_mulVec₀ hA]

protected lemma inv : Lorentz g⁻¹ := by
  have hp := h.pull (mat_inv_det_ne h.det_ne)
  rwa [SmoothBranching.pull, h.isSymm.inv.eq, mat_inv_mul h.det_ne, Matrix.one_mul] at hp

lemma exists_unit : ∃ v, bil g v v = -1 := by
  obtain ⟨u, hu⟩ := h.exists_neg
  exact ⟨timeUnit g u, bil_timeUnit hu⟩

lemma posDef_pull {A : Mat n m} (hA : Function.Injective A.mulVec)
    (hu : bil g u u < 0) (he : ∀ v, bil g u (A *ᵥ v) = 0) : (SmoothBranching.pull g A).PosDef := by
  refine posDef_iff_bil.mpr ⟨h.isSymm.pull _, fun v hv => ?_⟩
  rw [bil_pull]
  exact h.perp_pos hu (he v) (mulVec_ne_zero hA hv)

lemma exists_perp_neg (hv : 0 < bil g v v) : ∃ w, bil g w w < 0 ∧ bil g v w = 0 := by
  obtain ⟨u, hu⟩ := h.exists_neg
  refine ⟨bilOrth g v u, ?_, bil_bilOrth hv.ne' _⟩
  rw [bilOrth_self h.isSymm hv.ne']
  exact sub_neg.mpr (hu.trans_le (div_nonneg (sq_nonneg _) hv.le))

lemma neg_iff_perp_pos :
    bil g v v < 0 ↔ ∀ w, bil g v w = 0 → w ≠ 0 → 0 < bil g w w := by
  refine ⟨fun hv _ => h.perp_pos hv, fun hp => lt_of_not_ge fun hv => ?_⟩
  obtain hv' | hv' := hv.eq_or_lt
  · obtain rfl | hv0 := eq_or_ne v 0
    · obtain ⟨u, hu⟩ := h.exists_neg
      exact (hp u (bil_zero_left ..) (ne_zero_of_bil_neg hu)).not_ge hu.le
    exact (hp v hv'.symm hv0).ne hv'
  · obtain ⟨w, hw, he⟩ := h.exists_perp_neg hv'
    exact (hp w he (ne_zero_of_bil_neg hw)).not_ge hw.le

lemma spacelikeKer_iff : SpacelikeKer g p ↔ bil g⁻¹ p p < 0 := by
  rw [← h.bil_raise, h.neg_iff_perp_pos]
  simp only [SpacelikeKer, h.bil_raise_left]

end Lorentz

lemma lorentz_pull_iff {A : Mat n n} : Lorentz (pull g A) ↔ Lorentz g ∧ A.det ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨hg, hA⟩ => hg.pull hA⟩
  have hA := (pull_det_ne_iff.mp h.det_ne).2
  exact ⟨pull_pull_inv g hA ▸ h.pull (mat_inv_det_ne hA), hA⟩

lemma det_inv_ne_iff : g⁻¹.det ≠ 0 ↔ g.det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv, ne_eq, inv_eq_zero]

lemma lorentz_inv_iff : Lorentz g⁻¹ ↔ Lorentz g :=
  ⟨fun h => mat_inv_inv (det_inv_ne_iff.mp h.det_ne) ▸ h.inv, Lorentz.inv⟩

lemma lorentz_smul_iff {r : ℝ} (hr : 0 < r) : Lorentz (r • g) ↔ Lorentz g :=
  ⟨fun h => (inv_smul_smul₀ hr.ne' g) ▸ h.smul (inv_pos.mpr hr), fun h => h.smul hr⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
