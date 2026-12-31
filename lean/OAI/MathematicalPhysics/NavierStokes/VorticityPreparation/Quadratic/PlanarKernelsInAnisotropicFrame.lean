module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlanarDipole
public import OAI.Analysis.Calculus.JetBounds.VectorCalculus
public import OAI.Analysis.Calculus.JetBounds.Special

/-! # Planar kernels in an anisotropic frame

For horizontal slice interactions we use a metric built from
two rows of a frame. We record identities and quantitative
estimates, including estimates in jets of smooth parameters.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace VorticityPreparation.Quadratic
open scoped FastVector

def rows : Mat 3 3 →L[ℝ] Pair :=
  (((ContinuousLinearMap.apply ℝ R3) (unitVec 0)).prod
    ((ContinuousLinearMap.apply ℝ R3) (unitVec 1))).comp (transpCLM ℝ)

lemma rows_eq (M) : rows M = (transp M (unitVec 0), transp M (unitVec 1)) := rfl

lemma norm_rows : ‖rows‖ ≤ 1 :=
  rows.opNorm_le_bound zero_le_one fun M => by
    rw [rows_eq, one_mul]
    have h (i) : ‖transp M (unitVec i)‖ ≤ ‖M‖ := by
      simpa using (transp M).le_opNorm (unitVec i)
    exact max_le (h _) (h _)

namespace Pair

section Polynomial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {σ r L M : ℝ} {P : E → Pair} {w : E → R2} {x : E}

lemma jet_D (hp : JetBoundAt k σ r P x L) :
    JetBoundAt k σ r (fun y => (P y).D) x (L ^ 4) := by
  simp_rw [D_eq, ← dot_self]
  have hc := hp.fst.cross hp.snd
  exact (hc.dot hc).weaken (by apply le_of_eq; ring)

lemma jet_C (hp : JetBoundAt k σ r P x L) (hw : JetBoundAt k σ r w x M) :
    JetBoundAt k σ r (fun y => (P y).C (w y)) x (4 * L ^ 2 * M) := by
  have hu (i : Fin 2) : JetBoundAt k σ r (fun y => (P y).C (w y) i) x
      (L * L * M + L * L * M) := by
    have b := hp.fst.dot hp.snd
    fin_cases i
    · exact ((hp.snd.dot hp.snd).mul (hw.coord 0)).sub (b.mul (hw.coord 1))
    · exact ((hp.fst.dot hp.fst).mul (hw.coord 1)).sub (b.mul (hw.coord 0))
  exact (JetBoundAt.of_coord hu).weaken (by apply le_of_eq; push_cast; ring)

lemma jet_S (hp : JetBoundAt k σ r P x L) (hw : JetBoundAt k σ r w x M) :
    JetBoundAt k σ r (fun y => (P y).S (w y)) x (4 * L ^ 2 * M ^ 2) :=
  (hw.dot (jet_C hp hw)).weaken (by apply le_of_eq; ring)

end Polynomial

lemma D_bound (p : Pair) : p.D ≤ ‖p‖ ^ 4 :=
  (Real.le_norm_self _).trans <| (jet_D
    (JetBoundAt.const (x := (0 : ℝ)) (k := 0) (σ := 1) (r := 1) p)).norm_le

lemma S_nonneg {p : Pair} (h : 0 < p.D) (w) : 0 ≤ p.S w := by
  rw [← root_norm _ h]
  positivity

/-- Regularity bounds implied by frame and inverse estimates. -/
structure Fit (p : Pair) (L : ℝ) : Prop where
  pos : 0 < L
  size : ‖p‖ ≤ L
  det : (L ^ 4)⁻¹ ≤ p.D

lemma fit_rows {M J : Mat 3 3} (h : M * J = 1) {L : ℝ} (hL : 0 < L)
    (hm : ‖M‖ ≤ L) (hj : ‖J‖ ≤ L) :
    (rows M).Fit L := by
  refine ⟨hL, (rows.le_of_opNorm_le norm_rows M).trans (by simpa), ?_⟩
  let v (i) := J (unitVec i)
  let c := cross (rows M).1 (rows M).2
  have he : dot c (cross (v 0) (v 1)) = 1 := by
    simp [v, c, rows_eq, dot_cross_cross, dot_transp, ← mul_apply_eq_comp, h]
  rw [D_eq]
  change _ ≤ ‖c‖ ^ 2
  have h1 : 1 ≤ ‖c‖ * ‖cross (v 0) (v 1)‖ := by
    simpa only [he, norm_one] using norm_dot_le c (cross (v 0) (v 1))
  have hv (i) : ‖v i‖ ≤ L := (norm_column_le ..).trans hj
  pay [h1, hv 0, hv 1, hL, norm_cross_le (v 0) (v 1)]

namespace Fit
variable {p : Pair} {L : ℝ} (h : p.Fit L)
include h

lemma D_pos : 0 < p.D := (by pay [h.pos] : 0 < (L ^ 4)⁻¹).trans_le h.det

lemma D_both : (L ^ 4)⁻¹ ≤ p.D ∧ p.D ≤ L ^ 4 :=
  ⟨h.det, by pay [p.D_bound, h.size]⟩

lemma S_both (w) : ‖w‖ ^ 2 / (2 * L ^ 6) ≤ p.S w ∧ p.S w ≤ 4 * L ^ 2 * ‖w‖ ^ 2 := by
  constructor
  · have ht : p.a + p.c ≤ 2 * L ^ 2 := by
      rw [a, c, dot_self, dot_self]
      pay [h.size, norm_fst_le p, norm_snd_le p]
    pay [h.pos, h.det, p.tr_pos h.D_pos, ht, S_nonneg h.D_pos w, p.D_mem w]
  · exact (Real.le_norm_self _).trans <| (jet_S
      ((JetBoundAt.const (x := (0 : ℝ)) (k := 0) (σ := 1) (r := 1) p).weaken h.size)
      (.const w)).norm_le

lemma mono {M} (hl : L ≤ M) : p.Fit M :=
  ⟨h.pos.trans_le hl, h.size.trans hl, by pay [h.pos, h.det, hl]⟩

end Fit

lemma rows_pos {M J : Mat 3 3} (h : M * J = 1) : 0 < (rows M).D :=
  (fit_rows h (show 0 < max 1 (max ‖M‖ ‖J‖) by positivity)
    (le_max_of_le_right (le_max_left ..))
    (le_max_of_le_right (le_max_right ..))).D_pos

/-! ## Anisotropic kernel and normalization -/
open LogProfile

/-- Interaction strength. -/
def strength (p : Pair) := mass⁻¹ * Real.sqrt p.D

/-- Kernel without the strength factor. The cutoff term
allows it to be evaluated smoothly at zero, though we only need
estimates away from zero. -/
def kernel (p : Pair) (w : R2) : R3 :=
  (p.S w + p.c * collar w)⁻¹ • up (perp (p.C w))

lemma strength_eq (p) : p.D * p.coeff = strength p := by
  unfold coeff strength
  rw [mul_inv, mul_left_comm]
  congr 1
  have hn : 0 ≤ p.D := by rw [D_eq]; positivity
  by_cases h : p.D = 0
  · simp [h]
  have : 0 < p.D := hn.lt_of_ne (Ne.symm h)
  field_simp
  exact (Real.sq_sqrt hn).symm

lemma kernel_eq (p : Pair) {w} (hw : 1 / 2 ≤ ‖w‖) :
    p.kernel w = (p.S w)⁻¹ • up (perp (p.C w)) := by
  rw [kernel, collar_eq hw, mul_zero, add_zero]

lemma smooth_strength {p : Pair} (hp : 0 < p.D) :
    ContDiffAt ℝ ∞ strength p :=
  contDiffAt_const.mul (smooth_D.contDiffAt.sqrt hp.ne')

lemma smooth_kernel {p : Pair} (hp : 0 < p.D) (w) :
    ContDiffAt ℝ ∞ (Function.uncurry kernel) (p, w) := by
  have hc := p.c_pos hp
  have hd : 0 < p.S w + p.c * collar w := by
    by_cases hw : w = 0
    · subst w
      exact add_pos_of_nonneg_of_pos (S_nonneg hp 0) (mul_pos hc collar_pos)
    exact add_pos_of_pos_of_nonneg (p.S_pos hp hw) (mul_nonneg hc.le (collar_nonneg w))
  exact ((smooth_S.add ((smooth_c.comp contDiff_fst).mul
    (smooth_collar.comp contDiff_snd))).contDiffAt.inv hd.ne').smul
      (up.contDiff.comp (perp.contDiff.comp smooth_C)).contDiffAt

attribute [local simp] dot_smul_left dot_smul_right

lemma D_smul (p : Pair) (r : ℝ) : (r • p).D = (r ^ 2) ^ 2 * p.D := by
  simp [D, a, b, c]
  ring

lemma strength_smul (p : Pair) (r : ℝ) : (r • p).strength = r ^ 2 * p.strength := by
  rw [strength, D_smul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    mul_left_comm, strength]

lemma kernel_smul (p : Pair) {r : ℝ} (hr : r ≠ 0) (w) :
    (r • p).kernel w = p.kernel w := by
  have hC : (r • p).C w = r ^ 2 • p.C w := by
    ext i
    fin_cases i <;> simp [C, a, b, c] <;> ring
  have hc : (r • p).c = r ^ 2 * p.c := by simp [c]; ring
  rw [kernel, kernel, S, S, hC, hc, dot_smul_right, mul_assoc, ← mul_add, map_smul,
    map_smul, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (pow_ne_zero _ hr)]

/-- Enough budget to absorb the fixed mass. -/
abbrev paid (L : ℝ) := 100 ≤ L ∧ L⁻¹ ≤ mass ∧ mass ≤ L

lemma paid_large : ∀ᶠ L in atTop, paid L := by
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop mass⁻¹,
    eventually_ge_atTop mass] with L h1 h2 h3
  exact ⟨h1, by pay [mass_pos, h1, h2], h3⟩

lemma Fit.strength_bounds {p : Pair} {L} (h : p.Fit L) (hm : paid L) :
    (L ^ 3)⁻¹ ≤ p.strength ∧ p.strength ≤ L ^ 3 := by
  unfold strength
  constructor <;> pay [hm, h.D_both]

section Params
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {σ r s L : ℝ} {P : E → Pair} {w : E → R2} {x : E}
  (hf : (P x).Fit L)
  (hp : JetBoundAt k σ r P x L)
  (hs : 0 < s ∧ s ≤ r / L ^ 12)

include hf hp hs

private lemma high_D (hb : 100 ≤ L) :
    jetSeminorm k σ s (fun y => (P y).D) x ≤ (P x).D / 2 :=
  ((jet_D hp).taper hs.1 (by pay [hb, hs])).trans (by pay [hb, hs, hf.det])

lemma jet_strength (hm : paid L) :
    JetBoundAt k σ s (fun y => (P y).strength) x (L ^ 4) :=
  ((JetBoundAt.const mass⁻¹).mul ((jetAt_sqrt_half hf.D_pos).comp'
    (f := fun y => (P y).D)
    (jet_D hp).smooth (high_D (P := P) hf hp hs hm.1))).weaken (by pay [hm, hf.D_both])

lemma jet_coeff (hm : paid L) :
    JetBoundAt k σ s (fun y => (P y).coeff) x (L ^ 4) := by
  simp_rw [coeff, mul_inv]
  exact ((JetBoundAt.const mass⁻¹).mul ((jetAt_invsqrt_half hf.D_pos).comp'
    (f := fun y => (P y).D)
    (jet_D hp).smooth (high_D (P := P) hf hp hs hm.1))).weaken (by pay [hm, hf.D_both])

lemma jet_kernel (hb : 100 ≤ L)
    (hw : JetBoundAt k σ r w x 2) (hx : 3 / 4 ≤ ‖w x‖) :
    JetBoundAt k σ s (fun y => (P y).kernel (w y)) x (L ^ 10) := by
  have hsr : s ≤ r := by pay [hs, hb]
  have low := (hf.S_both (w x)).1
  have hi := jetAt_inv_half (σ := σ) (r := s) (jet_S hp hw).smooth
    (by pay [hb, low, hx]) (Real.le_norm_self _)
    (((jet_S hp hw).taper hs.1 hsr).trans (by pay [hb, hs, low, hx]))
  have hj := hi.smul ((((jet_C hp hw).shrink hsr).map perp).map up)
  refine ((hj.weaken (by pay [hb, low, hx, up_bound, perp_bound])).congr ?_)
  filter_upwards [hw.smooth.continuousAt.norm.eventually (lt_mem_nhds
    (show 1 / 2 < ‖w x‖ by pay [hx]))] with y hy
  exact kernel_eq _ hy.le

end Params
end Pair

end VorticityPreparation.Quadratic

end

end OAI.MathematicalPhysics.NavierStokes
