module

public import OAI.Analysis.Calculus.JetBounds.Holder
public import OAI.Analysis.Calculus.JetBounds.Mollify
public import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Set Metric Module
open scoped NormEstimates.FastNormed

namespace JetBounds

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {A C θ ε : ℝ} {f : V → E}

/-- Approximation criterion. -/
lemma HolderJetOn.of_approx (hC : 4 * ((k : ℝ) + 1) ≤ C)
    (hθ : 0 ≤ θ)
    (h : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ g : V → E,
      JetBoundOn (k + 1) 1 1 g univ (A * ε ^ (θ - 1)) ∧
      JetBoundOn k 1 1 (f - g) univ (A * ε ^ θ)) :
    HolderJetOn k θ 1 f univ (C * A) := by
  obtain ⟨g₀, hg₀, he₀⟩ := h 1 ⟨one_pos, le_rfl⟩
  simp only [Real.one_rpow, mul_one] at hg₀ he₀
  have hA := hg₀.nonneg univ_nonempty
  have hk : 1 ≤ (k : ℝ) + 1 := by simp
  have hf : JetBoundOn k 1 1 f univ (A + A) := by
    simpa using he₀.add (hg₀.order (Nat.le_succ k))
  apply local_djet hθ hf (by pay [hk, hC, hA])
  intro x _ y _ hd
  obtain rfl | hxy := eq_or_ne x y
  · rw [djet_self]
    have hC0 : 0 ≤ C := by pay [hk, hC]
    positivity
  have hp := dist_pos.mpr hxy
  obtain ⟨g, hg, he⟩ := h _ ⟨hp, hd.le⟩
  have he' (z) : djet k 1 1 f z g z ≤ A * dist x y ^ θ := by
    rw [djet_eq_sub (hf.smooth trivial) ((hg.order (Nat.le_succ k)).smooth trivial)]
    exact (he z trivial).le
  rw [Real.rpow_sub hp, Real.rpow_one] at hg
  have hm := (hg.subset (subset_univ (segment ℝ y x))).djet_mean one_pos
  apply ((djet_triangle g x).trans (add_le_add (he' x)
    ((djet_triangle g y).trans (add_le_add hm ((djet_comm ..).le.trans (he' y)))))).trans
  simp only [div_one, max_self, Real.rpow_one]
  pay [hp, hk, hC, hA, Real.rpow_nonneg hp.le θ]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma HolderJetOn.approx_err [CompleteSpace E] (hf : HolderJetOn k θ 1 f univ A)
    (hθ : 0 ≤ θ) (he : 0 < ε) :
    JetBoundOn k 1 1 (f - mollify ε f) univ (A * ε ^ θ) := by
  intro x hx
  refine jetAt_sub_mollify he (fun _ _ => hf.smooth trivial) (hf.smooth hx) ?_
  intro z hz
  apply (hf.djet_le one_pos trivial hx).trans
  have hA := hf.nonneg univ_nonempty
  rw [div_one]
  gcongr
  exact hz

private lemma moll_stretch [CompleteSpace E] {x : V}
    (he : 0 < ε) (hf : Continuous f)
    (hh : ∀ y ∈ closedBall x (2 * ε), dist (f y) (f x) ≤ A) :
    ‖fderiv ℝ (mollify ε f) x‖ ≤ 36 * 4 ^ finrank ℝ V * A / (ε / 16384) := by
  have hg := hf.sub (continuous_const (y := f x))
  have hb := jetAt_mollify_bounded (k := 1) he
    (hg.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x _))
    (fun y hy => (dist_eq_norm ..).symm.le.trans (hh y hy))
  rw [mollify_sub_eq he hf.locallyIntegrable continuous_const.locallyIntegrable,
    mollify_const] at hb
  change JetBoundAt _ _ _ (fun z => mollify ε f z - f x) _ _ at hb
  simpa only [fderiv_sub_const] using hb.fderiv_le (by positivity) le_rfl

lemma HolderJetOn.approx_high [CompleteSpace E]
    (hf : HolderJetOn k θ 1 f univ A) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (he : ε ∈ Ioc (0 : ℝ) 1) (hC : 2 ^ 30 * 4 ^ finrank ℝ V ≤ C) :
    JetBoundOn (k + 1) 1 1 (mollify ε f) univ (C * A * ε ^ (θ - 1)) := by
  obtain ⟨ep, e1⟩ := he
  have hs := hf.jetOn.contDiff
  have hA := hf.nonneg univ_nonempty
  let w := jetWeight 1 1 k
  have wp : 0 < w := jetWeight_pos one_pos
  intro x hx
  refine ⟨((contDiff_mollify ep hs.continuous.locallyIntegrable).of_le
    (WithTop.coe_le_coe.mpr le_top)).contDiffAt, ?_⟩
  have hh (y) (hy : y ∈ closedBall x (2 * ε)) :
      dist (iteratedFDeriv ℝ k f y) (iteratedFDeriv ℝ k f x) ≤ A * (2 * ε) ^ θ / w := by
    apply (le_div_iff₀' wp).mpr
    apply ((term_le_djet le_rfl).trans (hf.djet_le one_pos trivial hx)).trans
    rw [div_one]
    gcongr; exact hθ.1; exact hy
  have eq : iteratedFDeriv ℝ k (mollify ε f) = mollify ε (iteratedFDeriv ℝ k f) :=
    funext fun _ => iteratedFDeriv_mollify ep (fun _ _ => hs.contDiffAt)
  rw [jetNorm_succ, iteratedFDeriv_succ_eq_comp_left, eq, Function.comp_apply,
    LinearIsometryEquiv.norm_map]
  have ww : jetWeight 1 1 (k + 1) ≤ w := by
    unfold w jetWeight
    simp only [max_self, max_eq_right zero_le_one, one_pow, Real.rpow_one]
    gcongr
    exact Nat.le_succ _
  apply (add_le_add (hf.jetOn.mollify_univ ep x hx).le (mul_le_mul ww
    (moll_stretch ep (hs.continuous_iteratedFDeriv le_rfl) hh) (norm_nonneg _) wp.le)).trans
  rw [Real.mul_rpow (by norm_num) ep.le, Real.rpow_sub ep, Real.rpow_one]
  pay [wp, hA, hC, ep, Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hθ.2,
    (by positivity : 0 < (2 : ℝ) ^ θ), Real.self_le_rpow_of_le_one ep.le e1 hθ.2,
    one_le_pow₀ (by norm_num) (n := finrank ℝ V) (a := (4 : ℝ))]

variable (V k) in
def holderOperatorCost : ℝ := 2 ^ 30 * 4 ^ finrank ℝ V * ((k : ℝ) + 1)

/-- Interpolate the cost of a linear operator. -/
lemma HolderJetOn.operator [CompleteSpace E] (L : (V → E) → V → E) {D : ℝ}
    (low : ∀ g B, JetBoundOn k 1 1 g univ B → JetBoundOn k 1 1 (L g) univ (D * B))
    (high : ∀ g B, JetBoundOn (k + 1) 1 1 g univ B → JetBoundOn (k + 1) 1 1 (L g) univ (D * B))
    (sub : ∀ g h, Continuous g → Continuous h → L (g - h) = L g - L h)
    (hf : HolderJetOn k θ 1 f univ A) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HolderJetOn k θ 1 (L f) univ
      (holderOperatorCost V k * (D * holderOperatorCost V k * A)) := by
  let C := 2 ^ 30 * 4 ^ finrank ℝ V * ((k : ℝ) + 1)
  change HolderJetOn k θ 1 (L f) univ (C * (D * C * A))
  have hk : 1 ≤ (k : ℝ) + 1 := by simp
  have hd : 1 ≤ (4 : ℝ) ^ finrank ℝ V := one_le_pow₀ (by norm_num)
  apply of_approx (by unfold C; pay [hk, hd]) hθ.1
  intro ε he
  have j := hf.approx_high hθ he (C := C) (by unfold C; pay [hk, hd])
  refine ⟨L (mollify ε f), ?_, ?_⟩
  · simpa only [mul_assoc] using high _ _ j
  rw [← sub _ _ hf.jetOn.contDiff.continuous j.contDiff.continuous, mul_assoc, mul_assoc]
  apply low
  exact (hf.approx_err hθ.1 he.1).weaken (by
    unfold C; pay [hk, hd, hf.nonneg univ_nonempty, Real.rpow_nonneg he.1.le θ])

end JetBounds

end

end OAI.Analysis.Calculus
