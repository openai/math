module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCyc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Mean, oscillation and phase primitive

We keep mean identities also in the totalized sense (zero if non-integrable)
where needed, to obtain global normalizations as well as local estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc

set_option autoImplicit false

public noncomputable section

open Real MeasureTheory

variable {E F G : Type}

/-- Periodicity on a vertical line. -/
theorem Per.at_x {f : E × ℝ → F} (hf : Per f) (x : E) :
    Function.Periodic (fun t => f (x, t)) (2 * π) :=
  hf x

variable [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : E × ℝ → F} {x : E}

theorem Per.osc (hf : Per f) : Per (osc f) :=
  fun y ψ => congrArg (· - mean f y) (hf y ψ)

theorem Per.prim (hf : Per f) : Per (prim f) := by
  intro y ψ
  unfold Cyc.prim
  exact intervalIntegral.integral_congr fun t _ => by dsimp; rw [add_right_comm, hf]

theorem mean_congr (h : ∀ t, f (x, t) = g (x, t)) : mean f x = mean g x := by
  unfold mean
  simp only [h]

theorem mean_shift (hf : Function.Periodic (fun t => f (x, t)) (2 * π)) (s : ℝ) :
    mean (fun z => f (z.1, s + z.2)) x = mean f x := by
  unfold mean
  rw [intervalIntegral.integral_comp_add_left (fun t => f (x, t)), add_zero,
    hf.intervalIntegral_add_eq _ 0, zero_add]

theorem mean_smul (c : ℝ) (f : E × ℝ → F) (x : E) :
    mean (fun z => c • f z) x = c • mean f x := by
  unfold mean
  rw [intervalIntegral.integral_smul, smul_comm]

/-- Angular integrability at a single base point. -/
abbrev IntAt (f : E × ℝ → F) (x : E) :=
  IntervalIntegrable (fun t => f (x, t)) volume 0 (2 * π)

theorem intAt_of_ne (h : mean f x ≠ 0) : IntAt f x := by
  by_contra hi
  exact h (by rw [mean, intervalIntegral.integral_undef hi, smul_zero])

theorem mean_add_int (hf : IntAt f x) (hg : IntAt g x) :
    mean (fun z => f z + g z) x = mean f x + mean g x := by
  unfold mean
  rw [intervalIntegral.integral_add hf hg, smul_add]

theorem mean_sub_int (hf : IntAt f x) (hg : IntAt g x) :
    mean (fun z => f z - g z) x = mean f x - mean g x := by
  unfold mean
  rw [intervalIntegral.integral_sub hf hg, smul_sub]

theorem mean_add (hf : Continuous (fun t => f (x, t)))
    (hg : Continuous (fun t => g (x, t))) :
    mean (fun z => f z + g z) x = mean f x + mean g x :=
  mean_add_int (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

theorem mean_sub (hf : Continuous (fun t => f (x, t)))
    (hg : Continuous (fun t => g (x, t))) :
    mean (fun z => f z - g z) x = mean f x - mean g x :=
  mean_sub_int (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

/-- Even globally with just totalized zero mean on the right summand. -/
theorem mean_add_eq_zero (hf : Continuous (fun t => f (x, t)))
    (hm : mean f x = 0) (hn : mean g x = 0) :
    mean (fun z => f z + g z) x = 0 := by
  by_contra h
  have e := mean_sub_int (g := f) (intAt_of_ne h) (hf.intervalIntegrable ..)
  simp only [add_sub_cancel_left, hm, hn, sub_zero] at e
  exact h e.symm

theorem osc_eq_self (h : mean f = 0) : osc f = f := by
  ext
  simp only [osc, h, Pi.zero_apply, sub_zero]

section
variable [CompleteSpace F]

theorem mean_clm_int [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hf : IntAt f x) (L : F →L[ℝ] G) :
    mean (fun z => L (f z)) x = L (mean f x) := by
  unfold mean
  rw [L.intervalIntegral_comp_comm hf, map_smul]

theorem mean_clm [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hf : Continuous (fun t => f (x, t))) (L : F →L[ℝ] G) :
    mean (fun z => L (f z)) x = L (mean f x) :=
  mean_clm_int (hf.intervalIntegrable ..) L

theorem mean_base (g : E → F) (x : E) :
    mean (fun z => g z.1) x = g x := by
  dsimp only [mean]
  rw [intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ (by positivity)]

theorem mean_osc (f : E × ℝ → F) : mean (osc f) = 0 := by
  funext y
  change _ = 0
  by_contra h
  have e := mean_add_int (g := fun z => mean f z.1) (intAt_of_ne h) (by
    dsimp only [IntAt]
    exact intervalIntegrable_const)
  rw [mean_base, ← sub_eq_iff_eq_add] at e
  simp only [osc, sub_add_cancel, sub_self] at e
  exact h e.symm

theorem osc_osc (f : E × ℝ → F) : osc (osc f) = osc f := osc_eq_self (mean_osc f)

/-! ## Differentiation and its inverse -/

theorem mean_of_deriv (hd : ∀ t, HasDerivAt (fun u => f (x, u)) (g (x, t)) t)
    (hp : Function.Periodic (fun t => f (x, t)) (2 * π))
    (hg : Continuous (fun t => g (x, t))) :
    mean g x = 0 := by
  rw [mean, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hg.intervalIntegrable _ _)]
  have h0 := hp 0
  dsimp only at h0 ⊢
  rw [zero_add] at h0
  rw [h0, sub_self, smul_zero]

theorem prim_of_deriv (hd : ∀ t, HasDerivAt (fun u => f (x, u)) (g (x, t)) t)
    (hp : Function.Periodic (fun t => f (x, t)) (2 * π))
    (hg : Continuous (fun t => g (x, t))) (s : ℝ) :
    prim g (x, s) = osc f (x, s) := by
  have ds (t) : HasDerivAt (fun u => f (x, s + u)) (g (x, s + t)) t := by
    simpa only [one_smul] using! (hd _).scomp t ((hasDerivAt_id' t).const_add s)
  have du (t) : HasDerivAt (fun u => u / (2 * π) - 1 / 2) (2 * π)⁻¹ t := by
    rw [← one_div]
    exact ((hasDerivAt_id' t).div_const _).sub_const _
  have hs : Continuous (fun t => g (x, s + t)) :=
    hg.comp (continuous_const.add continuous_id)
  rw [osc, ← mean_shift hp s]
  dsimp only [prim, mean]
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun t _ => du t)
      (fun t _ => ds t) intervalIntegrable_const (hs.intervalIntegrable ..),
    intervalIntegral.integral_smul]
  rw [show f (x, s + 2 * π) = f (x, s) from hp s, add_zero, ← sub_smul, zero_div,
    div_self (by positivity), show (1 : ℝ) - 1 / 2 - (0 - 1 / 2) = 1 by ring, one_smul]

omit [CompleteSpace F] in
private theorem weighted (hf : Continuous (fun t => f (x, t))) (s : ℝ) :
    Continuous (fun t => (t / (2 * π) - 1 / 2) • f (x, s + t)) :=
  (show Continuous (fun t => t / (2 * π) - 1 / 2) by fun_prop).smul
    (hf.comp (continuous_const.add continuous_id))

theorem prim_deriv (hf : Continuous (fun t => f (x, t)))
    (hp : Function.Periodic (fun t => f (x, t)) (2 * π)) (t : ℝ) :
    HasDerivAt (fun s => prim f (x, s)) (osc f (x, t)) t := by
  -- Apply `prim_of_deriv` to a periodic antiderivative of osc f.
  let h : E × ℝ → F := fun z => ∫ t in (0 : ℝ)..z.2, osc f (z.1, t)
  have hc : Continuous (fun t => osc f (x, t)) := hf.sub (continuous_const (y := mean f x))
  have hd s : HasDerivAt (fun t => h (x, t)) (osc f (x, s)) s :=
    (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have per : Function.Periodic (fun t => h (x, t)) (2 * π) := by
    have h0 := congrFun (mean_osc f) x
    rw [mean, Pi.zero_apply, smul_eq_zero_iff_right (by positivity)] at h0
    intro t
    dsimp only [h]
    have pp : Function.Periodic (fun t => osc f (x, t)) (2 * π) :=
      fun t => congrArg (· - mean f x) (hp t)
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 t) (hc.intervalIntegrable ..),
      pp.intervalIntegral_add_eq _ 0, zero_add, h0, add_zero]
  -- The angular primitives of f and osc f differ by at most a constant.
  let c : E × ℝ → F := fun z => mean f z.1
  have e (s : ℝ) : prim f (x, s) = osc h (x, s) + prim c (x, 0) := by
    rw [← prim_of_deriv hd per hc]
    change _ = prim (osc f) (x, s) + prim c (x, s)
    simp only [prim]
    rw [← intervalIntegral.integral_add
      ((weighted hc s).intervalIntegrable ..)
      ((weighted (x := x) (f := c) (continuous_const (y := mean f x)) s).intervalIntegrable ..)]
    simp only [← smul_add, osc, c, sub_add_cancel]
  simp only [e]
  exact ((hd t).sub_const (mean h x)).add_const _

theorem prim_clm [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hf : Continuous (fun t => f (x, t))) (L : F →L[ℝ] G) (s : ℝ) :
    prim (fun z => L (f z)) (x, s) = L (prim f (x, s)) := by
  unfold prim
  simp only [← map_smul]
  exact L.intervalIntegral_comp_comm ((weighted hf s).intervalIntegrable ..)

end

/-! ## Integrable and mean-free -/

/-- The angle slice integrates with mean zero (contrast bare `mean f x = 0`,
also true in the nonintegrable case). Stable under linear combinations.
Doesn't include periodicity. -/
structure Tone (f : E × ℝ → F) (x : E) : Prop where
  int : IntAt f x
  van : mean f x = 0

lemma Tone.congr (hf : Tone f x) (he : ∀ t, g (x, t) = f (x, t)) : Tone g x :=
  ⟨hf.int.congr (fun t _ => (he t).symm), (mean_congr he).trans hf.van⟩

lemma Tone.osc_eq (hf : Tone f x) (t : ℝ) : osc f (x, t) = f (x, t) :=
  sub_eq_self.mpr hf.van

lemma Tone.add (hf : Tone f x) (hg : Tone g x) : Tone (f + g) x :=
  ⟨hf.int.add hg.int, (mean_add_int hf.int hg.int).trans (by rw [hf.van, hg.van, add_zero])⟩

lemma Tone.sub (hf : Tone f x) (hg : Tone g x) : Tone (f - g) x :=
  ⟨hf.int.sub hg.int, (mean_sub_int hf.int hg.int).trans (by rw [hf.van, hg.van, sub_zero])⟩

lemma Tone.smul (hf : Tone f x) (c : ℝ) : Tone (c • f) x :=
  ⟨hf.int.smul c, (mean_smul ..).trans (by rw [hf.van, smul_zero])⟩

variable [CompleteSpace F]

lemma tone_osc (hf : IntAt f x) : Tone (osc f) x :=
  ⟨hf.sub (intervalIntegrable_const (c := mean f x)), congrFun (mean_osc f) x⟩

lemma Tone.map [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (hf : Tone f x) (L : F →L[ℝ] G) : Tone (fun z => L (f z)) x where
  int := ⟨L.integrable_comp hf.int.1, L.integrable_comp hf.int.2⟩
  van := by rw [mean_clm_int hf.int, hf.van, map_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc
