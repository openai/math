module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.SystemUL
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Gaussian fog

Gaussian displacement states, weak and array ultralimits. The tightness
criterion and the CLT to turn repeated doubling into Gaussian states.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open MeasureTheory ProbabilityTheory _root_.Filter Filter Topology
open scoped Real

section
variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [FiniteArea X] [Zero X]

/-- Gaussian displacement state. -/
def Fog (x : X) : Prop :=
  disp 0 x = gaussianReal 0 (dist 0 x ^ 2).toNNReal

lemma HasDyadic.fog {s : Set X} (h : HasDyadic s) {x} (hx : x ∈ s) : Fog x :=
  h.gaussian hx

end

namespace Fog

def mist (r : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (r^2).toNNReal, inferInstance⟩

@[simp] lemma coe_mist (r : ℝ) :
    (mist r : Measure ℝ) = gaussianReal 0 (r^2).toNNReal := rfl

lemma sq_mist (r : ℝ) : ∫ x, x ^ 2 ∂(mist r) = r ^ 2 := by
  have e := variance_fun_id_gaussianReal (μ := 0) (v := (r^2).toNNReal)
  rwa [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _), show (fun x : ℝ => (x - 0)^2) = (fun x => x^2) from
      funext fun x => by rw [sub_zero]] at e

lemma charFun_mist (r t : ℝ) :
    charFun (mist r : Measure ℝ) t = Complex.exp (-(r * (t : ℂ))^2 / 2) := by
  rw [coe_mist, charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _),
    Complex.ofReal_pow, Complex.ofReal_zero]
  congr 1; ring

lemma continuous_mist : Continuous mist := by
  apply SeqContinuous.continuous
  intro r d hr
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  simp only [Function.comp_apply, charFun_mist]
  exact ((((hr.ofReal.mul_const _).pow 2).neg).div_const _).cexp

lemma tendsto_charFun
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
    (hm : ∫ x, x ∂μ = 0) (hi : Integrable (fun x => x ^ 2) μ)
    (hv : ∫ x, x ^ 2 ∂μ = r ^ 2) (t : ℝ) :
    Tendsto (fun n : ℕ => charFun μ ((√n)⁻¹ * t) ^ n) atTop
      (𝓝 (charFun (mist r : Measure ℝ) t)) := by
  rw [charFun_mist]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_pow (by decide)] at hv
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg x) hi).mp hv
    have h1 (s : ℝ) : charFun μ s = 1 := by
      rw [charFun_apply]
      calc
        _ = ∫ _, (1 : ℂ) ∂μ := integral_congr_ae (h.mono fun x hx => by
          simp [sq_eq_zero_iff.mp hx])
        _ = _ := by simp
    simp only [h1, one_pow, Complex.ofReal_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_div, Complex.exp_zero]
    exact tendsto_const_nhds
  rw [← Complex.ofReal_mul]
  refine (tendsto_charFun_inv_sqrt_mul_pow (X := fun x => r⁻¹*x) (P := μ)
    (by fun_prop) (by rw [integral_const_mul, hm, mul_zero]) ?_ (r*t)).congr ?_
  · simp only [Pi.pow_apply, mul_pow]
    rw [integral_const_mul, hv, ← mul_pow, inv_mul_cancel₀ hr, one_pow]
  · intro n
    rw [charFun_map_mul, mul_left_comm, inv_mul_cancel_left₀ hr]

/-- Weak CLT in exactly the form used: dyadic iteration specified by
a characteristic recurrence. -/
lemma tendsto_doubling
    (μ : ℕ → ProbabilityMeasure ℝ) {r : ℝ}
    (hm : ∫ x, x ∂(μ 0 : Measure ℝ) = 0)
    (hi : Integrable (fun x => x ^ 2) (μ 0 : Measure ℝ))
    (hv : ∫ x, x ^ 2 ∂(μ 0 : Measure ℝ) = r ^ 2)
    (step : ∀ n (t : ℝ), charFun (μ (n+1)) t = charFun (μ n) ((√2)⁻¹ * t) ^ 2) :
    Tendsto μ atTop (𝓝 (mist r)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  refine ((tendsto_charFun hm hi hv t).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [step, ← ih, pow_succ, pow_succ, Real.sqrt_mul (by positivity), mul_inv, mul_assoc,
      pow_mul]

end Fog

open Fog

namespace Raw

/-- Law of one state. -/
def stateLaw {G : Rig} {V : Raw G} {A : G} (x : V.pt A) : ProbabilityMeasure ℝ :=
  ⟨disp 0 x, disp_prob (V.mass_eq A) _ _⟩

variable {I : Type} [Nonempty I] {G : I → Rig}
  {l : Ultrafilter I} {X : ∀ i, Raw (G i)} {A : piRig G}

/-- Convergence criterion. -/
def Misty (l : Ultrafilter I) (X : ∀ i, Raw (G i)) (A : piRig G)
    (x : ∀ i, (X i).pt (A i)) : Prop :=
  ∃ r : ℝ, Tendsto (fun i => dist 0 (x i)) l (𝓝 r) ∧
    Tendsto (fun i => stateLaw (x i)) l (𝓝 (mist r))

variable {x : ∀ i, (X i).pt (A i)}

lemma Misty.of_fog (hb : UL.Bd l 0 x) (hf : ∀ᶠ i in (l : Filter I), Fog (x i)) :
    Misty l X A x := by
  have h := hb.tendsto.congr (fun i => dist_comm (x i) 0)
  exact ⟨_, h, ((continuous_mist.tendsto _).comp h).congr'
    (hf.mono fun i hi => Subtype.ext hi.symm)⟩

lemma Misty.doubling {H : ℕ → Rig} {X : ∀ n, Raw (H n)} {A : piRig H}
    {x : ∀ n, (X n).pt (A n)} {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop)
    (h0 : vol (x 0) = 0) (hn : Near 0 (x 0))
    (hd : ∀ n, dist 0 (x (n+1)) = dist 0 (x n))
    (step : ∀ n (t : ℝ), charFun (disp 0 (x (n+1))) t =
      charFun (disp 0 (x n)) ((√2)⁻¹ * t) ^ 2) :
    Misty l X A x := by
  refine ⟨dist 0 (x 0), tendsto_const_nhds.congr fun n => ?_,
    (tendsto_doubling (fun i => stateLaw (x i)) ?_
       (disp_integrable_sq ..) (near_iff_disp_sq.mp hn) step).mono_left hl⟩
  · induction n with
    | zero => rfl
    | succ n ih => rw [hd]; exact ih
  · exact (disp_mean ..).trans (by rw [h0, vol_zero, sub_self])

lemma Misty.bd (h : Misty l X A x) : UL.Bd l 0 x := by
  obtain ⟨r,hd,_⟩ := h
  exact UL.bd_of_le hd (.of_forall fun i => (dist_comm ..).le)

lemma Sits.fog {p : (piAmbient l X).Region} {a : p.raw.pt A}
    (k : Sits a x) (h : Misty l X A x) :
    Fog a := by
  obtain ⟨r,hd,hm⟩ := h
  obtain rfl := tendsto_nhds_unique hd (sits_zero.dist_lim k)
  change disp 0 a = (mist (dist 0 a) : Measure ℝ)
  refine law_eq_of_weak_of_call (l := (l : Filter I))
    (fun i => disp_integrable 0 (x i)) (disp_integrable ..)
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm) (fun t => ?_)
  simp only [disp_call]
  exact k.gap_lim (sits_zero.shift t)

lemma Misty.near (h : Misty l X A x) :
    Near 0 (piMk l X (A := A) x) := by
  have k := seat_piMk h.bd
  obtain ⟨r,hd,hm⟩ := h
  exact seat_zero.rep.near_of_tendsto k.rep hm (.of_forall fun _ => rfl) (by
    rw [sq_mist]; exact hd.pow 2)

lemma Misty.sits (h : Misty l X A x) :
    Sits (pack (A := A) (piAmbient l X).tightRegion x) x :=
  sits_pack h.bd h.near

end Raw
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
