module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tab
import OAI.Probability.Langlands.Call

/-!
# Charge switch toll on a hot catalyst
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Probability.Langlands

open Filter Real
open scoped Ac Topology

open ProbabilityTheory _root_.MeasureTheory

private lemma gaussian {σ b : ℝ} (hs : 0 < σ) (hb : 0 ≤ b) :
    callPayoff (gaussianReal 0 (σ^2).toNNReal) (b*σ) ≤
      σ * exp ((1 - b^2) / 2) := by
  let t := (b+1)/σ
  let μ := gaussianReal 0 (σ^2).toNNReal
  calc
    _ ≤ ∫ x, σ * exp (-t*(b*σ)) * exp (t*x) ∂μ := by
      apply integral_mono_of_nonneg
      · exact .of_forall fun _ => le_max_right ..
      · exact (integrable_exp_mul_gaussianReal t).const_mul _
      refine .of_forall fun x => ?_
      change max (x-b*σ) 0 ≤ σ * _ * _
      rw [mul_assoc, ← exp_add, show -t*(b*σ)+t*x = t*(x-b*σ) by ring]
      rcases le_total (x-b*σ) 0 with h|h
      · rw [max_eq_right h]; positivity
      rw [max_eq_left h]
      calc
        _ ≤ σ * t * (x-b*σ) :=
          le_mul_of_one_le_left h (by
            dsimp [t]
            rw [mul_div_cancel₀ _ hs.ne']
            linarith)
        _ ≤ _ := by
          rw [mul_assoc]; gcongr
          linarith [add_one_le_exp (t*(x-b*σ))]
    _ = _ := by
      rw [integral_const_mul]
      change σ * _ * mgf (fun x => x) (gaussianReal 0 (σ^2).toNNReal) t = _
      rw [mgf_fun_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _), mul_assoc, ← exp_add]
      congr 2
      dsimp [t]
      field_simp
      ring

private lemma charge_bound {τ d s q : ℝ} (ht : 0 < τ) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hq : q ≤ 1 + s^2/(2*τ)) :
    exp q * callPayoff (gaussianReal 0 (τ*d^2).toNNReal) (s*d) ≤
      √τ * d * exp (3/2) := by
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    simp [gaussianReal_zero_var, callPayoff_dirac]
  · have u := sqrt_pos.mpr ht
    rw [show τ*d^2 = (√τ*d)^2 by rw [mul_pow, sq_sqrt ht.le],
      show s*d = (s/√τ)*(√τ*d) by rw [← mul_assoc, div_mul_cancel₀ _ u.ne']]
    refine (mul_le_mul_of_nonneg_left
      (gaussian (mul_pos u h) (div_nonneg hs u.le)) (exp_nonneg q)).trans ?_
    rw [mul_left_comm, ← exp_add]
    gcongr
    rw [div_pow, sq_sqrt ht.le, sub_div, div_div, mul_comm τ]
    linarith

/-- Choose duration short enough for both endpoint and middle errors. -/
lemma short {ε : ℝ} (h : 0 < ε) (d : ℝ) :
    ∃ τ ∈ Set.Ioc (0:ℝ) 1, √τ*d*exp (3/2) ≤ ε := by
  have f : Continuous (fun τ : ℝ => √τ*d*exp (3/2)) :=
    (continuous_id.sqrt.mul continuous_const).mul continuous_const
  have l := (f.continuousAt (x := 0)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨τ,a,k⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc 0 1 from
    Ioc_mem_nhdsGT one_pos).and (l.eventually
    (gt_mem_nhds (show _ < ε by simpa using h)))).exists
  exact ⟨τ,a,le_of_lt k⟩

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

/-- Catalyst can change without high call. -/
structure Cool (w : World I C H) (X : Block I) (x y : H) (u ε : ℝ) : Prop where
  go : Tab w (X.rack x) (X.rack y) (fun _ => aid _) u ε
  back : Tab w (X.rack y) (X.rack x) (fun _ => aid _) u ε

lemma Hot.cool {w : World I C H} {X x y τ q s ε}
    (h : Hot w.t X τ q) (ht : 0 < τ)
    (hs : 0 ≤ s) (hq : q ≤ 1 + s^2/(2*τ))
    (he : √τ * w.g.d x y * exp (3/2) ≤ ε) :
    Cool w X x y (s*w.g.d x y) ε := by
  have k (a b : H) (e : w.g.d a b = w.g.d x y) :
      Tab w (X.rack a) (X.rack b) (fun _ => aid _) (s*w.g.d x y) ε := by
    refine ⟨⟨h.valid,h.valid,rfl,temp_id ..⟩,?_⟩
    unfold Block.rack
    rw [w.wire.change h.valid,h.duration,e]
    exact (mul_le_mul_of_nonneg_right (h.mass w a).2 (callPayoff_nonneg ..)).trans
      ((charge_bound ht (w.g.nonneg x y) hs hq).trans he)
  exact ⟨k _ _ rfl,k _ _ (w.g.symm y x)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
