module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Signed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hinge
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Gain
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamCompact
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed profile to hinge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Minus

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory TimeGroup Multiplicative
open scoped ComplexOrder

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {P : Packets G} {f : ℝ → ℝ}

private lemma positive (r : G → ℝ) (hr : 0 < ∫ y, r y ∂haarProb G)
    (x : ℝ) (hx : 0 < laplace (fun t => (f t : ℂ)) x) :
    0 < ∫ z, exp (x*z.1.toAdd) * f z.1.toAdd * r z.2 ∂kappa G := by
  rw [kappa, integral_prod_mul (fun t : Multiplicative ℝ => exp (x*t.toAdd) * f t.toAdd) r]
  refine mul_pos ?_ hr
  change 0 < ∫ t, exp (x*t) * f t
  suffices (0:ℂ) < ↑(∫ t, exp (x*t) * f t) by exact_mod_cast this
  simpa only [← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_exp,laplace,
    smul_eq_mul] using hx

lemma transfer (hf : Signed f) (K : OpenNormalSubgroup G)
    (null : ∀ p : Seam G, p.Level K → (∀ y, traceAt y p.bal = f ∨ traceAt y p.bal = 0) →
      p ∈ P.null)
    (g : G) : P.Hinge K g (Real.log 3) := by
  classical
  let U := {y | g⁻¹ * y ∈ K}
  have o : IsOpen U := K.isOpen'.preimage (continuous_const.mul continuous_id)
  let r := U.indicator (fun _ => (1:ℝ))
  have hr : 0 < ∫ y, r y ∂haarProb G := by
    have : 0 < haarProb G U := o.measure_pos _ ⟨g, by simp [U]⟩
    unfold r
    rw [integral_indicator o.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  let v (z : TimeGroup G) := exp (-(1/2)*z.1.toAdd) * f z.1.toAdd * r z.2
  have kv : Factors v K := by
    intro t y k hk
    have e : y*k ∈ U ↔ y ∈ U := by
      simp only [U, Set.mem_ofPred_eq, ← mul_assoc]
      constructor
      · intro h
        rw [← mul_inv_cancel_right (g⁻¹*y) k]
        exact K.mul_mem h (K.inv_mem hk)
      · exact fun h => K.mul_mem h hk
    by_cases h : y ∈ U <;> simp [v,r,e,h]
  have tr (y) : traceAt y (balanced v) = f ∨ traceAt y (balanced v) = 0 := by
    have e (x) : traceAt y (balanced v) x = f x * r y := by
      change exp (x/2) * (exp (-(1/2)*x) * f x * r y) = _
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
        show x/2 + -(1/2)*x = 0 by ring, Real.exp_zero,one_mul]
    by_cases h : y ∈ U
    · left; funext x; simp [e,r,h]
    · right; funext x; simp [e,r,h]
  let p := Seam.mkOf v kv (fun y => by
    rcases tr y with e|e
    · rw [e]; exact hf.rapid
    · rw [e]; exact Rapid.zero)
  refine gain (p := p) kv ?_ ?_ (null _ kv tr) ?_ ?_
  · intro z hz
    by_contra h
    apply hz
    change v z = 0
    unfold v r
    rw [Set.indicator_of_notMem (show z.2 ∉ U from h),mul_zero]
  · intro z hz
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hf.sign _ hz))
      (Set.indicator_nonneg (by intros; exact zero_le_one) _)
  · exact positive r hr _ (by push_cast; exact hf.minus)
  · have e : (fun z => exp z.1.toAdd * p z) =
        fun z => exp (1/2*z.1.toAdd) * f z.1.toAdd * r z.2 := by
      funext z
      rw [show p z = v z from rfl]
      unfold v
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      ring_nf
    rw [Seam.flip_mass, e]
    exact positive r hr _ (by push_cast; exact hf.plus)

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
