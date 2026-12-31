module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tray.Display
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tray.Balance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Develop

/-!
# Pricing the initial resolution
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

open Zoom Kaleid Kaleid.Air Filter
open scoped Topology RealInnerProductSpace
set_option autoImplicit false
variable {D : Tube}

namespace Tray

open Real (exp)
open Atelier
variable {O : Type} [CommRing O] {P : Params O} {A g : ℝ} {k d : ℕ}

lemma priced (p : Platter k d (exp (-g))) (a : 1 ≤ A) (g₀ : 100 ≤ g)
    (factor : P.box.factor ≤ A)
    (size : ((6*k+1 : ℕ) : ℝ) ≤ exp (2*(A*g)))
    {Ω} (R : Rig P Ω) :
    Offers P (120 * fuel (d+1) * A) g (BoundedImpl R (120 * fuel (d+1)*A) g) := by
  have a₀ : 0 ≤ A := by linarith
  have pos : 0 ≤ A*g := mul_nonneg a₀ (by linarith)
  refine p.offers P ?_ (fun s => ?_)
  · refine (pow_le_pow_left₀ (by positivity) size 3).trans ?_
    rw [← Real.exp_nat_mul,mul_assoc (_ * fuel _)]
    push_cast
    apply Real.exp_le_exp.mpr
    nlinarith [fuel_large (d+1)]
  cases R with
  | make X big =>
  intro G g₁ x y z hx hy hz
  let t := A*G
  have tA : A ≤ t := le_mul_of_one_le_right a₀ (by linarith)
  have tG : G ≤ t := le_mul_of_one_le_left (by linarith) a
  let j : Job P := ⟨h (6*k)^5,_,pow_pos p.step_pos _,
    pow_le_one₀ p.step_pos.le (by linarith [p.step_le]),big⟩
  refine display p s hx hy hz j rfl (G := 12*t) ⟨by linarith,?_,?_⟩ ?_ ?_

  · linarith [Real.add_one_le_exp (12*t)]
  · change exp (-(12*t)) ≤ h (6*k)^5 / 2
    rw [Real.exp_neg,h,one_div,inv_pow,div_eq_mul_inv,← mul_inv]
    have n : 0 < ((6*k : ℕ) : ℝ) := by linarith [p.size]
    apply inv_anti₀ (by positivity)
    calc
      _ ≤ exp (2*t)^5 * exp (2*t) := by
        have l : ((6*k : ℕ) : ℝ) ≤ exp (2*t) :=
          (le_trans (by exact_mod_cast Nat.le_succ _) size).trans (by unfold t; gcongr)
        gcongr
        linarith [Real.add_one_le_exp (2*t)]
      _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add]; push_cast; ring_nf
  · calc
      _ ≤ exp t * exp (-(12*t)) := by gcongr; linarith [Real.add_one_le_exp t]
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  · unfold t; exact le_of_eq (by ring_nf)

theorem bounded : BoundedResolution := by
  intro O _ P
  obtain ⟨C,d,c,hn⟩ := resolve 3 (by decide)
  obtain ⟨n,e⟩ := eventually_atTop.1 hn
  let A := max (max (n:ℝ) C) P.box.factor
  have f : P.box.factor ≤ A := le_max_right ..
  have a : 1 ≤ A := P.box.one_le_factor.trans f
  refine ⟨_, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 120) (fuel_large (d+1))) a, ?_⟩
  intro g hg _ R
  let k := ⌈exp (A*g)⌉₊
  have l : g ≤ A*g := le_mul_of_one_le_left (by linarith) a
  have v : A ≤ A*g := le_mul_of_one_le_right (by linarith) (by linarith)
  have w := Real.add_one_le_exp (A*g)
  have b : 6 * exp (A*g) ≤ ((6*k : ℕ) : ℝ) := by
    push_cast; gcongr; exact Nat.le_ceil _
  have mn : (n : ℝ) ≤ A := (le_max_left ..).trans (le_max_left ..)
  have mc : C ≤ A := (le_max_right ..).trans (le_max_left ..)
  have lo : n ≤ 6*k := by exact_mod_cast (show (n:ℝ) ≤ ((6*k : ℕ):ℝ) by linarith)
  obtain ⟨-,K,image⟩ := e _ lo
  have big : 100 ≤ ((6*k : ℕ):ℝ) := by linarith
  have pos : 0 < ((6*k : ℕ):ℝ) := by linarith
  refine priced ⟨C,K,image,by exact_mod_cast big,?_,?_⟩ a hg f ?_ R
  · rw [h]; field_simp; linarith
  · rw [h,Real.exp_neg]; field_simp
    linarith [Real.exp_le_exp.mpr l]
  · rw [two_mul,Real.exp_add]
    push_cast
    nlinarith [Nat.ceil_lt_add_one (Real.exp_pos (A*g)).le]

end Tray

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
