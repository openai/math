module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Curve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Topology

/-!
# Horizontal first variation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Filter Topology
open scoped Analytic

variable [Palette] {K : Type} [NontriviallyNormedField K] [Algebra ℚ K]
variable {P : refE.pts K}

private def slope (P Q : refE.pts K) : K :=
  (y (P + Q) + y P) * (1 - x P * (x Q)⁻¹) / (1 - y P * (y Q)⁻¹)

private lemma expansion (hp : P ≠ 0) :
    ∀ᶠ Q in 𝓝 (0 : refE.pts K), x (P + Q) - x P = slope P Q * t Q := by
  have hX : ContinuousAt (fun Q : refE.pts K => 1 - x P * (x Q)⁻¹) (0 : refE.pts K) :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_inv_x)
  have hY : ContinuousAt (fun Q : refE.pts K => 1 - y P * (y Q)⁻¹) (0 : refE.pts K) :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_inv_y)
  filter_upwards [principal, continuousAt_brim.eventually_ne (by rw [brim_zero]; exact one_ne_zero),
      hX.eventually_ne (show _ ≠ 0 by simp), hY.eventually_ne (show _ ≠ 0 by simp)] with Q h hb hx hy
  rcases eq_or_ne Q 0 with rfl|hq
  · simp
  have ex : x Q ≠ 0 := right_ne_zero_of_mul ((h hq).1.trans_ne hb)
  have ey : y Q ≠ 0 := right_ne_zero_of_mul ((h hq).2.trans_ne (neg_ne_zero.mpr hb))
  have dx : x P ≠ x Q := by
    intro e
    rw [e,mul_inv_cancel₀ ex,sub_self] at hx
    exact hx rfl
  have c := (chord ((y P-y Q)/(x P-x Q)) hp hq dx (div_mul_cancel₀ _ (sub_ne_zero.mpr dx))).2.2
  rw [slope,t,div_mul_eq_mul_div,eq_div_iff hy,c]
  simp
  field_simp
  ring

/-- Horizontal derivative at a finite point, in local parameter `t`. -/
lemma x_first (hp : P ≠ 0) {ι : Type*} {l : Filter ι} {q : ι → refE.pts K} {r : ι → K} {b : K}
    (hq : Tendsto q l (𝓝 0)) (ht : Tendsto (fun n => t (q n) / r n) l (𝓝 b)) :
    Tendsto (fun n => (x (P + q n) - x P) / r n) l (𝓝 (2*y P * b)) := by
  have hY : ContinuousAt (fun Q => y (P + Q)) 0 :=
    (continuousAt_y (by simpa using hp : P + 0 ≠ 0)).comp
      (continuousAt_const.add continuousAt_id)
  have h : ContinuousAt (slope P) 0 :=
    ((hY.add continuousAt_const).mul
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_inv_x))).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_inv_y))
      (by simp)
  rw [show 2*y P = slope P 0 by simp [slope,two_mul]]
  refine ((h.tendsto.comp hq).mul ht).congr' ?_
  filter_upwards [hq.eventually (expansion hp)] with i hi
  rw [hi,mul_div_assoc]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
