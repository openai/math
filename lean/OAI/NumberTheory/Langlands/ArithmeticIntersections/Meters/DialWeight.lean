module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Photoscore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Drum

/-!
# Adjusting crown weight for an exact primary rate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack
open scoped SG _root_.Topology

variable {U : UFrame ℕ} {o : OrdFrame} {p : Nat.Primes}

open Epoch
variable {A B : Lab o.kit} {T : PlaceTower}

open Photo Drawer

structure DialWeight (o : OrdFrame) where
  α : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ α n
  tendsto : Tendsto α o.U.f (𝓝 1)

namespace DialWeight
instance : One (DialWeight o) := ⟨⟨_,fun _ => zero_le_one,tendsto_const_nhds⟩⟩

abbrev count (t : PosReal) (n : ℕ) : ℝ := Nat.card (Slot t n)
lemma count_pos (t n) : 0 < count t n := Nat.cast_pos.mpr Nat.card_pos

variable (d : DialWeight o)

def weight (n : ℕ) := d.α n / count 1 n / o.R n

lemma nonneg_weight (n) : 0 ≤ d.weight n :=
  div_nonneg (div_nonneg (d.nonneg _) (count_pos ..).le) (o.R_pos _).le

lemma primary (n) : d.weight n * count 1 n * o.R n = d.α n := by
  unfold weight
  field_simp [(o.R_pos n).ne', (count_pos 1 n).ne']

lemma tends : Tendsto (fun n => d.weight n * o.proto.R n) o.U.f (𝓝 1) := by
  have k : Tendsto (fun n => count 1 n / Slot.count n) o.U.f (𝓝 1) :=
    (lane_scale 1).mono_left o.free
  rw [← div_one (1:ℝ)]
  refine (d.tendsto.div k one_ne_zero).congr fun n => ?_
  rw [Pi.div_apply, div_div_eq_mul_div,weight,o.proto_R,← mul_assoc,div_mul_cancel₀ _ (o.R_pos n).ne']
  ring


lemma on (c : Crown U o.proto)
    (h : ∀ n, Calibrated (c.belt n) (d.weight n)) : c.On := by
  have he : o.U = U := c.home
  subst U
  exact ⟨_,d.tends,fun n => by
    rw [mul_assoc, mul_inv_cancel₀ (o.proto.R_pos n).ne',mul_one]; exact h n⟩

@[instance_reducible] def drum (t : PosReal) : Drum o where
  w := d.weight
  nonneg := d.nonneg_weight
  I := Slot t
  rate := t
  tends := by
    have k : Tendsto (fun n => count t n / Slot.count n) o.U.f (𝓝 t.val) :=
      (lane_scale t).mono_left o.free
    rw [← one_mul t.val]
    refine (d.tends.mul k).congr fun n => ?_
    rw [o.proto_R,← mul_assoc, mul_assoc _ (Slot.count n : ℝ), mul_div_cancel₀ _ (by positivity)]
    exact mul_right_comm ..

end DialWeight

lemma Crown.meter {c : Crown U o.proto} (k : c.On)
    {f : lanternFilter p} (hf : f ≤ sky U p) {x y : Photo p A}
    {v : ℕ → ℝ} {r : ℝ}
    (hv : Tendsto (fun n => v n / o.R n) o.U.f (𝓝 r))
    (h : ∀ᶠ j in f, ∀ d,
      j.ear.r.Curve (fun _ => 1) (x j d) (y j d) (red d ^ 2 * v j.n) ∧
      j.ear.r.Curve (fun _ => 1) (y j d) (x j d) (red d ^ 2 * v j.n)) :
    Metered c f x y r := by
  have e : o.U = U := c.home
  subst U
  refine ⟨fun j d => red d ^ 2 * v j.n,h,?_⟩
  obtain ⟨a,t,k⟩ := k
  rw [← one_mul r]
  refine ((t.mul hv).comp ((sky_n _ p).mono_left hf)).congr fun j => ?_
  simp only [Function.comp_apply]
  rw [(k j.n).red_sum, o.proto_R,mul_inv_rev]
  have hn : 0 < (Slot.count j.n : ℝ) := by positivity
  field_simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
