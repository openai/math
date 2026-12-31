module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.IsScale.Le.AsymMore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-!
# Equivalent scales: mass and probe cost
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace IsScale

variable {α : Type*} {l : Filter α} {t : α → ℝ} {s : IsScale l t} {f g : α → ℝ}

theorem Match.tendsto (h : s.Match f g) (ht : Tendsto t l (𝓝 0)) {a}
    (hg : Tendsto g l (𝓝 a)) : Tendsto f l (𝓝 a) := by
  have k := ((s.match_iff.mp h).mul ht).add hg
  rw [zero_mul, zero_add] at k
  refine k.congr' ?_
  filter_upwards [s.pos] with i hi
  rw [div_mul_cancel₀ _ hi.ne', sub_add_cancel]

theorem Match.mul_const (h : s.Match f g) (c : ℝ) :
    s.Match (fun i => f i * c) (fun i => g i * c) := by
  simpa only [mul_comm c] using h.const_mul c

theorem tendsto_zero (s : IsScale l t) (h : Tendsto f l (𝓝 0)) :
    s.Match (fun i => f i * t i) (fun _ => 0) := by
  simpa only [zero_mul] using s.of_tendsto h

end IsScale

def coin (z : TimeGroup G) (s : Strip G) : ℝ := scale z * s.mass

theorem coin_pos (z : TimeGroup G) (s : Strip G) : 0 < coin z s :=
  mul_pos (scale_pos z) s.mass_pos

theorem coinScale (z : TimeGroup G) : IsScale (thin z) (coin z) :=
  .of_forall fun s => coin_pos z s

theorem massScale (z : TimeGroup G) : IsScale (thin z) Strip.mass :=
  .of_forall Strip.mass_pos

variable {z : TimeGroup G} {f g : Strip G → ℝ}

theorem IsScale.Le.of_coin (h : (coinScale z).Le f g) : (massScale z).Le f g := by
  intro ε he
  simpa only [coin, ← mul_assoc, div_mul_cancel₀ _ (scale_pos z).ne'] using
    h _ (div_pos he (scale_pos z))

theorem IsScale.Le.to_coin (h : (massScale z).Le f g) : (coinScale z).Le f g := by
  intro ε he
  simpa only [coin, ← mul_assoc] using h _ (mul_pos he (scale_pos z))

theorem massScale_times_coin (h : Tendsto f (thin z) (𝓝 0)) :
    (massScale z).Match (fun s => coin z s * f s) (fun _ => 0) := by
  have k := (coinScale z).tendsto_zero h
  simp only [mul_comm (coin z _)]
  exact ⟨k.le.of_coin, k.ge.of_coin⟩

theorem Cell.massScale (c : Cell G) : IsScale c.tiny Strip.mass :=
  .of_forall Strip.mass_pos

theorem massScale_of_tiny (h : ∀ᶠ c in Cell.near z, c.massScale.Le f g) :
    (massScale z).Le f g := fun ε he => eventually_thin.mpr (h.mono fun _ k => k ε he)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
