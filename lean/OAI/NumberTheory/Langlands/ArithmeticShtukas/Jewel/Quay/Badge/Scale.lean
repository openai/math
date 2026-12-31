module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Badge

/-! Scaling of the badge. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers}

theorem Quay.Badge.scale {x : Quay y} {u v : x.Fee} {A : x.Test} {c : ℝ}
    (b : x.Badge u A) (cp : 0 < c) (g : ∀ d X, u d X = c * v d X) :
    x.Badge v A := by
  intro P lo hi δ left lt right δp
  filter_upwards [b P left lt right (mul_pos cp δp)]
  rintro α ⟨h, ε, hp, small⟩
  refine ⟨h, ε, hp, fun d hd t a storm => small d hd t a ?_⟩
  rcases storm with buzz | ⟨n, hn, f, bad⟩
  · left
    change c * δ * α ≤ _
    rw [g, abs_mul, abs_of_pos cp, mul_assoc]
    exact mul_le_mul_of_nonneg_left buzz cp.le
  · right
    refine ⟨n, hn, f, fun r hr => ?_⟩
    change _ ≤ -(c * δ * α)
    rw [Price.readIm, g, g, ← mul_sub, mul_assoc, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (bad r hr) cp.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
