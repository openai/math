module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PullLaw

/-! # Pullback and color scaling -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

variable {C D : Ac.{0}} [Tensor C] [Tensor D] (F : TFun C D) {r : ℝ≥0}

open Tensor (Format)

namespace Price

variable {N : Type} {p : Price D (RayStar N)} {good : C → Prop} {good' : D → Prop}
  {A B : Ports C} {L : Type} [Finite L]

theorem pull_paint (c) (G : Format (Book N) L) (s f) :
    (p.pull F r).val (A.paint c) (B.paint c) G s f =
    p.val ((A.send F r).paint (r*c)) ((B.send F r).paint (r*c)) G s (fun i => Rotor.send F A B (f i)) := by
  rw [pull_val]
  congr 1 <;> simp [Ports.send, Ports.paint, Ports.mapColor, Ports.recolor, Ports.vectors_eq]

variable {F}

theorem Embeds.colorless (h : p.Embeds F r good good') (hp : p.Colorless good') :
    (p.pull F r).Colorless good where
  eq hf := by
    rw [pull_paint, mul_zero]
    exact hp.eq (h.allowed hf)

theorem Embeds.homogeneous (h : p.Embeds F r good good') (hp : p.Homogeneous good') :
    (p.pull F r).Homogeneous good where
  eq hf q hq := by
    rw [pull_val, pull_val, ←hp.eq (h.allowed hf) q hq]
    congr 1 <;> simp [Ports.send, Ports.scale, Ports.mapColor, Ports.mapTime, Ports.recolor,
      Ports.retime, Ports.vectors_eq, mul_left_comm r q]

end Price
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
