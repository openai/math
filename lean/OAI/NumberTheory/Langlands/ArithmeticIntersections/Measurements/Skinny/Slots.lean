module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Tight

/-!
# Literal matrix slots yield tight runs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open OC

theorem Tight.recolor {C : Ac.{0}} [Tensor C] {P : FullSub C} [P.MulClosed] [P.UnitClosed]
    {A B : Ports C} {f} (h : Tight P A B f) (c d) :
    Tight P (A.recolor c) (B.recolor d) f :=
  ⟨h.source, h.target, h.small.recolor c d⟩

open Literal

variable {s : Scale} {f : Oscillator.Frame s} {p : ℕ} [Fact p.Prime] {N : Type}
variable {d : FixedScene f p N} {P : FullSub d.C} [P.MulClosed] [P.UnitClosed]
variable [BridgeTheorem] [Nontrivial N]

theorem tight_slots (x : Input d P) (A B : Slots s) {T : Tag N} {L : Type}
    {r : Entries (QpBar p) L (.ofSlots A) (.ofSlots B) T}
    (h : Valid (localBudget f p) (.ofSlots A) (.ofSlots B) T r) (l j) :
    Tight P (A.ports x.I.atom) (B.ports x.I.atom)
      (x.I.map A.wire B.wire (r l j)) :=
  let h₁ := x.bridge.legal A B h
  Tight.of_small (project_slots P _ x.atoms A 0) (project_slots P _ x.atoms B 0)
    (fun i => (x.mem _).mpr (h₁.source i)) (fun i => (x.mem _).mpr (h₁.target i))
    ((x.reads.legal A B h).runs l j) (narrowInc_map ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
