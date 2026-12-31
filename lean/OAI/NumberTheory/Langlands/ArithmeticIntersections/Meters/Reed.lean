module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Patch

/-!
# Old ports and patches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Patchwork
open scoped Ac

variable {C : Ac.{0}}

/-- Solo port panel with trivial score and state. -/
@[instance_reducible] def panel (K : Canvas C) (P : C) :=
  Panel.of K ⟨.unit,P⟩ 0 ⊥

structure Inlet {C : Ac.{0}} (A : C) where
  port : C
  f : Mor port A

structure Outlet {C : Ac.{0}} (A : C) where
  port : C
  f : Mor A port

/-- One inlet, one outlet. -/
structure Reed {C : Ac.{0}} (A : C) where
  inlet : Inlet A
  outlet : Outlet A

namespace Reed

@[instance_reducible] def patch (K : Canvas C) (A : Space C) (r : Reed A.port) : Patch K A :=
  ⟨panel K r.inlet.port, panel K r.outlet.port, fun _ _ => r.inlet.f, fun _ _ => r.outlet.f⟩

end Reed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
