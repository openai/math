module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark

/-!
# Year-surface of a duration stock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {G : GGov g L}
variable {D : Depot L}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

/-- Different widths, on the same wire layout as the generic rank era. -/
structure EraStock (G : GGov g L) where
  year : Multiplier → Year L G.script
  buttons : ∀ w, (year w).Buttons

namespace EraStock

abbrev years (v : EraStock G) (d : I → Multiplier) :
    Years L (G.script.theme I) := fun i => v.year (d i)

abbrev coupon (v : EraStock G) (d : I → Multiplier) :
    (v.years d).Buttons := fun i => v.buttons (d i)

abbrev hub (v : EraStock G) (D : Depot L) (d : I → Multiplier) (A : Face)
    (i : G.Pad U) :=
  D.hub (v.years d) A i

end EraStock

/-- Sector at larger campaign: expose a single slot regardless of pad deck. -/
abbrev Gov.workPatch (G : GGov g L) (p : Spark g) (A : Face) :
    (G.script.theme I).Patch :=
  fun _ => G.bureau.request () A p.colors

/-- Eligible pad in larger campaign. In the special case `A = p.face`,
this reads `G.GApt (p.ramp I) i`. -/
abbrev Gov.Works (G : GGov g L) (p : Spark g) (A : Face) (i : G.Pad U) :=
  (G.workPatch p A).Apt p.face A i

structure Bonus (D : Depot L) (v : EraStock G) where
  read {I : Type} {U : UFrame I} (d ν : I → Multiplier) (p : Spark g) (A : Face)
    (i : G.Pad U) : (v.hub D d p.face i).C.Obj → ℂ

namespace Vice

abbrev ratio (d ν : I → Multiplier) (i : I) : Multiplier :=
  ⟨(d i).1 / (ν i).1, div_pos (d i).2 (ν i).2⟩

end Vice

end OAI.NumberTheory.Langlands.ArithmeticShtukas
