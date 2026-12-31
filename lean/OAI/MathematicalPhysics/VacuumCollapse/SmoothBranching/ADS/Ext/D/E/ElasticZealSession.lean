module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Material
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed

/-!
# Sessions in a choke

For F.D6, D8 and D9. At an active node of the choke we will simultaneously
run many compact transmissions indexed by public data (`Session`). Each uses
an additional box of assignments (`Tags`); the patterns of visibility among
the participants will be used to realize the transmissions by ordinary
launches. Here we record how to put the session parameters in the digit vector.

`Fits` is only the basic combinatorial test. We keep parameters on entire
tables; not all entries need be used (e.g., we can put zeros off the eligible
sessions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place

variable [Request] [Design] [Forecast] {m : Menu}

namespace Place

/-- Node of a fresh transmission at the choke. -/
def Node.Active (n : Node m) (j : ℕ) : Prop :=
  n.date.val = j ∧ (n.kind = .loom ∨ n.kind = .pair)

/-- Paying a ray of the immediately preceding date; a weaker price
is allowed here for feature transmissions. -/
def Node.Fragile (n : Node m) : Prop :=
  ∃ r arm, n.prev? = some (r, arm) ∧ r.node.date.val + 1 = n.date.val

/-- Ray participating in such a feature transmission. -/
def Ray.Fragile (r : Ray m) : Prop :=
  r.node.Fragile ∧ ∃ e, dims.Feature e ∧ dims.On e r.leg

end Place

variable [Zoom]

namespace Place.Book
variable (b : Book)

def cup : J.Zed := J.Zed.floor (mon (-b.i 2))
def vault : J.Zed := J.Zed.floor (mon (-8 * b.i 2))

instance : Zero b.cup.set := ⟨⟨0, by simp [cup, (mon_pos _).le]⟩⟩

end Place.Book

/-- Box of foil-digit assignments. -/
abbrev Tags (b : Book) := Tag → b.cup.set

variable {b : Book}

/-- Table of public parameters: cell, cash digit and parent chit. -/
abbrev Session (a : Atlas b) :=
  a.Cell × b.vault.set × Chit b.page b.vault.set

namespace Session
variable {a : Atlas b} (s : Session a) (n : Node b.page)

abbrev cell : a.Cell := s.1
abbrev cash : K := s.2.1.val.val
abbrev parent : Chit b.page K := fun i => (s.2.2 i).val.val

/-- Basic test. We use positive cash; negative by conjugation. -/
structure Fits : Prop where
  pos : 0 < s.cash
  loom : n.prev? = none → s.parent = 0
  pair {r arm} : n.prev? = some (r, arm) → s.parent ≠ 0 ∧ r.Visible s.parent

/-- Copy the parent off the current date;
on the date use just head, cash, and tag digits. -/
def fill (t : Tag → K) : Chit b.page K := fun i =>
  if i.1 = n.date then
    match i.2 with
    | .head => 1
    | .cash => s.cash
    | .foil k => t k
    | _ => 0
  else s.parent i

def pay (t : Tags b) : Chit b.page K := s.fill n (fun k => (t k).val.val)

end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
