module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Notes
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Dock
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
import OAI.NumberTheory.Langlands.Low.Door.Basic

/-!
# End posting slips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)



open Lander Mirror Showroom
open scoped WindowOp

variable [QLinear B.N] (v : t.Valid) (u : m.Polished)
variable (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)
variable (w : Size)

/-- Raw end postage stamp. -/
abbrev EndGear := m.gear u.back w.property

abbrev fromSocket := (t.root a c).armor.socket w

abbrev Mail (X : B.N.op) := c.J → (EndGear u w).c.Cut (m.wire X)

abbrev split {X : B.N.op} (q : Mail u c w X) (j) :=
  (m.gate u.back).cut w.property (q j)

abbrev reach {X : B.N.op} (q : Mail u c w X) :=
  sendSub m.A c.V w
    ((t.root a c).emb.op X) (split u c w q)

abbrev Vault := Depot (t.fromSocket a c w).palet

abbrev Machine (d : t.Vault a c w) :=
  Press d (t.root a c).wire c.V (fun _ => EndGear u w) (fun _ => m.wire)

def CanFly : Prop :=
  ∃ (d : t.Vault a c w) (_ : d.Ready) (P : t.Machine u a c w d),
    ∀ (X : B.N.op) {Y} (f : Mor ((t.root a c).wire X) Y), ∃ q,
      P.View X ((t.fromSocket a c w).palet.comap f ⊥) q ∧
      (t.post v a c z).wash.s.sp (((t.root a c).listen w).map f).ker = t.reach u a c w q


abbrev Flights := ∀ a c z w, t.CanFly v u a c z w

omit [Serre.Available] [Brew] [Blend] in
lemma arrive_dist {X : B.N.op} (q : Mail u c w X)
    {Y} (f : Mor (m.wire X) Y) (j) :
    dist (q j) ((EndGear u w).c.comap f ⊥) =
      dist (split u c w q j) ((m.listen w).map f).ker := by
  have h : (m.gate u.back).On w.property (q j) :=
    u.back.full u.full w.property (X := m.emb.op X) (q j)
  have k := m.pair_kernel u.back w.property f
  rw [← Mor.pull_bot] at k
  exact (h.pair.dist k).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

