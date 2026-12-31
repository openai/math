module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frost
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin.Aboard

/-!
Term-level positive comparisons on an Epic trail. The boundary gear
cuts admit full absolute comparison even near width zero among
bounded test families; agreement of the fee cuts themselves asserted
only on open marks.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι}

namespace Arena
namespace Trail
variable (k : a.Trail)

structure Frosted : Prop where
  lo {A μ} : a.old.st.Subzero A μ →
    a.old.st.Melts a.j.factor μ
      (fun i => (k.twins i).fleet.rootLoD (a.j.level i) (deg (A i)))
      (fun i => (k.twins i).fleet.rootLoA (a.j.level i) (deg (A i)))
  hi {A μ} : a.old.st.Subzero A μ →
    a.old.st.Melts a.j.factor μ
      (fun i => (k.twins i).fleet.rootHiD (a.j.level i) (deg (A i)))
      (fun i => (k.twins i).fleet.rootHiA (a.j.level i) (deg (A i)))

/-- Agreement on ordinary words. -/
def Colors : Prop :=
  ∀ {A μ z d}, OrdMark a.old.st z A μ → RoleSpare U A →
    a.old.head.live z d → ∀ b,
    a.old.st.Melts a.j.factor μ
      (fun i => (k.twins i).priceD (a.j.level i) (deg (A i))
        ((a.office.duo.cut d b).cut i (A i)))
      (fun i => (k.twins i).priceA (a.j.level i) (deg (A i))
        (fun j => (k.office.duo.cut d b).cut ⟨i,j⟩ (A i)))

/-- Agreement on signed terms, using any authenticated receipts. -/
def Crimson : Prop :=
  ∀ {A μ z d}, Mark a.old.st z A μ → a.old.st.Open A →
    a.old.head.live z d →
    ∀ {r : ∀ i, Slip a.engine i}, Auth a.old.st A r →
    ∀ {n : ∀ v, Slip k.engine v}, Auth k.edict.st (fun v => A v.1) n →
    ∀ b,
    a.old.st.Melts a.j.factor μ
      (fun i => (k.twins i).priceD (a.j.level i) (deg (A i))
        ((a.office.duo.cut d b).signed i (A i) (r i)))
      (fun i => (k.twins i).priceA (a.j.level i) (deg (A i))
        (fun j => (k.office.duo.cut d b).signed ⟨i,j⟩ (A i) (n ⟨i,j⟩)))

end Trail

variable (a)

structure Permafrost : Prop where
  ice : Glacial a.old.st a.office.lamp
  neve (k : a.Trail) : Glacial k.edict.st k.office.lamp
  frost (k : a.Trail) : k.Frosted

def Burnished : Prop := ∀ k : a.Trail, k.Crimson

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
