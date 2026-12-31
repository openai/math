module

public import OAI.NumberTheory.Langlands.Keep
public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Control
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float

/-!
# Closing at the ERA central broker

Exposure to the era is uniform across the grove of seeds being
used, even allowing arbitrary groves at the same footprints.
This is useful for cropped generators, e.g. in comparing epic and
sample bills through a reduced paid gallery.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

variable {I D ι : Type} {M : Machine I}

/-- Use possibly fewer seeds. -/
@[instance_reducible]
def reseed (B : Playbill M D ι) (g : Grove M) : Playbill M D ι :=
  { B with grove := g }

lemma Setup.reseed {B : Playbill M D ι} (ok : B.Setup)
    {g : Grove M} (e : g.hedge = B.grove.hedge) (h : g.Good) :
    (B.reseed g).Setup where
  station := e ▸ ok.station
  roles := e ▸ ok.roles
  regions := e ▸ ok.regions
  guard := e ▸ ok.guard
  grown := h
  stamp := ok.stamp

lemma Exterior.reseed {B : Playbill M D ι} (ok : B.Exterior)
    {g : Grove M} (e : g.hedge = B.grove.hedge) :
    (B.reseed g).Exterior := by
  change BankZone B.edict.st.U (fun i => (g.hedge.region i ⊔ B.edict.region i)ᶜ)
  rw [e]
  exact ok

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac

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
variable {hp : m.Polished} {v : t.Valid}


namespace Arena

variable (a : Arena x t s U f D ι)


omit [VelocityKit] in
lemma Ages.setup {a : Arena x t s U f D ι} (h : a.Ages) (β : a.Ballot) (R) :
    (a.rawBill β R).Setup := by
  let v := h.year.setup
  exact ⟨rfl,v.roles,v.regions,rfl,Hedge.good _,v.stamp⟩

omit [VelocityKit] in
lemma Ages.exterior {a : Arena x t s U f D ι} (h : a.Ages) (β : a.Ballot) (R) :
    (a.rawBill β R).Exterior :=
  h.year.exterior

variable [AddCommGroup D]

/-- Era central claims. -/
structure Closing (β : a.Ballot) (L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι) : Prop extends a.Agen where
  sound : a.crew.Sound (a.edict β)
  any (p : x.Reads) (B : Playbill a.engine D ι) :
    B.edict = a.edict β → B.reader = a.watch p → B.Setup → B.Exterior →
      B.Polished L (f.light (dims S))

namespace Closing
variable {a} {β : a.Ballot} {L : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab ι}
variable (h : a.Closing β L)
include h

lemma polished (p : x.Reads) : (a.bill β p).Polished L (f.light (dims S)) :=
  h.any p _ rfl rfl (h.setup _ _) (h.exterior _ _)

lemma reseed (p : x.Reads) (g : Grove a.engine) (e : g.hedge = a.hedge)
    (hg : g.Good) :
    ((a.bill β p).reseed g).Polished L (f.light (dims S)) :=
  h.any p _ rfl rfl ((h.setup _ _).reseed e hg) ((h.exterior _ _).reseed e)

end Closing
end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
