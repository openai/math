module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Salon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Display

/-!
# Printing from a salon

Suppose we have booths differing only in the playbill readers.
Suppose the paid readers factor through the salon: common assignments
postcomposed with each respective sight. This yields a common roll
in the salon (diagram; with extra data for pricing).
And indeed we have this factorization for the readers `watch`
of a vase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications PIT _root_.CategoryTheory DG Wedge

-- As in Tyrol.Print, avoid projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {I D : Type} {M : Machine I} {C : Ac.{0}}

/-- A reader into the salon (rather than a heart). -/
structure Carousel (C : Ac.{0}) (M : Machine I) (D : Type) where
  obj : PIT.Sheet M.N D → C
  map (p q) : MX M p.box q.box → Mor (obj p) (obj q)

namespace Carousel

variable (a : Carousel C M D)

/-- As a reader at any sight. -/
@[instance_reducible]
def read (v : Sight C) : Reader M D where
  heart := v.H
  obj p := v.read (a.obj p)
  map p q f := v.read.map (a.map p q f)

variable {ι : Type} [AddCommGroup D]

/-- Roll in the salon. Ignores the reader of `B`.
Base change along any sight is definitionally `Playbill.roll` at that reader. -/
def roll (B : Playbill M D ι) : Roll B.seeds B.edict.Packet C where
  live := B.roll.live
  obj i p := a.obj (B.plate i p.val)
  map i {_ _} f := a.map _ _ ((B.edict.program.rep f).wl (B.context i).sheet.box)
  stroke e p := a.map _ _ (B.stampMX (B.grove.mx _ e) p.val)

end Carousel

open Teller Wall

namespace Booth

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ}

variable (X : Booth Q)
    (a : Carousel C X.M' X.D') (r : Reader X.M X.D) (v : Sight C)

/-- Reread a booth, using the carousel on the paid side. -/
@[instance_reducible]
def rotate : Booth Q :=
  { X with
    A := { X.A with reader := r }
    desk := { X.desk with B := { X.desk.B with reader := a.read v } } }

/-- Family of patterns unchanged through rotation. -/
def flyer (s : Q.dir.desk.Script) : Pattern X.scene.seed C σ :=
  ⟨X.tester, X.branch s, (a.roll X.desk.B).pre X.login⟩

theorem shown :
    (X.rotate a r v).Shown X.scene.seed (X.flyer a) v
      ((X.rotate a r v).scene.gen .direct) := by
  let b := (a.roll X.desk.B).pre X.login
  let t : (X.rotate a r v).Print C := ⟨b, v.read⟩
  exact .here t ⟨fun _ => rfl,
    ⟨b.matchPost (Iso.refl (Sheet.showAF v.read))⟩⟩

end Booth
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase
open LatticeModifications Place Supply PIT Coat
open scoped Ac
open Wedge

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {r : x.Forms t} {j : x.Season}

variable {f : Face} {D ι : Type} (a : j.Vase s r U f D ι)
variable (rd : x.RawD s r) (v : t.Valid)

lemma opens : (a.kiosk rd v).Opens (j.lobby U rd v) := by
  intro z
  refine ⟨(a.kiosk rd v).main z, ?_⟩
  intro i
  exact (a.office.pin (r.station U f) z i).clear

/-- Common reader at a D kiosk. -/
@[instance_reducible]
def carousel : Tyrol.Carousel (j.salon U rd v) (x.engine s r) D :=
  ⟨(a.opens rd v).obj, (a.opens rd v).map⟩

lemma watch_eq (p) :
    a.watch rd v p = (a.carousel rd v).read (j.sight U rd v p) :=
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase
