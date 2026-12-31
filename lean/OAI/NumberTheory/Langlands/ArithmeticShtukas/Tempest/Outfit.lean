module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.Fidelity

/-!
# Deploying a leg

Each boat gives a tailor and hence actor, with wind syntax against
any other boat. Each leg gives a tour (the passive reel specified by
a passive junction separately). The wind
formulas are then automatic, turning line control into tracking.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications

namespace Boat

variable {B : Backdrop} {P : WireSys B.N} (x : Boat P.op)

@[instance_reducible]
def tailor : Tailor P where
  a := x.a
  wire := x.wire
  seed := x.seed
  test := x.test
  special := x.special

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S} (s : g.Shop)

abbrev actor := x.tailor.actor s

@[instance_reducible]
def mast : Mast (x.actor s) where
  s := { C := x.L
         inc := x.inc
         bij := x.bij
         core := x.core
         through := x.through }
  cab := x.cab
  c := x.c

end Boat

open Filter WireSys

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S} (s : g.Shop)
    {P Q : WireSys B.N} {Ω : Store.{0}}

namespace Leg

variable {x : Ship Ω P.op} {y : Ship Ω Q.op} {I : Type}
    (U : UFrame I) {v : x.View} {w : I → y.View}
    (p : P.Junction (fun _ : I => Q)) (f : Leg x v y w)

@[instance_reducible]
def tour : (x.actor s).Tour v (T := (B.script S Q).theme I)
    (fun _ => y.actor s) w where
  s := (x.mast s).s
  t _ := (y.mast s).s
  wind := (x.mast s).wind v (y.mast s) w f.vane
  reel := Tender.reel S p

theorem tracks (X : B.N.op) (q r) :
    (f.tour s p).wind.Tracks X q r ↔
      f.Line (x.read v q) (fun i => y.read (w i) (r i)) :=
  (x.mast s).tracks v (y.mast s) w f.vane (fun i => y.good (w i)) X q r

variable {U f} {z : I → ∀ {X}, P.op.pred X → Q.op.pred X} (h : f.Safe U z)
include h

private theorem bridge_ok :
    ((x.mast s).bridge v (y.mast s) w f.vane).Valid U :=
  (x.mast s).valid_bridge v (y.mast s) w f.vane (x.good v) (fun _ => y.good _) h.fresh.valid

theorem valid_wind : (f.tour s p).wind.Valid U := (bridge_ok s h).wind

theorem guards {r} (hr : Ω.Bank r) :
    (f.tour s p).wind.Guards U (x.loc r) (fun _ => y.loc r) :=
  (bridge_ok s h).guards (h.fresh.guards r hr)

theorem seeds {r} (hr : Ω.Bank r) (hx : x.seed = x.loc r) (hy : y.seed = y.loc r) :
    (f.tour s p).wind.Seeds U := by
  change (f.tour s p).wind.Guards U x.seed (fun _ => y.seed)
  rw [hx,hy]
  exact guards s p h hr

theorem fidelity {r t} (hr : Ω.Bank r) (ht : Ω.Bank t)
    (hy : Disjoint (y.loc r) (y.loc t)) : (f.tour s p).wind.Fidelity U := by
  apply (valid_wind s p h).fidelity _ _ (.of_forall (fun _ => hy))
  · exact fun X q hq => guards s p h hr X q (hq.mono bot_le)
  · exact fun X q hq => guards s p h ht X q (hq.mono bot_le)

theorem sends {X} (q : P.op.pred X) :
    (f.tour s p).wind.Tracks X ((x.special v).sp q)
      (fun i => (y.special (w i)).sp (z i q)) :=
  (tracks ..).mpr (h.signal q)

end Leg
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
