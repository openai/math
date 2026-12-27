module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Apply

/-!
# Restricting a scalar motion to the bead

At two fixed wide total widths paying the motion.
We can descend from scalar sheet to band `take` by sensors,
since wind acts on the band quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Sat

open _root_.CategoryTheory CategoryTheory P2

lemma π_band {I : Type*} [Finite I] {T : Type*}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C]
    {F G : Sh I T C} {d} (f : Sat F G d) (ps : List (Cut T)) (x y) (h : x + d ≤ y) :
    (Γmap (QSlot.π F ps)).app x ≫ (f.qslot ps).Γ.app x y h =
      f.Γ.app x y h ≫ (Γmap (QSlot.π G ps)).app y := by
  let R := sections I C
  change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
  rw [← R.map_comp, ← R.map_comp, π_qslot]

end BSD.SharedCat.Sat

namespace BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat Scroll

variable {C : Context} (B : Bead C)
variable {P Q : Width}

abbrev Move := Motion B.wire B.wire

abbrev fee (P Q) := totalPole Q - totalPole P

abbrev Pays (m : B.Move) (P Q) := m.Admits (fee P Q)

abbrev ride (m : B.Move) (P Q) : B.wireSec P ⟶ B.wireSec Q :=
  (m.app _ _).raw

abbrev mover (e : Pole) := C.R.OSat B.axis e

abbrev takeS (hp : B.roofS ≤ P) (τ) : B.wireSec P ⟶ B.bandObj 1 P τ := B.take B.bookS hp τ

variable {τ : ℕ}

def turn (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q) (ht : Small τ)
    (m : B.Move) :
    B.bandObj 1 P τ ⟶ B.bandObj 1 Q τ :=
  haveI : IsSplitEpi (B.takeS hp τ) := B.take_epi B.bookS hp ht
  section_ (B.takeS hp τ) ≫ B.ride m P Q ≫ B.takeS hq τ

lemma by_source
    {A : Type*} [Category* A] [Preadditive A]
    {x y : A} {X Y : Obj A} (r : RepBy X x) (s : RepBy Y y)
    (f : X ⟶ Y) (a : x ⟶ y)
    (h : (reps A).map a ≫ s.iso.inv = r.iso.inv ≫ f) :
    r.Rel s f a := by
  unfold RepBy.Rel
  rw [← cancel_mono s.iso.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, h, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

namespace Day

variable {B} (d : B.Day) {e : Pole}

open WX.Box

lemma clock (P : Width) :
    d.date P = STw.path d.p (totalPole P) :=
  (master C).file_twist d.k

lemma due (c : totalPole P + e ≤ totalPole Q) :
    d.date P + STw.path d.p e ≤ d.date Q := by
  rewrite [d.clock, d.clock, ← map_add]
  exact (STw.path d.p).monotone' c

abbrev breezeOver (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :=
  d.watch.breezeOver.map (f.app _ _ c)

abbrev rideArrow (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :=
  (d.watch.wind 1 f).Γ.app _ _ (d.due c)

abbrev turnArrow (τ) (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :=
  ((d.watch.wind 1 f).qslot (d.cuts τ)).Γ.app _ _ (d.due c)

abbrev pageS (hp : B.roofS ≤ P) :
    Viewer d.k.forget ((Γ (d.house 1)).obj (d.date P)) (d.red.obj (B.wireSec P)) :=
  d.pageView B.bookS hp
abbrev fileAt (P) := (master C).wireAt d.k P

lemma pageS_lamp (hp : B.roofS ≤ P) :
    d.pageS hp = (lampRep d.k ((master C).sheetSolid 1)
      ((master C).wireRep (B.reaches hp))).change d.k.forget :=
  (lamp_eq d.k _ _ : _)

lemma fileAt_wind (f : B.mover e)
    (c : totalPole P + e ≤ totalPole Q) :
    (d.fileAt P).Rel (d.fileAt Q)
      ((d.watch.wind 1 f).Γ.app _ _ ((d.watch.wind_breeze f).fee c))
      (d.breezeOver f c) :=
  (by_source _ _ _ _ ((d.watch.wind_breeze f).comm _ _ c) : _)

lemma peer_wind (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q)
    (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :
    (d.pageS hp).peer (d.pageS hq) (d.rideArrow f c) =
      d.red.map (f.app _ _ c).raw := by
  rewrite [d.pageS_lamp hp, d.pageS_lamp hq]
  exact RepBy.peer_sat d.k.forget
    ((master C).file_twist d.k) ((master C).file_twist d.k)
    ((master C).wire_lampRep d.k (B.reaches hp)) ((master C).wire_lampRep d.k (B.reaches hq))
    (d.due c) (d.fileAt_wind f c)

lemma red_ride (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q)
    (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :
    d.red.map (B.ride f.motion P Q) =
      (d.pageS hp).peer (d.pageS hq) (d.rideArrow f c) := by
  have := (C.R.binary_sWire B.axis).monic
  rw [peer_wind _ _ _ _, ride, f.motion_app c]

lemma turnArrow_take (τ) (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :
    d.takeArrow 1 P τ ≫ d.turnArrow τ f c = d.rideArrow f c ≫ d.takeArrow 1 Q τ :=
  (d.watch.wind 1 f).π_band (d.cuts τ) _ _ (d.due c)

lemma red_take (hp : B.roofS ≤ P) (τ) :
    d.red.map (B.takeS hp τ) =
      (d.pageS hp).peer (d.bandView 1 P τ) (d.takeArrow 1 P τ) :=
  (d.peer_take B.bookS hp τ).symm

lemma red_square (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q)
    (τ) (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :
    d.red.map (B.takeS hp τ) ≫
      (d.bandView 1 P τ).peer (d.bandView 1 Q τ) (d.turnArrow τ f c) =
        d.red.map (B.ride f.motion P Q) ≫ d.red.map (B.takeS hq τ) := by
  rw [d.red_take hp, d.red_ride hp hq f c, d.red_take hq,
    ← Viewer.peer_comp, ← Viewer.peer_comp, d.turnArrow_take]

lemma peer_turn (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q) (ht : Small τ)
    (f : B.mover e) (c : totalPole P + e ≤ totalPole Q) :
    (d.bandView 1 P τ).peer (d.bandView 1 Q τ) (d.turnArrow τ f c) =
      d.red.map (B.turn hp hq ht f.motion) := by
  have : IsSplitEpi (B.takeS hp τ) := B.take_epi B.bookS hp ht
  rw [turn, Functor.map_comp, Functor.map_comp, ← d.red_square hp hq τ f c,
    ← Category.assoc, ← Functor.map_comp, IsSplitEpi.id, CategoryTheory.Functor.map_id, Category.id_comp]

end Day

lemma take_turn (hp : B.roofS ≤ P) (hq : B.roofS ≤ Q) (ht : Small τ)
    (m : B.Move) (pay : B.Pays m P Q) :
    B.takeS hp τ ≫ B.turn hp hq ht m = B.ride m P Q ≫ B.takeS hq τ := by
  apply Day.red_joint (B := B) ⟨2,Nat.prime_two⟩
  intro n
  let d : B.Day := ⟨⟨2,Nat.prime_two⟩,n⟩
  let f := m.repr pay
  have e : f.motion = m := Motion.repr_motion ..
  have c : totalPole P + fee P Q ≤ totalPole Q := (add_sub_cancel ..).le
  rewrite [← e, Functor.map_comp, Functor.map_comp, ← d.peer_turn hp hq ht f c]
  exact d.red_square hp hq τ f c

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
