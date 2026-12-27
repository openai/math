module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SendsTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Mail through reduction

Compatibility of sensor movements with reduction, also
as a `TracksRed`. Thus gives viewer compatibility via
`peer_sonar_red`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory SharedCat P2

namespace Sense
variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}
    [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs rs : List (Cut (STw p I))} {a b c : STw p I} {x y z : Wrd I}

/-- Slots regular at two precisions. -/
structure Tie (m : ℕ) (x : Wrd I) (ps : List (Cut (STw p I))) : Prop where
  upper : QSlot.Regular (S.X x) ps
  lower : QSlot.Regular ((S.withN m).X x) ps

namespace Tie

variable {S} {m : ℕ} (u : S.Tie m x ps) (v : S.Tie m y qs)
    (h : m ≤ S.n)

include u in lemma descends : (S.red h x).Descends ps ps :=
  S.red_descends h x u.upper u.lower

abbrev txn :=
  (S.red h x).qslot (u.descends h)

abbrev iso (a) :
    (Obj.change (S.redOver h)).obj (S.sec x ps a) ≅ (S.withN m).sec x ps a :=
  (u.txn h).app a

def Square (f : S.sec x ps a ⟶ S.sec y qs b)
    (g : (S.withN m).sec x ps a ⟶ (S.withN m).sec y qs b) : Prop :=
  (Obj.change (S.redOver h)).map f ≫ (v.iso h b).hom =
    (u.iso h a).hom ≫ g

lemma square_sat {d e}
    {f : Sat (S.slot x ps) (S.slot y qs) d}
    {g : Sat ((S.withN m).slot x ps) ((S.withN m).slot y qs) e}
    (r : (u.txn h).Rel (v.txn h) f g) (fee : a + d ≤ b) :
    u.Square v h (f.Γ.app a b fee) (g.Γ.app a b (r.fee fee)) :=
  r.comm _ _ fee

lemma square_nat
    {f : S.slot x ps ⟶ S.slot y qs}
    {g : (S.withN m).slot x ps ⟶ (S.withN m).slot y qs}
    (r : (u.txn h).NatRel (v.txn h) f g) (a) :
    u.Square v h ((Γmap f).app a) ((Γmap g).app a) :=
  r a

lemma square_step (k : S.Step ps a qs b)
    (l : (S.withN m).Step ps a qs b) (e : x = y) :
    u.Square v h (k.mail e) (l.mail e) := by
  subst y
  have r := Txn.rel_qslot_move (.id _)
    (((S.withN m).isPMat x).qslot v.lower).toIsWeak (S.isPMat x).conc_high
    u.upper ((S.red h x).natRel_π (u.descends h)) ((S.red h x).natRel_π (v.descends h))
    (k x).move (l x).move le_rfl
  exact u.square_sat v h r (add_sub_cancel ..).le

namespace Square

variable {u v h}
variable {f : S.sec x ps a ⟶ S.sec y qs b}
    {g : (S.withN m).sec x ps a ⟶ (S.withN m).sec y qs b}

@[reassoc]
lemma comm (r : u.Square v h f g) :
    (Obj.change (S.redOver h)).map f ≫ (v.iso h b).hom =
      (u.iso h a).hom ≫ g := r

lemma comp {w : S.Tie m z rs}
    {f' : S.sec y qs b ⟶ S.sec z rs c}
    {g' : (S.withN m).sec y qs b ⟶ (S.withN m).sec z rs c}
    (r : u.Square v h f g) (r' : v.Square w h f' g') :
    u.Square w h (f ≫ f') (g ≫ g') := by
  rw [Square,Functor.map_comp_assoc,r'.comm,r.comm_assoc]

lemma unique {g'}
    (r : u.Square v h f g) (r' : u.Square v h f g') : g = g' :=
  (cancel_epi _).mp (r.comm.symm.trans r'.comm)

lemma inv (r : u.Square v h f g) [IsIso f] [IsIso g] :
    v.Square u h (inv f) (inv g) := by
  rw [Square,Functor.map_inv,IsIso.inv_comp_eq,r.comm_assoc,IsIso.hom_inv_id,Category.comp_id]

end Square

end Tie
end Sense

namespace WX
variable {C : Context} {W : WX C} (s : W.Probe) (m : ℕ)

lemma Tray.Solid.tie {x : W.Tray} (hx : x.Solid) :
    s.sense.Tie m (x.w s.i) (s.cuts W.dial x.ps) :=
  ⟨hx.regSense s,hx.regSense (s.power m)⟩

namespace Box

variable {m} (h : m ≤ s.n)
    {x y : W.Box} (hx : x.Solid) (hy : y.Solid)

lemma tracksRed_iff_square (f g) :
    TracksRed s hx hy h f g ↔ (hx.tie s m).Square (hy.tie s m) h f g :=
  Iff.rfl

lemma tracksRed_mail (k : Towards s x y) (l : Towards (s.power m) x y)
    (e : x.w s.i = y.w s.i) :
    TracksRed s hx hy h (k.mail e) (l.mail e) :=
  (hx.tie s m).square_step (hy.tie s m) h k l e

end Box
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
