module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Usher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Skip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SendsTxn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Listen

/-!
# Passive enlargement

The drama is performed compatibly upon adding passive axes.
We check also the compatibility for operations coming from
related tower operations in the matrix categories.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Absolute Log

variable {I J : Type} {p : Nat.Primes}

structure Wider (R : Realization) (a : I ↪ J) (s : State p I) (t : State p J) : Prop where
  rim (i : I) : t.rim (a i) = s.rim i
  out {j : J} : j ∉ Set.range a → t.rim j = .base R p
  seam (i i' : I) : t.seam (a i) (a i') = s.seam i i'

theorem Wider.base (R : Realization) (p) (a : I ↪ J) :
    Wider R a (State.base R p I) (State.base R p J) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

variable {R : Realization} {s s' : State p I} {t t' : State p J}

abbrev widen (R : Realization) (p : Nat.Primes) (a : I ↪ J) : TMap (T I p) (T J p) :=
  Twist.inflateMap (ordinary (RefinedPole p) R.ref) a

namespace Wider

variable {a : I ↪ J} (k : Wider R a s t)
include k

theorem tw : widen R p a s.tw = t.tw := by
  rw [widen, Twist.inflateMap_apply, Twist.inflate_eq_iff]
  constructor
  · symm
    exact Twist.ext (funext fun i => congrArg Rim.pole (k.rim i))
      (SeamTuple.ext (funext fun i => funext (k.seam i)))
  · intro j hj
    by_contra g
    exact ((Twist.notMem_live ..).mpr ⟨by simp [k.out g],
      t.good j (by simp [k.out g])⟩) hj

theorem live (i : I) : t.Live (a i) ↔ s.Live i := by simp [State.Live, k.rim]

variable [Fintype I] [Fintype J]

theorem pins (q) : q ∈ t.box.pins ↔ q ∈ s.box.pins.map (widen R p a).cut := by
  have hp (i : I) :
      (widen R p a).cut (pin i (s.box.d i)) = pin (a i) (t.box.d (a i)) := by
    refine Subtype.ext ?_
    change (widen R p a).lin _ = _
    simp [widen, coe_pin, k.rim]
  simp only [Row.mem_pins, List.mem_map, State.mem_box_active]
  constructor
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,rfl⟩ : j ∈ Set.range a := by
      by_contra g; simp [State.Live, k.out g] at hj
    exact ⟨_, ⟨_, (k.live _).mp hj, rfl⟩, hp i⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨_,(k.live i).mpr hi,(hp i).symm⟩

end Wider

variable [R.World] {z : ℝ} {c : Nat.Primes} {n : ℕ}
variable [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Drama

variable (A : Drama R z c p n) {B : Block z I} {C : Block z J}
variable (a : I ↪ J) (h : B.Sub a C) (k : Wider R a s t) (k' : Wider R a s' t')

include k in
theorem descendsGrow :
    (A.program.grow a h).Descends s.box.pins t.box.pins := by
  exact Txn.descends _ (Twist.inflateMap_rays _ _ _) (A.program.isSheaf B).toIsWeak
    (A.program.isSheaf C).toIsWeak (A.program.shoulder B).high
    (A.booth_regular B s) (A.booth_regular C t) k.pins

/-- Slot comparison before measurement. -/
abbrev growScale :=
  ((A.program.grow a h).qslot (A.descendsGrow a h k)).appTo k.tw

abbrev flux (A : Drama R z c p n) (a : I ↪ J) (h : B.Sub a C) :=
  let _ := A.program
  (budget (((R.refining z c p).palettePlus n).mono h.subset)).hom

def passSeat : (A.cashier B).obj (A.booth B s) ≅ (A.cashier C).obj (A.booth C t) :=
  asIso (sendCash (flux A a h) (A.growScale a h k).hom)

/-- Passive compatibility. -/
def grow : A.obj B s ≅ A.obj C t :=
  ObjectProperty.isoMk _ ((A.seat B s).symm ≪≫ A.passSeat a h k ≪≫ A.seat C t)

@[reassoc]
theorem seat_grow :
    (A.seat B s).hom ≫ (A.grow a h k).hom.hom =
      sendCash (flux A a h) (A.growScale a h k).hom ≫ (A.seat C t).hom :=
  (A.seat B s).hom_inv_id_assoc _

theorem grow_square (f : A.booth B s ⟶ A.booth B s') (g : A.booth C t ⟶ A.booth C t')
    (e : (Obj.change _).map f ≫ (A.growScale a h k').hom = (A.growScale a h k).hom ≫ g)
    (i : A.obj B s ⟶ A.obj B s') (j : A.obj C t ⟶ A.obj C t')
    (hi : (A.seat B s).hom ≫ i.hom = (A.cashier B).map f ≫ (A.seat B s').hom)
    (hj : (A.seat C t).hom ≫ j.hom = (A.cashier C).map g ≫ (A.seat C t').hom) :
    i ≫ (A.grow a h k').hom = (A.grow a h k).hom ≫ j := by
  refine ObjectProperty.hom_ext _ <| (cancel_epi (A.seat B s).hom).mp ?_
  change _ ≫ i.hom ≫ (A.grow a h k').hom.hom = _ ≫ (A.grow a h k).hom.hom ≫ j.hom
  rw [← Category.assoc, hi, Category.assoc, seat_grow, seat_grow_assoc, hj]
  exact (sendCash_sq_assoc _ _ _ _ _ e _).trans (Category.assoc _ _ _)

@[reassoc]
theorem grow_naturality (hs : s ≤ s') (ht : t ≤ t') :
    A.arr B hs ≫ (A.grow a h k').hom = (A.grow a h k).hom ≫ A.arr C ht := by
  refine A.grow_square a h k k' _ _ ?_ _ _
    (A.seat_naturality B hs).symm (A.seat_naturality C ht).symm
  have fee : t'.tw - t.tw ≤ (widen R p a).lin (s'.tw - s.tw) := by
    rw [← TMap.sub_apply, k'.tw, k.tw]
  let τ := A.program.grow a h
  have r := Txn.rel_qslot_move (Twist.inflateMap_rays _ _ _)
    ((A.program.isSheaf C).qslot _).toIsWeak
    (A.program.shoulder B).high (A.booth_regular B s)
    (τ.natRel_π (A.descendsGrow a h k)) (τ.natRel_π (A.descendsGrow a h k'))
    (Folio.move (A.mat B) (State.folio_mono hs))
    (Folio.move (A.mat C) (State.folio_mono ht)) fee
  rw [Folio.restrict_eq, Folio.restrict_eq]
  exact Skip.square_iff.mp (r.comm_skip k.tw k'.tw _ _)

@[reassoc]
theorem grow_gamma
    {ps qs} {u : TowerEnd (A.mat B) ps} {v : TowerEnd (A.mat C) qs}
    (hT : (A.program.grow a h).TowerRel u v)
    (lu : QSlot.Live (A.mat B) ps s.box.pins)
    (lv : QSlot.Live (A.mat C) qs t.box.pins) :
    A.ush B s (TowerEnd.gamma _ lu _ u) ≫ (A.grow a h k).hom =
      (A.grow a h k).hom ≫ A.ush C t (TowerEnd.gamma _ lv _ v) := by
  refine A.grow_square a h k k _ _ ?_ _ _ (A.ush_hom ..) (A.ush_hom ..)
  have r := hT (A.booth_regular B s) (A.booth_regular C t) lu lv
    ((A.program.grow a h).natRel_π (A.descendsGrow a h k))
  exact Skip.square_iff.mp (r.comm_skip k.tw)

private theorem paid {d : T I p} {e : T J p} (hd : widen R p a d = e) :
    (Sh.Γpush (A.cashier B) (A.mat B)).hom.app d ≫ (pay (A.program.grow a h) hd).hom =
      sendCash (flux A a h) ((A.program.grow a h).appTo hd).hom ≫
        (Sh.Γpush (A.cashier C) (A.mat C)).hom.app e := by
  subst e
  rw [Txn.appTo_rfl]
  exact pay_step ..

set_option backward.isDefEq.respectTransparency false in
private theorem grow_drop :
    A.drop B s ≫ (A.grow a h k).hom.hom =
      (pay (A.program.grow a h) k.tw).hom ≫ A.drop C t := by
  let f := (Γmap (QSlot.π (A.mat B) s.box.pins)).app s.tw
  let g := (Γmap (QSlot.π (A.mat C) t.box.pins)).app t.tw
  let L := A.program.grow a h
  have sq := Skip.square_iff.mp ((L.natRel_π (A.descendsGrow a h k)).comm_skip k.tw)
  have ss := sendCash_sq (flux A a h) _ _ f g sq
  rw [← cancel_epi ((Sh.Γpush (A.cashier B) (A.mat B)).hom.app s.tw),
    ← seat_drop_assoc, seat_grow, ← Category.assoc, ss, Category.assoc, seat_drop,
    ← Category.assoc _ _ (A.drop C t), ← A.paid a h k.tw, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem grow_pass :
    (A.pass B).hom ≫ (A.grow a h (.base ..)).hom = (A.pass C).hom := by
  refine ObjectProperty.hom_ext _ ?_
  let k := Wider.base R p a
  change ((A.ticket B).hom ≫ A.drop B (.base R p I)) ≫ (A.grow a h k).hom.hom =
    (A.ticket C).hom ≫ A.drop C (.base R p J)
  rw [Category.assoc, grow_drop, ← Category.assoc]
  exact congrArg (fun u => u ≫ A.drop C (.base R p J)) <|
    meter_pay (A.program.grow a h) (A.program.grow_unit h) k.tw

end Drama

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
