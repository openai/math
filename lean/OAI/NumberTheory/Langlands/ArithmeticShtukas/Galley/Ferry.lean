module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.GateOps
public import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Ferry

A common stock and two TFun wire charts. A ferry from a wire in one
chart to a wire in the other is an active isomorphism free of support.
Ferries tensor, and their comparison action on arrows respects tensor,
by centrality.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open scoped Ac

variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B] {S : Store}
variable (W : Stock K S) (a : TFun A K) (b : TFun B K)

structure Ferry (X : A) (X' : B) where
  bridge : IsoA (W.F (a X)) (W.F (b X'))
  free : W.stored.Supports ⊥ bridge.hom

namespace Ferry

@[instance_reducible] def unit : Ferry W a b (tUnit A) (tUnit B) where
  bridge := W.F.iso (a.unit.symm.trans b.unit)
  free := W.stored.supports_passive _ _

variable {W a b} {X Y Z : A} {X' Y' Z' : B}
variable (x : Ferry W a b X X') (y : Ferry W a b Y Y') (z : Ferry W a b Z Z')

@[ext] theorem ext {x y : Ferry W a b X X'} (h : x.bridge.hom = y.bridge.hom) : x = y := by
  cases x; cases y; congr; exact IsoA.ext h

abbrev hom := x.bridge.hom

@[instance_reducible] def zip : Ferry W a b (X ⊗ₒ Y) (X' ⊗ₒ Y') where
  bridge := (W.F.iso (a.mul X Y)).symm.trans
    ((W.A.mapIso x.bridge y.bridge).trans (W.F.iso (b.mul X' Y')))
  free := (W.stored.supports_passive _ _).seq
    (((x.free.wr _).seq (y.free.wl _)).seq (W.stored.supports_passive _ _))

theorem hom_zip :
    W.F.map (a.mul X Y).hom ≫ₐ (x.zip y).hom =
      W.A.map x.hom y.hom ≫ₐ W.F.map (b.mul X' Y').hom := by
  exact IsoA.hom_inv_seq (W.F.iso (a.mul X Y)) _

def ride (f : (W.pull a).arr X Y) : (W.pull b).arr X' Y' :=
  x.bridge.inv ≫ₐ f ≫ₐ y.hom

theorem hom_ride (f : (W.pull a).arr X Y) : x.hom ≫ₐ x.ride y f = f ≫ₐ y.hom := by
  exact x.bridge.hom_inv_seq _

theorem ride_aid : x.ride x (aid _) = aid _ := by
  unfold ride; erw [Mor.aid_seq]; exact x.bridge.inv_hom

theorem ride_seq (f : (W.pull a).arr X Y) (g : (W.pull a).arr Y Z) :
    x.ride z (f ≫ₐ g) = x.ride y f ≫ₐ y.ride z g := by
  apply x.bridge.hom_isIso.cancel_left.mp
  erw [hom_ride, raₐ% hom_ride, hom_ride, Mor.seq_assoc]

theorem ride_add (f g : (W.pull a).arr X Y) :
    x.ride y (f + g) = x.ride y f + x.ride y g := by
  unfold ride; rw [Mor.add_seq, Mor.seq_add]

theorem ride_move (m : S.Move) (f : (W.pull a).arr X Y) :
    x.ride y ((W.pull a).stored.move m f) = (W.pull b).stored.move m (x.ride y f) := by
  have h : S.Agree ⊥ m 1 := fun r hr => by rw [bot_unique hr]; simp
  unfold ride; rw [W.pull_move, W.pull_move, Stored.move_seq, Stored.move_seq,
    x.free.inv.fix h, y.free.fix h]

theorem pull_map (W : Stock K S) (a : TFun A K) {X Y U V : A}
    (f : (W.pull a).arr X Y) (g : (W.pull a).arr U V) :
    W.A.map f g ≫ₐ W.F.map (a.mul Y V).hom =
      W.F.map (a.mul X U).hom ≫ₐ (W.pull a).A.map f g := by
  unfold Active.map
  rw [Mor.seq_assoc, W.pull_wl, raₐ% W.pull_wr]

theorem ride_map {U V : A} {U' V' : B} (u : Ferry W a b U U') (v : Ferry W a b V V')
    (f : (W.pull a).arr X Y) (g : (W.pull a).arr U V) :
    (x.zip u).ride (y.zip v) ((W.pull a).A.map f g) =
      (W.pull b).A.map (x.ride y f) (u.ride v g) := by
  apply (x.zip u).bridge.hom_isIso.cancel_left.mp
  apply (W.F.map_isIso (a.mul X U).hom_isIso).cancel_left.mp
  erw [hom_ride, ← raₐ% pull_map, raₐ% hom_zip, hom_zip, ← pull_map,
    ← raₐ% Active.map_seq _ _ _ _ _ (y.free.commute_all g),
    ← raₐ% Active.map_seq _ _ _ _ _ (u.free.commute_all _).symm, hom_ride, hom_ride]

theorem ride_wr (f : (W.pull a).arr X Y) :
    (x.zip z).ride (y.zip z) ((W.pull a).A.wr f Z) =
      (W.pull b).A.wr (x.ride y f) Z' := by
  rw [← Active.map_aid, ride_map, ride_aid, Active.map_aid]

theorem ride_wl (f : (W.pull a).arr X Y) :
    (z.zip x).ride (z.zip y) ((W.pull a).A.wl Z f) =
      (W.pull b).A.wl Z' (x.ride y f) := by
  rw [← Active.aid_map, ride_map, ride_aid, Active.aid_map]

theorem support (f : (W.pull a).arr X Y) (r : S.Region)
    (h : (W.pull a).stored.Supports r f) :
    (W.pull b).stored.Supports r (x.ride y f) :=
  fun _ _ k => by rw [← ride_move, ← ride_move, h k]

@[instance_reducible] def ratio (t : Ferry W a b X Y') :
    IsoA ((W.pull b).F X') ((W.pull b).F Y') :=
  x.bridge.symm.trans t.bridge

theorem ratio_hom (t : Ferry W a b X Y') : (x.ratio t).hom = x.ride t (aid _) := by
  unfold ride
  erw [Mor.aid_seq]; rfl

theorem free_ratio (t : Ferry W a b X Y') :
    (W.pull b).stored.Supports ⊥ (x.ratio t).hom := by
  rw [ratio_hom]; exact support _ _ _ _ (Stored.supports_aid ..)

end Ferry

namespace Ferry

open SSP

variable {W b}
variable {T : Store} {U : Stock A T} (g : Gate U W) {X Y Z : A} {X' Y' Z' : B}
variable (x : Ferry W g.j b X X') (y : Ferry W g.j b Y Y') (z : Ferry W g.j b Z Z')

def haul (f : U.arr X Y) : (W.pull b).arr X' Y' := x.ride y (g.map f)

theorem haul_aid : x.haul g x (aid _) = aid _ := by
  unfold haul; erw [g.map_aid, ride_aid]

theorem haul_ratio (t : Ferry W g.j b X Y') : x.haul g t (aid _) = (x.ratio t).hom := by
  unfold haul; erw [g.map_aid, ratio_hom]; rfl

theorem haul_add (f h : U.arr X Y) : x.haul g y (f + h) = x.haul g y f + x.haul g y h := by
  unfold haul; erw [g.map_add, ride_add]

theorem haul_seq (f : U.arr X Y) (h : U.arr Y Z) :
    x.haul g z (f ≫ₐ h) = x.haul g y f ≫ₐ y.haul g z h := by
  unfold haul; erw [g.map_seq, ride_seq]

theorem haul_wr (f : U.arr X Y) :
    (x.zip z).haul g (y.zip z) (U.A.wr f Z) = (W.pull b).A.wr (x.haul g y f) Z' := by
  unfold haul Gate.map; rw [g.fuse.map_wr, ride_wr]

theorem haul_wl (f : U.arr X Y) :
    (z.zip x).haul g (z.zip y) (U.A.wl Z f) = (W.pull b).A.wl Z' (x.haul g y f) := by
  unfold haul Gate.map; rw [g.fuse.map_wl, ride_wl]

theorem haul_move {m n} (p : g.Moves m n) (f : U.arr X Y) :
    x.haul g y (U.stored.move m f) =
      (W.pull b).stored.move n (x.haul g y f) := by
  unfold haul; erw [← p, ← W.pull_move g.j, ride_move]

theorem haul_unit (f : Shelf U) :
    (Gate.pull W b).send ((unit W g.j b).haul g (.unit ..) f) = g.send f := by
  let v := unit W g.j b
  apply (W.F.map_isIso b.unit.hom_isIso).cancel_right.mp
  have h : W.F.map b.unit.hom = W.F.map g.j.unit.hom ≫ₐ v.hom := by
    change _ = _ ≫ₐ W.F.map (g.j.unit.inv ≫ₐ b.unit.hom)
    rw [← AF.map_seq, IsoA.hom_inv_seq]
  erw [Gate.send_unit (Gate.pull W b), h, Mor.seq_assoc, ← Mor.seq_assoc (g.send f), g.send_unit,
    Mor.seq_assoc]
  exact congrArg _ (v.hom_ride v _)

end Ferry

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
