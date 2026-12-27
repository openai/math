module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.RowSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldRows

/-!
# Rational excision

The node arrows at a fixed matched coefficient are scalar jumps.
They are monic, and the one-prime excision square
(global / global enlarged / disc / Laurent) is bicartesian.
This holds on stars of the common smaller global domain, hence on
formal faces and complexes.

`BinarySES f g u (-v)` means the sequence with first map (f, g),
second (u, −v), is short exact for any choice of biproduct.
Use `BinarySES.biprod` for Mathlib's.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits Common SharedCat

variable {C : P4.Context} {D : Sheet C}

namespace Route
variable {n m : Node} {X : Station n} {Y : Station m}
  {r : Route X Y}

lemma mono_faceMap (h : Mono (r.systemMap D)) : Mono (r.faceMap D) := by
  refine (NatTrans.mono_iff_mono_app _).mpr fun s => ?_
  refine (X.fold D).map_mono (Y.fold D) r.change.le (r.systemMap D) s (fun a _ => ?_)
  have := (NatTrans.mono_iff_mono_app _).mp h a
  exact inferInstanceAs <| Mono (Pro.const.map ((r.systemMap D).app a))

lemma mono_complexMap (h : Mono (r.faceMap D)) (J) :
    Mono (r.complexMap D J) :=
  inferInstanceAs <| Mono ((faceCochain (-1) J).map (r.faceMap D))

section
variable {n m m' k : Node} {X : Station n} {Y : Station m} {Y' : Station m'} {Z : Station k}

/-- Excision criterion, in terms of the square on each star
of the smallest domain. -/
lemma square
    (f : Route X Y) (g : Route X Y') (u : Route Y Z) (v : Route Y' Z)
    (h : ∀ a : Wheel C n, BinarySES ((f.systemMap D).app a) ((g.systemMap D).app a)
      ((u.systemMap D).app (a.up f.change.le)) (- (v.systemMap D).app (a.up g.change.le))) :
    BinarySES (f.faceMap D) (g.faceMap D) (u.faceMap D) (-v.faceMap D) :=
  (X.fold D).square (Z.fold D) (Y.fold D) (Y'.fold D) (X.regular D)
    (Y.subdivision D) (Y'.subdivision D)
    (f.systemMap D) (g.systemMap D) (u.systemMap D) (v.systemMap D) h

lemma square_complex
    (f : Route X Y) (g : Route X Y') (u : Route Y Z) (v : Route Y' Z)
    (h : BinarySES (f.faceMap D) (g.faceMap D) (u.faceMap D) (-v.faceMap D)) (J) :
    BinarySES (f.complexMap D J) (g.complexMap D J)
      (u.complexMap D J) (-v.complexMap D J) := by
  have := h.map (faceCochain (-1) J)
  rw [Functor.map_neg] at this
  exact this

end
end Route

namespace rational
variable {S S' : Finset Nat.Primes} {p : Nat.Primes}

section
variable (N : FRep (GalS ℚ S)) (v : Place ℚ)

lemma locRoute_systemMap (D : Sheet C) (a : Wheel C (.glob S)) :
    (((rational S).locRoute N v).systemMap D).app a =
      Node.jump (D.wide a.val N.ab) (Node.toLaur S v) := by
  refine (((rational S).locRoute_matched N v).systemMap_jump rfl rfl D a).trans ?_
  exact (congrArg _ ((D.V (a.up (Node.toLaur S v))).map_id N.ab)).trans (Category.comp_id _)

lemma mono_locRoute (D : Sheet C) :
    Mono (((rational S).locRoute N v).systemMap D) :=
  (NatTrans.mono_iff_mono_app _).mpr fun a => by
    rw [locRoute_systemMap]
    exact inferInstanceAs <| Mono (Node.jump (D.wide a.val N.ab) (Node.toLaur S v))

end

section
variable (h : S ⊆ S') (N : FRep (GalS ℚ S))

/-- Localisation over the enlarged S, typing the target as
the original local station (defeq). -/
abbrev enlargeLocRoute (v : Place ℚ) :
    Route ((rational S').M (N.res (GalS.transition ℚ h))) ((rational S).L N v) :=
  (rational S').locRoute _ v

lemma enlargeLocRoute_trans (v : Place ℚ) :
    (enlargeRoute h N).trans (enlargeLocRoute h N v) = (rational S).locRoute N v := rfl

lemma enlargeLocRoute_systemMap (v : Place ℚ) (D : Sheet C) (a : Wheel C (.glob S')) :
    ((enlargeLocRoute h N v).systemMap D).app a =
      Node.jump (D.wide a.val N.ab) (Node.toLaur S' v) :=
  locRoute_systemMap (N.res (GalS.transition ℚ h)) v D a


lemma enlargeRoute_systemMap (D : Sheet C) (a : Wheel C (.glob S)) :
    ((enlargeRoute h N).systemMap D).app a =
      Node.jump (D.wide a.val N.ab) (Node.enlarge h) := by
  refine ((enlargeRoute_matched h N).systemMap_jump rfl rfl D a).trans ?_
  exact (congrArg _ ((D.V (a.up (Node.enlarge h))).map_id N.ab)).trans (Category.comp_id _)

lemma mono_enlargeRoute (D : Sheet C) :
    Mono ((enlargeRoute h N).systemMap D) :=
  (NatTrans.mono_iff_mono_app _).mpr fun a => by
    rw [enlargeRoute_systemMap]
    exact inferInstanceAs <| Mono (Node.jump (D.wide a.val N.ab) (Node.enlarge h))

end

section
variable {T : Type} [Group T] [TopologicalSpace T] (r : Dial (discι p) T) (M : FRep T)

lemma discInfl_systemMap (D : Sheet C) (a : Wheel C (.disc p)) :
    ((discInfl r M).systemMap D).app a =
      Node.jump (D.wide a.val M.ab) (Node.incl p) := by
  refine ((discInfl_matched r M).systemMap_jump rfl rfl D a).trans ?_
  exact (congrArg _ ((D.V (a.up (Node.incl p))).map_id M.ab)).trans (Category.comp_id _)

lemma mono_discInfl (D : Sheet C) :
    Mono ((discInfl r M).systemMap D) :=
  (NatTrans.mono_iff_mono_app _).mpr fun a => by
    rw [discInfl_systemMap]
    exact inferInstanceAs <| Mono (Node.jump (D.wide a.val M.ab) (Node.incl p))

end

variable (h : p ∉ S) (N : FRep (GalS ℚ S))

lemma unramRoute_systemMap (D : Sheet C) (a : Wheel C (.glob S)) :
    ((unramRoute h N).systemMap D).app a =
      Node.jump (D.wide a.val N.ab) (Node.toDisc h) := by
  refine ((unramRoute_matched h N).systemMap_jump rfl rfl D a).trans ?_
  exact (congrArg _ ((D.V (a.up (Node.toDisc h))).map_id N.ab)).trans (Category.comp_id _)

lemma mono_unramRoute (D : Sheet C) :
    Mono ((unramRoute h N).systemMap D) :=
  (NatTrans.mono_iff_mono_app _).mpr fun a => by
    rw [unramRoute_systemMap]
    exact inferInstanceAs <| Mono (Node.jump (D.wide a.val N.ab) (Node.toDisc h))


lemma unramInfl_systemMap (D : Sheet C) (a : Wheel C (.disc p)) :
    ((unramInfl h N).systemMap D).app a =
      Node.jump (D.wide a.val N.ab) (Node.incl p) := by
  refine ((unramInfl_matched h N).systemMap_jump rfl rfl D a).trans ?_
  exact (congrArg _ ((D.V (a.up (Node.incl p))).map_id N.ab)).trans (Category.comp_id _)

lemma mono_unramInfl (D : Sheet C) :
    Mono ((unramInfl h N).systemMap D) :=
  (NatTrans.mono_iff_mono_app _).mpr fun a => by
    rw [unramInfl_systemMap]
    exact inferInstanceAs <| Mono (Node.jump (D.wide a.val N.ab) (Node.incl p))


local notation "hp" => Finset.subset_insert p S
local notation "vp" => Place.finite (ratPlace p)
local notation "f" => enlargeRoute hp N
local notation "g" => unramRoute h N
local notation "u" => enlargeLocRoute hp N vp
local notation "v" => unramInfl h N

lemma excision_routes : (f).trans u = (g).trans v :=
  (enlargeLocRoute_trans ..).trans (unram_trans h N).symm

variable (D : Sheet C)

lemma excision_system (a : Wheel C (.glob S)) :
    BinarySES (((f).systemMap D).app a) (((g).systemMap D).app a)
      (((u).systemMap D).app (a.up (Node.enlarge hp)))
      (-((v).systemMap D).app (a.up (Node.toDisc h))) := by
  rw [enlargeRoute_systemMap, unramRoute_systemMap, enlargeLocRoute_systemMap, unramInfl_systemMap]
  exact BinarySES.iff.mpr (D.excision a.val h N.ab)

lemma excision_face :
    BinarySES ((f).faceMap D) ((g).faceMap D) ((u).faceMap D) (-(v).faceMap D) :=
  Route.square f g u v (excision_system h N D)

lemma excision_complex (J) :
    BinarySES ((f).complexMap D J) ((g).complexMap D J)
      ((u).complexMap D J) (-(v).complexMap D J) :=
  Route.square_complex f g u v (excision_face h N D) J

end rational
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
