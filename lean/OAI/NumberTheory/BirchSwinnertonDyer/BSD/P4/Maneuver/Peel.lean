module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Bridge

/-!
# Two-way exteriority of tuples

With the second branch fixed, exteriority on primitive cells implies
the same for tuples along first branch (via Bridges). The peel lemmas
now vary second branch: exteriority of *maps* on the second branch
may be propagated through taking such tuples.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake
open scoped Cut ZeroObject

noncomputable section

namespace BSD.P4.Maneuver

variable {ι T A B C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* A] [Abelian A] [Category* B] [Abelian B]
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  {S : Scene ι T} {I J : Finset ι} {R : List (Edge ι)}

namespace Split.Expo

variable {p : Split T A B C D}

section

variable {X X' : T ⥤ A} {Y Y' : T ⥤ B} {Z Z' : T ⥤ C}
  (e : p.Expo X Y Z) (d : p.Expo X' Y' Z')
  (f : X ⟶ X') (g : Y ⟶ Y')

@[reassoc]
private lemma inverse_naturality {s t} (h : s ≤ t) :
    p.H.map (Z.map (homOfLE (p.c.monotone' h))) ≫ (e.app t).inv =
      (e.app s).inv ≫
        p.F.map (X.map (homOfLE (p.a.monotone' h))) (Y.map (homOfLE (p.b.monotone' h))) := by
  erw [Iso.comp_inv_eq, Category.assoc, e.naturality h, Iso.inv_hom_id_assoc]

/-- External product of maps, viewed on the joint branch. -/
def arc : p.Q.u.obj Z ⟶ p.Q.u.obj Z' where
  app t := (e.app t).inv ≫ p.F.map (f.app _) (g.app _) ≫ (d.app t).hom
  naturality s t h := by
    erw [Q_move, Q_move, inverse_naturality_assoc _ h.le, Category.assoc, Category.assoc,
      ← d.naturality h.le, BiAdd.comp_map_assoc, BiAdd.comp_map_assoc, f.naturality, g.naturality]

@[reassoc]
lemma arc_arc {X'' Y'' Z''} (k : p.Expo X'' Y'' Z'') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    e.arc d f g ≫ d.arc k f' g' = e.arc k (f ≫ f') (g ≫ g') := by
  ext
  simp [arc, BiAdd.map_comp]

variable {e d f g}

lemma square_iff {h : Z ⟶ Z'} : e.Square d f g h ↔ e.arc d f g = p.Q.u.map h := by
  constructor
  · intro k
    ext t
    exact (e.app t).inv_comp_eq.mpr (k t)
  · intro k t
    exact (e.app t).inv_comp_eq.mp (NatTrans.congr_app k t)

@[reassoc]
lemma Square.arc {h : Z ⟶ Z'} (k : e.Square d f g h) :
    e.arc d f g = p.Q.u.map h := square_iff.mp k

end

section

variable {X X' : T ⥤ A} {Y Y' : T ⥤ B} {Z Z' W W' : T ⥤ C}
  {e : p.Expo X Y Z} {e' : p.Expo X' Y Z'} {d : p.Expo X Y' W} {d' : p.Expo X' Y' W'}
  {f : X ⟶ X'} {g : Y ⟶ Y'} {u : Z ⟶ W} {v : Z' ⟶ W'} {h : Z ⟶ Z'} {k : W ⟶ W'}
  (l : e.Square d (𝟙 _) g u) (r : e'.Square d' (𝟙 _) g v) (sq : u ≫ k = h ≫ v)
include l r

lemma walk (f : X ⟶ X') :
    p.Q.u.map u ≫ d.arc d' f (𝟙 _) = e.arc e' f (𝟙 _) ≫ p.Q.u.map v := by
  rw [← l.arc, ← r.arc, arc_arc, arc_arc]
  simp

include sq

lemma walk_after (c : d.Leg d' f k) :
    e.arc e' f (𝟙 _) ≫ p.Q.u.map v = p.Q.u.map h ≫ p.Q.u.map v := by
  rw [← walk l r, c.arc, ← Functor.map_comp, sq, Functor.map_comp]

lemma walk_before (c : e.Leg e' f h) :
    p.Q.u.map u ≫ d.arc d' f (𝟙 _) = p.Q.u.map u ≫ p.Q.u.map k := by
  rw [walk l r, c.arc, ← Functor.map_comp, ← sq, Functor.map_comp]

end

section

variable {X X' : Bundle S A} {Y Y' : Bundle S B} {Z Z' W W' : Bundle S C}
  {e : p.Exb X Y Z} {e' : p.Exb X' Y Z'} {d : p.Exb X Y' W} {d' : p.Exb X' Y' W'}
  {g : Y.obj ⟶ Y'.obj}

/-- Move of spectator stays exterior on slots. -/
lemma Square.moved {u : On [] Z W} (l : e.Square d (𝟙 _) g u.hom)
    (n : p.V.Calm Y.obj) (n' : p.V.Calm Y'.obj) (a : p.ActiveSlot S R) :
    (e.slot n a).Square (d.slot n' a) (𝟙 _) g (u.ar R .nil) := by
  rw [square_iff, ← cancel_epi (p.Q.u.map (Z.π R)), ← Functor.map_comp, u.π_ar,
    (e.π_slot n a).arc.symm, Functor.map_comp, ← l.arc, (d.π_slot n' a).arc.symm, arc_arc, arc_arc]
  simp

variable {f : On R X X'} {u : On [] Z W} {v : On [] Z' W'} {h : On R Z Z'} {k : On R W W'}
  (l : e.Square d (𝟙 _) g u.hom) (r : e'.Square d' (𝟙 _) g v.hom)
  (sq : u.ar R .nil ≫ k.ar R .refl = h.ar R .refl ≫ v.ar R .nil)
include l r sq


lemma after {n : p.V.Calm Y.obj} (n' : p.V.Calm Y'.obj) {a : p.ActiveSlot S R}
    (c : d.Keeps d' f k) :
    (e.slot n a).arc (e'.slot n a) (f.ar R .refl) (𝟙 _) ≫ p.Q.u.map (v.ar R .nil) =
      p.Q.u.map (h.ar R .refl) ≫ p.Q.u.map (v.ar R .nil) :=
  walk_after (l.moved n n' a) (r.moved n n' a) sq ((keeps_iff _ _ n' a ..).mp c)

lemma before (n : p.V.Calm Y.obj) {n' : p.V.Calm Y'.obj} {a : p.ActiveSlot S R}
    (c : e.Keeps e' f h) :
    p.Q.u.map (u.ar R .nil) ≫ (d.slot n' a).arc (d'.slot n' a) (f.ar R .refl) (𝟙 _) =
      p.Q.u.map (u.ar R .nil) ≫ p.Q.u.map (k.ar R .refl) :=
  walk_before (l.moved n n' a) (r.moved n n' a) sq ((keeps_iff _ _ n a ..).mp c)

omit l r sq in
lemma keeps
    (H : ∀ (n : p.V.Calm Y.obj) (a : p.ActiveSlot S R),
      (e.slot n a).arc (e'.slot n a) (f.ar R .refl) (𝟙 _) = p.Q.u.map (h.ar R .refl)) :
    e.Keeps e' f h :=
  fun n a => (keeps_iff _ _ n a ..).mpr (square_iff.mpr (H n a)) n a

end
end Split.Expo

variable [LinearOrder ι]


def Temper.CalmPos (u : Temper A) (X : PosSys S A I) : Prop :=
  ∀ ⦃i⦄ (hi : i ∈ I), u.Calm (X.v hi).obj

lemma Temper.CalmPos.tuple {u : Temper A} {X : PosSys S A I} (n : u.CalmPos X) :
    u.Calm X.tuple.obj :=
  fun t => X.filtered _ t (fun _ => u.null) u.middle (fun _ hi => n hi _)

lemma Temper.CalmPos.sub {u : Temper A} {X : PosSys S A I} (n : u.CalmPos X) (s : J ⊆ I) :
    u.CalmPos (X.sub s) :=
  fun _ hi => n (s hi)

namespace Split

/-- Exteriority of a positive system, keeping the second branch fixed. -/
structure Plus (p : Split T A B C D) (X : PosSys S A I) (Y : Bundle S B)
    (Z : PosSys S C I) where
  active : p.ActiveOn S I
  calm : p.V.Calm Y.obj
  v {i} (hi : i ∈ I) : p.Exb (X.v hi) Y (Z.v hi)
  edge {i j} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) :
    (v hi).Keeps (v hj) (X.t hi hj lt) (Z.t hi hj lt)

namespace Plus

variable {p : Split T A B C D} {X : PosSys S A I} {Y Y' : Bundle S B}
  {Z Z' : PosSys S C I} (b : p.Plus X Y Z) (c : p.Plus X Y' Z')

abbrev bridge : PosSys.Bridge (p.P b.calm) p.Q X Z where
  left := p.rigidP b.calm b.active
  right := p.rigidQ b.active
  v hi := (b.v hi).coinc b.calm
  edge hi hj lt := b.edge hi hj lt b.calm (b.active.slot hi hj lt)

abbrev ofBridge (a : p.ActiveOn S I) {n : p.V.Calm Y.obj}
    (k : PosSys.Bridge (p.P n) p.Q X Z) : p.Plus X Y Z where
  active := a
  calm := n
  v hi := Expo.ofCoinc (k.v hi)
  edge hi hj lt := fun _ _ => k.edge hi hj lt

def tuple : p.Exb X.tuple Y Z.tuple :=
  Expo.ofCoinc b.bridge.tuple

lemma leg {i} (hi : i ∈ I) :
    b.tuple.Leg (b.v hi) (X.leg hi).hom (Z.leg hi).hom :=
  (Expo.leg_iff _ _ b.calm).mpr (b.bridge.leg hi)

abbrev sub (s : J ⊆ I) : p.Plus (X.sub s) Y (Z.sub s) where
  active := b.active.sub s
  calm := b.calm
  v hi := b.v (s hi)
  edge hi hj := b.edge (s hi) (s hj)

lemma res (s : J ⊆ I) :
    b.tuple.Leg (b.sub s).tuple (X.res s).hom (Z.res s).hom :=
  (Expo.leg_iff _ _ b.calm).mpr (b.bridge.res s)

/-- Carry exteriority for transports on the other branch. -/
lemma peel (out : Outside I R) (n : p.U.CalmPos X)
    (g : On R Y Y') (h : PosSys.Hom R Z Z')
    (k : ∀ ⦃i⦄ (hi : i ∈ I), (b.v hi).flip.Keeps (c.v hi).flip g (h.v hi)) :
    b.tuple.flip.Keeps c.tuple.flip g (h.map out) := by
  apply Expo.keeps
  intro _ _
  apply Z'.pull_slot_ext b.bridge.right out
  intro i hi
  exact Expo.after (b.leg hi).flip (c.leg hi).flip (h.map_leg out .refl hi).symm (n hi) (k hi)

/-- Carry exteriority for global maps on the other branch. -/
lemma peel_leg (g : Y.obj ⟶ Y'.obj) (h : PosSys.Hom [] Z Z')
    (k : ∀ ⦃i⦄ (hi : i ∈ I), (b.v hi).flip.Leg (c.v hi).flip g (h.v hi).hom) :
    b.tuple.flip.Leg c.tuple.flip g (h.map .nil).hom := by
  apply Expo.square_iff.mpr
  apply Z'.pull_ext b.bridge.right
  intro i hi
  exact Expo.walk_after (b.leg hi).flip (c.leg hi).flip (h.map_leg_hom hi).symm (k hi)

end Plus
end Split


def Temper.CalmNeg (u : Temper A) (X : NegSys S A I) : Prop :=
  ∀ ⦃i⦄ (hi : i ∈ I), u.Calm (X.v hi).obj

lemma Temper.CalmNeg.tuple {u : Temper A} {X : NegSys S A I} (n : u.CalmNeg X) :
    u.Calm X.tuple.obj :=
  fun t => X.filtered _ t (fun _ => u.null) u.middle (fun _ hi => n hi _)

lemma Temper.CalmNeg.sub {u : Temper A} {X : NegSys S A I} (n : u.CalmNeg X) (s : J ⊆ I) :
    u.CalmNeg (X.sub s) :=
  fun _ hi => n (s hi)

namespace Split

/-- Exteriority of a negative system, keeping the second branch fixed. -/
structure Minus (p : Split T A B C D) (X : NegSys S A I) (Y : Bundle S B)
    (Z : NegSys S C I) where
  active : p.ActiveOn S I
  calm : p.V.Calm Y.obj
  v {i} (hi : i ∈ I) : p.Exb (X.v hi) Y (Z.v hi)
  edge {i j} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) :
    (v hj).Keeps (v hi) (X.t hi hj lt) (Z.t hi hj lt)

namespace Minus

variable {p : Split T A B C D} {X : NegSys S A I} {Y Y' : Bundle S B}
  {Z Z' : NegSys S C I} (b : p.Minus X Y Z) (c : p.Minus X Y' Z')

abbrev bridge : NegSys.Bridge (p.P b.calm) p.Q X Z where
  left := p.rigidP b.calm b.active
  right := p.rigidQ b.active
  v hi := (b.v hi).coinc b.calm
  edge hi hj lt := b.edge hi hj lt b.calm (b.active.slot hi hj lt)

abbrev ofBridge (a : p.ActiveOn S I) {n : p.V.Calm Y.obj}
    (k : NegSys.Bridge (p.P n) p.Q X Z) : p.Minus X Y Z where
  active := a
  calm := n
  v hi := Expo.ofCoinc (k.v hi)
  edge hi hj lt := fun _ _ => k.edge hi hj lt

def tuple : p.Exb X.tuple Y Z.tuple :=
  Expo.ofCoinc b.bridge.tuple

lemma leg {i} (hi : i ∈ I) :
    (b.v hi).Leg b.tuple (X.leg hi).hom (Z.leg hi).hom :=
  (Expo.leg_iff _ _ b.calm).mpr (b.bridge.leg hi)

abbrev sub (s : J ⊆ I) : p.Minus (X.sub s) Y (Z.sub s) where
  active := b.active.sub s
  calm := b.calm
  v hi := b.v (s hi)
  edge hi hj := b.edge (s hi) (s hj)

lemma res (s : J ⊆ I) :
    (b.sub s).tuple.Leg b.tuple (X.res s).hom (Z.res s).hom :=
  (Expo.leg_iff _ _ b.calm).mpr (b.bridge.res s)

/-- Carry exteriority for transports on the other branch. -/
lemma peel (out : Outside I R) (n : p.U.CalmNeg X)
    (g : On R Y Y') (h : NegSys.Hom R Z Z')
    (k : ∀ ⦃i⦄ (hi : i ∈ I), (b.v hi).flip.Keeps (c.v hi).flip g (h.v hi)) :
    b.tuple.flip.Keeps c.tuple.flip g (h.map out) := by
  apply Expo.keeps
  intro _ _
  apply Z.pull_slot_ext b.bridge.right out (.slot b.bridge.right out _)
  intro i hi
  exact Expo.before (b.leg hi).flip (c.leg hi).flip (h.map_leg out .refl hi) (n hi) (k hi)

/-- Carry exteriority for global maps on the other branch. -/
lemma peel_leg (g : Y.obj ⟶ Y'.obj) (h : NegSys.Hom [] Z Z')
    (k : ∀ ⦃i⦄ (hi : i ∈ I), (b.v hi).flip.Leg (c.v hi).flip g (h.v hi).hom) :
    b.tuple.flip.Leg c.tuple.flip g (h.map .nil).hom := by
  apply Expo.square_iff.mpr
  apply Z.pull_ext b.bridge.right (.pull b.bridge.right _)
  intro i hi
  exact Expo.walk_before (b.leg hi).flip (c.leg hi).flip (h.map_leg_hom hi) (k hi)

end Minus
end Split

end BSD.P4.Maneuver

end
end OAI.NumberTheory.BirchSwinnertonDyer
