module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.LedgerTensor
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Braid
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Nullity

/-!
# Wire action on ledgers

This includes compatibility with the tensor structure:
covariance of cylinders, transport along casts, and swapping.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ledger

variable [Cell.ExactTheory]

def map (f : Ribbon X Y) (x : Ledger X) : Ledger Y :=
  mk fun a => Chip.map (f a) (x a)

def comap (f : Ribbon X Y) (y : Ledger Y) : Ledger X :=
  mk fun a => Chip.comap (f a) (y a)

lemma map_apply (f : Ribbon X Y) (x : Ledger X) (a) :
    map f x a = Chip.map (f a) (x a) := rfl

lemma gc (f : Ribbon X Y) : GaloisConnection (map f) (comap f) :=
  fun _ _ => forall_congr' fun a => Chip.gc (f a) _ _

lemma map_unit (x : Ledger X) : map (.unit X) x = x :=
  ext fun _ => Chip.map_one _

lemma map_comp (g : Ribbon Y Z) (f : Ribbon X Y) (x : Ledger X) :
    map (g.comp f) x = map g (map f x) :=
  ext fun _ => Chip.map_mul ..

lemma map_zero (x : Ledger X) : map (0 : Ribbon X Y) x = ⊥ :=
  ext fun _ => Chip.map_zero _

lemma map_sub_le (f g : Ribbon X Y) (x : Ledger X) :
    map (f - g) x ≤ map f x ⊔ map g x :=
  fun _ => Chip.map_sub_le _ _ _

lemma rank_nullity (f : Ribbon X Y) (x : Ledger X) (y : Ledger Y) :
    len x - len (x ⊓ comap f y) = len (map f x) - len (map f x ⊓ y) :=
  ((tally_len _).sub (tally_len _)).same ((tally_len _).sub (tally_len _))
    (fun _ => Chip.rank_nullity ..)

lemma Clean.map {x : Ledger X} (h : x.Clean) (f : Ribbon X Y) :
    (map f x).Clean :=
  fun _ => (h _).map _

lemma cast_map (h : X = Y) {x : Ledger X} {y : Ledger Y}
    (e : ∀ a, Tile.perm (Shape.castSlot h a) (x.tiles a) = y.tiles a) :
    map (.cast h) x = y :=
  tiles_injective <| funext fun a => (Chip.tile_fwd ..).trans (e a)

lemma right_one (x : Ledger X) : map (.cast (mul_one X)) (right x 1) = x :=
  cast_map _ (made_right x 1).right_unit

lemma right_mul (x : Ledger X) (Y Z : Shape c) :
    map (.cast (mul_assoc X Y Z)) (right (right x Y) Z) = right x (Y*Z) :=
  cast_map _ <| Tiling.assoc (made_right x Y) Tiling.zero
    (made_right (right x Y) Z) (made_right x (Y*Z))

lemma Packed.map {X' Y' : Shape c} {s : Bin X Y} {x : Ledger (X*Y)}
    (p : Packed s x) (f : Ribbon X X') (g : Ribbon Y Y') :
    Packed (fun a b d h =>
        Chip.map (Wire.tensor (c.g.zip h) (f a) (g b)) (s a b d h))
      (Ledger.map (f.tensor g) x) :=
  fun _ _ _ h => Chip.Part.map (p h) (X'.cat_inj Y' h) (f.sec g h)

lemma right_map (f : Ribbon X Y) (x : Ledger X) (Z : Shape c) :
    right (map f x) Z = map (f.tensor (.unit Z)) (right x Z) :=
  (packed_right _ Z).same ((packed_right x Z).map f (.unit Z))
    (fun _ _ _ _ => Chip.right_map ..)

lemma passive (x : Ledger X) (g : Ribbon Y Z) :
    map (.tensor (.unit X) g) (right x Y) ≤ right x Z :=
  ((packed_right x Y).map (.unit X) g).le (packed_right x Z)
    (fun _ _ _ _ => Chip.passive _ _ _)

open Grading in
lemma swap (x : Ledger X) (Y : Shape c) :
    map (.braid X Y) (right x Y) = left Y x := by
  refine Packed.unique ?_ (packed_left Y x)
  intro a b d h
  have e : Chip.map (Ribbon.crossing X Y (rev h))
      (Chip.right (c.g.zip (rev h)) (Y.Slot a) (x b)) =
      Chip.left (c.g.zip h) (Y.Slot a) (x b) := Chip.swap ..
  dsimp only
  rw [← e]
  exact Chip.Part.map (packed_right x Y (rev h)) (Y.cat_inj X h)
    (Ribbon.braid_sec X Y (rev h))

end Ledger
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
