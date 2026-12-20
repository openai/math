module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Ledger
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.ChipTensor

/-!
# Cylinders on shape cuts

Make cylinders by assembling component cylinders. By double
tallying, the resulting lattices with palette reference degree
satisfy the rectangle and grid formulas. Note we multiply both
slot counts and grading weights.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

namespace Ledger

abbrev Bin (X Y : Shape c) :=
  ∀ a b d : c.g.G, a*b=d → Chip c.S (c.g.R d) (X.Slot a × Y.Slot b)

def Packed (f : Bin X Y) (x : Ledger (X*Y)) :=
  ∀ ⦃a b d⦄ (h : a*b=d), Chip.Part (X.cat Y h) (f a b d h) (x d)

namespace Packed
variable {f g : Bin X Y} {x y : Ledger (X*Y)}

lemma unique (p : Packed f x) (q : Packed f y) : x = y := by
  apply Ledger.ext
  intro d
  apply Chip.test_eq
  intro k
  obtain ⟨a,b,h,i,j,rfl⟩ := X.cat_cover Y k
  exact ⟨_,_,_,f a b d h,⟨(i,j),rfl⟩,p h,q h⟩

lemma le (p : Packed f x) (q : Packed g y) (l : ∀ a b d h, f a b d h ≤ g a b d h) :
    x ≤ y := by
  intro d
  apply Chip.test
  intro k
  obtain ⟨a,b,h,i,j,rfl⟩ := X.cat_cover Y k
  exact ⟨_,_,_,_,_,⟨(i,j),rfl⟩,p h,q h,l a b d h⟩

lemma same (p : Packed f x) (q : Packed g y) (e : ∀ a b d h, f a b d h = g a b d h) :
    x = y := by
  obtain rfl : f = g := by funext a b d h; exact e a b d h
  exact p.unique q

lemma top : Packed (X := X) (Y := Y) (fun _ _ _ _ => ⊤) ⊤ :=
  fun _ _ _ h => Tile.part_flat _ (X.cat_inj Y h) _

lemma inf (p : Packed f x) (q : Packed g y) :
    Packed (fun a b d h => f a b d h ⊓ g a b d h) (x ⊓ y) :=
  fun _ _ _ h => Chip.Part.inf (p h) (q h)

lemma sup (p : Packed f x) (q : Packed g y) :
    Packed (fun a b d h => f a b d h ⊔ g a b d h) (x ⊔ y) :=
  fun _ _ _ h => Chip.Part.sup (p h) (q h)

lemma reg (p : Packed f x) (k : ∀ a b d h, (f a b d h).Reg) : x.Reg :=
  fun d => (Chip.reg_pack (X.divides Y d) (fun i => f _ _ _ i.2) _ (fun i => p i.2)).mpr
    (fun i => k _ _ _ i.2)

lemma tally_len (p : Packed f x) :
    Tally (Tally.double c) (fun i => (f i.1 i.2 _ rfl).mass) (len x) := by
  refine (Ledger.tally_len x).expand X Y _ (fun _ _ => Chip.mass_empty _) ?_
  intro d
  rw [Chip.mass_pack (X.divides Y d) (fun i => f _ _ _ i.2) _ (fun i => p i.2)]
  exact finsum_congr (by rintro ⟨i,rfl⟩; rfl)

lemma tally_deg (p : Packed f x) (rx : x.Reg) (u : Palette X) (v : Palette Y) :
    Tally (Tally.double c)
      (fun i => Chip.deg (Dye.tensor (c.g.zip rfl) (u i.1) (v i.2)) (f i.1 i.2 _ rfl))
      (deg (Palette.tensor u v) x) := by
  refine (Ledger.tally_deg _ x).expand X Y _ (fun _ _ => Chip.deg_empty ..) ?_
  intro d
  rw [Chip.deg_pack (X.divides Y d) (fun i => f _ _ _ i.2) _ (fun i => p i.2)
    (fun i => Dye.tensor (c.g.zip i.2) (u i.1.1) (v i.1.2)) _
    (fun i => Palette.part u v i.2) (rx d)]
  exact finsum_congr (by rintro ⟨i,rfl⟩; rfl)

end Packed

variable [Cell.ExactTheory]

def assemble (f : Bin X Y) : Ledger (X*Y) :=
  mk fun d => Chip.pack (X.divides Y d) (fun p => f _ _ _ p.2)

lemma packed (f : Bin X Y) : Packed f (assemble f) :=
  fun a b d h => Chip.part_pack (X.divides Y d) (fun p => f _ _ _ p.2) ⟨(a,b),h⟩

def right (x : Ledger X) (Y : Shape c) : Ledger (X*Y) :=
  assemble fun a b _ h => Chip.right (c.g.zip h) (Y.Slot b) (x a)

def left (X : Shape c) (y : Ledger Y) : Ledger (X*Y) :=
  assemble fun a b _ h => Chip.left (c.g.zip h) (X.Slot a) (y b)

lemma packed_right (x : Ledger X) (Y : Shape c) :
    Packed (fun a b _ h => Chip.right (c.g.zip h) (Y.Slot b) (x a)) (right x Y) :=
  packed _

lemma packed_left (X : Shape c) (y : Ledger Y) :
    Packed (fun a b _ h => Chip.left (c.g.zip h) (X.Slot a) (y b)) (left X y) :=
  packed _

lemma made_right (x : Ledger X) (Y : Shape c) :
    Tiling.Made x.tiles (0 : Tiling c.S.X Y) (right x Y).tiles :=
  fun _ _ _ h => packed_right x Y h

lemma len_right (x : Ledger X) (Y : Shape c) :
    len (right x Y) = len x * rk Y :=
  (packed_right x Y).tally_len.same ((tally_len x).mul (tally_rk Y))
    (fun _ => Chip.mass_right ..)

lemma right_top (X Y : Shape c) : right (⊤ : Ledger X) Y = ⊤ :=
  (packed_right _ Y).same Packed.top (fun _ _ _ _ => Chip.right_top _)

lemma right_sup (x y : Ledger X) (Y : Shape c) :
    right (x ⊔ y) Y = right x Y ⊔ right y Y :=
  (packed_right _ Y).same ((packed_right x Y).sup (packed_right y Y))
    (fun _ _ _ _ => Chip.right_sup ..)

lemma len_grid (x : Ledger X) (y : Ledger Y) :
    len (right x Y ⊓ left X y) = len x * len y :=
  ((packed_right x Y).inf (packed_left X y)).tally_len.same
    ((tally_len x).mul (tally_len y)) (fun _ => Chip.mass_grid ..)

theorem grid [Stage.GridTheory] (u : Palette X) (v : Palette Y)
    {x : Ledger X} {y : Ledger Y} (hx : x.Reg) (hy : y.Reg) :
    let d := deg (Palette.tensor u v)
    let s := right x Y
    let t := left X y
    (s ⊓ t).Reg ∧
    d (s ⊓ t) = deg u x * len y + len x * deg v y ∧
    d (s ⊔ t) = d s + d t - d (s ⊓ t) := by
  have p := packed_right x Y
  have q := packed_left X y
  have hp := p.reg fun _ _ _ _ => (hx _).right _
  have hq := q.reg fun _ _ _ _ => (hy _).left _
  have hi : (right x Y ⊓ left X y).Reg := fun _ => (hp _).inf (hq _)
  have hs : (right x Y ⊔ left X y).Reg := fun _ => (hp _).sup (hq _)
  have ti := (p.inf q).tally_deg hi u v
  have g (a b) := Chip.deg_grid (c.g.zip rfl) c.robust (u a) (v b) (hx a) (hy b)
  exact ⟨hi,
    ti.same (((tally_deg u x).mul (tally_len y)).add ((tally_len x).mul (tally_deg v y)))
      (fun i => (g i.1 i.2).1),
    ((p.sup q).tally_deg hs u v).same
      (((p.tally_deg hp u v).add (q.tally_deg hq u v)).sub ti)
      (fun i => (g i.1 i.2).2)⟩

end Ledger
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
