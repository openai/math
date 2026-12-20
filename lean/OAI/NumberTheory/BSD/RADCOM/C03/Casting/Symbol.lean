module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Shape

/-!
# Symbols for casting

Shape with palette of reference tiles. Strict tensor product obtained
by assembling the componentwise products, with checking by pieces.
The associativity calculation here will also be used for cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

variable {c : Loom} {X Y Z : Shape c} {a b d : c.g.G}

abbrev Tiling (W : Web c.S.F) [Lat W] (X : Shape c) :=
  (a : c.g.G) → Tile W (c.g.R a) (X.Slot a)

namespace Tiling

variable {W : Web c.S.F} [Lat W] [Blocks W]

/-- `z` has all product components. -/
def Made (x : Tiling W X) (y : Tiling W Y) (z : Tiling W (X*Y)) :=
  ∀ ⦃a b d⦄ (h : a * b = d), Tile.Part (X.cat Y h) (Tile.tensor (c.g.zip h) (x a) (y b)) (z d)

variable [Polished W]
  {x : Tiling W X} {y : Tiling W Y}

lemma Made.unique {z z' : Tiling W (X*Y)} (h : Made x y z) (k : Made x y z') :
    z = z' := by
  funext d
  apply Tile.test_eq
  intro u
  obtain ⟨a,b,p,i,j,rfl⟩ := X.cat_cover Y u
  exact ⟨_,_,_,_,⟨(i,j),rfl⟩,h p,k p⟩

lemma zero : Made (0 : Tiling W X) (0 : Tiling W Y) 0 := by
  intro a b d h
  simp only [Pi.zero_apply,Tile.tensor_zero]
  exact Tile.part_zero _ (X.cat_inj Y h)

lemma flat (s t : ℝ) :
    Made (W := W) (X := X) (Y := Y) (fun _ => Tile.flat s) (fun _ => Tile.flat t)
      (fun _ => Tile.flat (s+t)) := by
  intro a b d h
  rw [Tile.tensor_flat]
  exact Tile.part_flat _ (X.cat_inj Y h) _

lemma Made.left_unit {z : Tiling W (1*X)}
    (h : Made (0 : Tiling W 1) x z) (a) :
    Tile.perm (Shape.castSlot (one_mul X) a) (z a) = x a := by
  have p := ((Tile.part_unit_left c.g.start (c.g.zip (one_mul a)) (c.g.one_zip a)
    (x a) Shape.origin).trans (h (one_mul a))).trans
      (Tile.part_perm (Shape.castSlot (one_mul X) a) (z a))
  simp only [Shape.cast_one_cat] at p
  exact Tile.test_eq fun i => ⟨_,_,id,x a,⟨i,rfl⟩,p,Tile.part_refl (x a)⟩

lemma Made.right_unit {z : Tiling W (X*1)}
    (h : Made x (0 : Tiling W 1) z) (a) :
    Tile.perm (Shape.castSlot (mul_one X) a) (z a) = x a := by
  have p := ((Tile.part_unit_right c.g.start (c.g.zip (mul_one a)) (c.g.zip_one a)
    (x a) Shape.origin).trans (h (mul_one a))).trans
      (Tile.part_perm (Shape.castSlot (mul_one X) a) (z a))
  simp only [Shape.cast_cat_one] at p
  exact Tile.test_eq fun i => ⟨_,_,id,x a,⟨i,rfl⟩,p,Tile.part_refl (x a)⟩

lemma assoc {z : Tiling W Z} {s t u v}
    (hs : Made x y s) (ht : Made y z t)
    (hu : Made s z u) (hv : Made x t v)
    (d) :
    Tile.perm (Shape.castSlot (mul_assoc X Y Z) d) (u d) = v d := by
  apply Tile.test_eq
  intro k
  obtain ⟨a,e,w,i,jk,rfl⟩ := X.cat_cover (Y*Z) k
  obtain ⟨b,g,r,j,k,rfl⟩ := Y.cat_cover Z jk
  have p : a*b=a*b := rfl
  have q : a*b*g=d := by rw [mul_assoc,r,w]
  have lhs := ((((hs p).tensor (c.g.zip q) (Tile.part_refl (z g))).trans (hu q)).trans
    (Tile.part_perm (Shape.castSlot (mul_assoc X Y Z) d) (u d)))
  have rhs := ((Tile.part_refl (x a)).tensor (c.g.zip w) (ht r)).trans (hv w)
  rw [← Tile.tensor_assoc _ _ _ _ (c.g.zip_assoc p q r w)] at rhs
  have rhs' := (Tile.part_perm (Equiv.prodAssoc ..) _).trans rhs
  refine ⟨_,_,_,_,⟨((i,j),k),?_⟩,lhs,?_⟩
  · exact Shape.cast_cat_assoc X Y Z p q r w i j k
  · convert rhs' using 1
    funext h
    exact (Shape.cast_cat_assoc X Y Z p q r w h.1.1 h.1.2 h.2)

lemma slide_mono {z : Tiling W (X*Y)} {y' : Tiling W Y} {z' : Tiling W (X*Y)}
    (p : Made x y z) (q : Made x y' z') {s : ℝ}
    (h : ∀ b, y b ≤ (y' b).slide s) (d) :
    z d ≤ (z' d).slide s := by
  apply Tile.test
  intro k
  obtain ⟨a,b,r,i,j,rfl⟩ := X.cat_cover Y k
  refine ⟨_,_,_,_,_,⟨(i,j),rfl⟩,p r,(q r).slide_by s,?_⟩
  rw [← Tile.tensor_slide]
  exact Tile.tensor_mono _ le_rfl (h b)

end Tiling

abbrev Palette (X : Shape c) :=
  (a : c.g.G) → Dye c.S (c.g.R a) (X.Slot a)

namespace Palette

def layer (x : Palette X) (v : c.P) : Tiling (c.S.Y v) X := fun a => (x a).hue v

lemma ext_layer {x y : Palette X} (h : ∀ v a, x.layer v a = y.layer v a) : x = y :=
  funext fun _ => Dye.ext (funext fun v => h v _)

def pair (x : Palette X) (y : Palette Y) : Palette (X.plus Y) :=
  fun a => Dye.pair (X.fork Y a) (x a) (y a)

@[simp] lemma pair_zero : pair (0 : Palette X) (0 : Palette Y) = 0 :=
  funext fun _ => Dye.pair_zero _

lemma pair_mono {x x' : Palette X} {y y' : Palette Y} (hx : x ≤ x') (hy : y ≤ y') :
    pair x y ≤ pair x' y' := fun _ => Dye.pair_mono _ (hx _) (hy _)

def tensor (x : Palette X) (y : Palette Y) : Palette (X * Y) :=
  fun d => Dye.pack (X.divides Y d)
    (fun p => Dye.tensor (c.g.zip p.2) (x p.1.1) (y p.1.2))

lemma part (x : Palette X) (y : Palette Y) (h : a * b = d) :
    Dye.Part (X.cat Y h) (Dye.tensor (c.g.zip h) (x a) (y b)) (tensor x y d) :=
  Dye.part_pack (X.divides Y d)
    (fun p => Dye.tensor (c.g.zip p.2) (x p.1.1) (y p.1.2)) ⟨(a,b),h⟩

lemma made (x : Palette X) (y : Palette Y) (v) :
    Tiling.Made (x.layer v) (y.layer v) ((tensor x y).layer v) :=
  fun _ _ _ h => part x y h v

@[simp] lemma tensor_zero : tensor (0 : Palette X) (0 : Palette Y) = 0 :=
  ext_layer fun v a => congrFun ((made _ _ v).unique Tiling.zero) a

end Palette

structure Symbol (c : Loom) where
  shape : Shape c
  pal : Palette shape

namespace Symbol

def plus (x y : Symbol c) : Symbol c :=
  ⟨_,Palette.pair x.pal y.pal⟩

def blank (X : Shape c) : Symbol c := ⟨X,0⟩

instance : One (Symbol c) := ⟨blank 1⟩
instance : Mul (Symbol c) := ⟨fun x y => ⟨_,Palette.tensor x.pal y.pal⟩⟩

lemma mk_eq (h : X = Y) {x : Palette X} {y : Palette Y}
    (k : ∀ v a, Tile.perm (Shape.castSlot h a) (x.layer v a) = y.layer v a) :
    mk X x = mk Y y := by
  subst Y
  congr 1
  exact Palette.ext_layer fun v a => (Tile.perm_refl _).symm.trans (k v a)

instance : Monoid (Symbol c) where
  one_mul x := mk_eq (one_mul x.shape) fun v =>
    (Palette.made 0 x.pal v).left_unit
  mul_one x := mk_eq (mul_one x.shape) fun v =>
    (Palette.made x.pal 0 v).right_unit
  mul_assoc x y z := mk_eq (mul_assoc x.shape y.shape z.shape) fun v =>
    Tiling.assoc (Palette.made x.pal y.pal v) (Palette.made y.pal z.pal v)
      (Palette.made _ z.pal v) (Palette.made x.pal _ v)

lemma blank_mul (X Y : Shape c) : blank X * blank Y = blank (X * Y) :=
  congrArg _ Palette.tensor_zero

lemma pal_mul (x y : Symbol c) :
    (x * y).pal = Palette.tensor x.pal y.pal := rfl

end Symbol
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
