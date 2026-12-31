module

public import OAI.NumberTheory.Langlands.Prism.Prism
public import OAI.NumberTheory.Langlands.RectReader

/-!
# Tensor product of BT spaces, mixed rectangles

Used in Paper 1 specialization calculus, Paper 8 winding and arithmetic.

`BT.Product X Y Z` takes basic product identities used at windows
(compatible with aggregate BT spaces; displacement convolution not
assumed). Given an *even* specialization on the passive system, obtain
`RectReader` calculus for active-window lattice elements controlled by
a passive grid. For compatible generic specializations, reading specializes.

Total units; BTWin uses rank normalized by width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- External product, lattice-linear and translation-covariant in
each factor. -/
structure BT.Product (X : Type*) (Y : Type*) (Z : Type*)
    [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
    [Lattice Z] [Ranked Z] [BT Z] where
  mul : X → Y → Z
  sup_mul x x' y : mul (x ⊔ x') y = mul x y ⊔ mul x' y
  mul_sup x y y' : mul x (y ⊔ y') = mul x y ⊔ mul x y'
  inf_mul x x' y : mul (x ⊓ x') y = mul x y ⊓ mul x' y
  mul_inf x y y' : mul x (y ⊓ y') = mul x y ⊓ mul x y'
  shift_mul x a y : mul (shift x a) y = shift (mul x y) a
  mul_shift x y a : mul x (shift y a) = shift (mul x y) a

  rank_mul x x' y : rk (mul x y) - rk (mul x' y) = (rk x - rk x') * BT.mass Y
  mul_rank x y y' : rk (mul x y) - rk (mul x y') = BT.mass X * (rk y - rk y')
  mass_eq : BT.mass Z = BT.mass X * BT.mass Y

open MeasureTheory

variable {X : Type*} {Y : Type*} {Z : Type*}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]

namespace BT.Product

variable (P : BT.Product X Y Z)

theorem mul_mono {x x' y y'} (hx : x ≤ x') (hy : y ≤ y') :
    P.mul x y ≤ P.mul x' y' :=
  le_trans (b := P.mul x' y)
    (inf_eq_left.mp (by rw [← P.inf_mul, inf_eq_left.mpr hx]))
    (inf_eq_left.mp (by rw [← P.mul_inf, inf_eq_left.mpr hy]))

/-- Switch factors. -/
def swap : BT.Product Y X Z where
  mul y x := P.mul x y
  sup_mul _ _ _ := P.mul_sup ..
  mul_sup _ _ _ := P.sup_mul ..
  inf_mul _ _ _ := P.mul_inf ..
  mul_inf _ _ _ := P.inf_mul ..
  shift_mul _ _ _ := P.mul_shift ..
  mul_shift _ _ _ := P.shift_mul ..
  rank_mul _ _ _ := (P.mul_rank ..).trans (mul_comm ..)
  mul_rank _ _ _ := (P.rank_mul ..).trans (mul_comm ..)
  mass_eq := P.mass_eq.trans (mul_comm ..)

variable {w : PosReal} {x : X} {y : Y}

/-- Cylinder. -/
def left (y : Y) : BTWin x w → BTWin (P.mul x y) w :=
  fun u => ⟨⟨P.mul u.val.val y, P.mul_mono u.val.lower le_rfl,
    (P.mul_mono u.val.upper le_rfl).trans (P.shift_mul ..).le⟩⟩

/-- Cylinder. -/
def right (x : X) : BTWin y w → BTWin (P.mul x y) w := P.swap.left x

@[simp] theorem left_inf (y : Y) (u v : BTWin x w) :
    P.left y (u ⊓ v) = P.left y u ⊓ P.left y v :=
  BTWin.ext (P.inf_mul ..)

@[simp] theorem left_sup (y : Y) (u v : BTWin x w) :
    P.left y (u ⊔ v) = P.left y u ⊔ P.left y v :=
  BTWin.ext (P.sup_mul ..)

@[simp] theorem left_top (x : X) (y : Y) (w : PosReal) :
    P.left y (⊤ : BTWin x w) = ⊤ := BTWin.ext (P.shift_mul ..)

@[simp] theorem left_bot (x : X) (y : Y) (w : PosReal) :
    P.left y (⊥ : BTWin x w) = ⊥ := rfl

@[simp] theorem rk_left (y : Y) (u : BTWin x w) :
    rk (P.left y u) = rk u * BT.mass Y := by
  apply mul_left_cancel₀ w.property.ne'
  rw [← mul_assoc, BTWin.len_eq, BTWin.len_eq]
  exact P.rank_mul ..

@[simp] theorem right_inf (x : X) (u v : BTWin y w) :
    P.right x (u ⊓ v) = P.right x u ⊓ P.right x v :=
  BTWin.ext (P.mul_inf ..)

@[simp] theorem right_sup (x : X) (u v : BTWin y w) :
    P.right x (u ⊔ v) = P.right x u ⊔ P.right x v :=
  BTWin.ext (P.mul_sup ..)

@[simp] theorem right_top (x : X) (y : Y) (w : PosReal) :
    P.right x (⊤ : BTWin y w) = ⊤ := BTWin.ext (P.mul_shift ..)

@[simp] theorem right_bot (x : X) (y : Y) (w : PosReal) :
    P.right x (⊥ : BTWin y w) = ⊥ := rfl

@[simp] theorem rk_right (x : X) (v : BTWin y w) :
    rk (P.right x v) = BT.mass X * rk v := by
  apply mul_left_cancel₀ w.property.ne'
  rw [mul_left_comm, BTWin.len_eq, BTWin.len_eq]
  exact P.mul_rank ..

end BT.Product

variable {A : Type*} {B : Type*} {C : Type*}
  [CompleteLattice A] [Ranked A]
  [CompleteLattice B] [Ranked B]
  [CompleteLattice C] [Ranked C]
  {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]

variable {x : X} {y : Y}

/-- Preservation of passive grid by specialization. Consolidating
criterion: union follows by ranks. -/
structure Prism.Carries (Q : Prism B y) (G : Grid Ω B) : Prop where
  inter (w : PosReal) {s t} (hs : UpperEvent s) (ht : UpperEvent t) :
    Q.rect w (G.cut (s ∩ t)) = Q.rect w (G.cut s) ⊓ Q.rect w (G.cut t)

namespace BT.Product

variable (P : BT.Product X Y Z)

/-- Passive specialization cuts distribute evenly against any
active-window element. -/
def Even (x : X) (Q : Prism B y) : Prop :=
  ∀ (w : PosReal) (u : BTWin x w) (b : B),
    rk (P.left y u ⊓ P.right x (Q.rect w b)) = rk u * rk b

/-- Rectangular interpretation of passive-indexed active-window elements. -/
def reader [RankCC X] [RankCC Y] [RankCC Z] {Q : Prism B y} {G : Grid Ω B}
    (he : P.Even x Q) (hg : Q.Carries G) (w : PosReal) :
    RectReader Ω (BTWin x w) (BTWin (P.mul x y) w) where
  law := G.law
  finiteLaw := inferInstance
  left := P.left y
  right s := P.right x (Q.rect w (G.cut s))
  left_top := P.left_top ..
  left_inf := P.left_inf y
  right_inter hs ht := by rw [hg.inter _ hs ht, P.right_inf]
  right_univ := by
    have eq : Q.rect w ⊤ = ⊤ :=
      eq_of_le_of_rk_ge le_top (by
        rw [Q.rk_rect, ← Q.mass]
        exact ((BTWin.system y).rk_top w).le)
    rw [G.cut_univ, eq, P.right_top]
  rk_inf u _ hs := by rw [he, G.rk_cut hs]

/-- Mixed cylinder compatibility, on the two generating prisms
(typically with `D` specialization on the combined register).
We allow an equality `P.mul x y = z` that need not be definitional. -/
structure Compatible {z : Z} (I : IndepPair A B C)
    (H : Prism A x) (Q : Prism B y) (D : Prism C z) : Prop where
  even : P.Even x Q
  origin : P.mul x y = z
  left w a : (D.rect w (I.left a)).val.val = P.mul (H.rect w a).val.val y
  right w b : (D.rect w (I.right b)).val.val = P.mul x (Q.rect w b).val.val

end BT.Product

end OAI.NumberTheory.Langlands
