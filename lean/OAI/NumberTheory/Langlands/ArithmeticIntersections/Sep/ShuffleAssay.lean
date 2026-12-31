module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.ShuffleBounds

/-!
# Shuffle matrix row categories
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open scoped Ac Classical

/-- Interface to a matrix row category with tape shuffles.

A row is represented by a finite index set at each scale `K`. Arrows are
bounded matrix families. Tensor at rows is not quite Kronecker product: it
is Kronecker product once per shuffle `m : Mix g h`. The bare subtheory
(no bath letters) has trivial shuffles. Each grade has also a bath index set
`Tape`; joining tapes along a shuffle is bijective. The standard model uses
(order-preserving) shuffles of tapes.
-/
structure Assay (F : Type) [Field F] (B : Type) where
  C : Ac.{0}
  [tensor : Tensor C]
  [rows : Rows C]
  [qlin : QLinear C]

  Bare : Rows.Grade C → Prop
  bare_one : Bare 1
  bare_mul {g h} : Bare (g * h) ↔ Bare g ∧ Bare h
  reg : Row C
  bare_reg : Bare reg.grade
  dim_reg : reg.dim = 1
  bath : B → Row C
  dim_bath b : (bath b).dim = 1

  dim_nat (A : Row C) : ∃ n : ℕ, A.dim = n
  generate {P : Rows.Grade C → Prop} (one : P 1) (generator : P reg.grade)
    (letter : ∀ b, P (bath b).grade) (mul : ∀ g h, P g → P h → P (g * h)) :
    ∀ g, P g

  I : C → ℕ+ → Type
  [finI (X K) : Fintype (I X K)]
  ev : {X Y : C} → Mor X Y → ∀ K, Matrix (I Y K) (I X K) F
  inj {X Y : C} : Function.Injective (ev (X := X) (Y := Y))
  bd {X Y} (f : Mor X Y) : MatBD .fast (ev f)
  full {A D : Row C} : A.Same D →
      ∀ M : ∀ K, Matrix (I D.obj K) (I A.obj K) F,
        MatBD .fast M → ∃ f : Mor A.obj D.obj, ev f = M
  ev_zero (X Y : C) K : ev (0 : Mor X Y) K = 0
  ev_aid (X : C) K : ev (aid X) K = 1
  ev_seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) K :
    ev (f ≫ₐ g) K = ev g K * ev f K
  ev_add {X Y} (f g : Mor X Y) K :
    ev (f + g) K = ev f K + ev g K

  size X : SizeBD (I X)
  base : Rows.Grade C → ℕ+ → ℕ+
  card (A : Row C) K :
    (Fintype.card (I A.obj K) : ℝ) = A.dim * (base A.grade K).val
  regI K : Fin K.val ≃ I reg.obj K
  bathI b K : Unique (I (bath b).obj K)
  oneI K : Unique (I (tUnit C) K)

  bipI : ∀ X Y K, I X K ⊕ I Y K ≃ I (bip X Y) K
  ev_inl (X Y : C) K i j :
    ev bip.inl K i j = if i = bipI X Y K (.inl j) then 1 else 0
  ev_inr (X Y : C) K i j :
    ev bip.inr K i j = if i = bipI X Y K (.inr j) then 1 else 0
  ev_fst (X Y : C) K i j :
    ev bip.fst K i j = if bipI X Y K (.inl i) = j then 1 else 0
  ev_snd (X Y : C) K i j :
    ev bip.snd K i j = if bipI X Y K (.inr i) = j then 1 else 0

  Mix : Rows.Grade C → Rows.Grade C → Type
  [finMix (g h) : Fintype (Mix g h)]
  [nonemptyMix (g h) : Nonempty (Mix g h)]
  uniqueMix {g h} : Bare g ∨ Bare h → Unique (Mix g h)
  assocMix (g h k) :
    Mix (g * h) k × Mix g h ≃ Mix g (h * k) × Mix h k
  swapMix (g h) : Mix g h ≃ Mix h g

  mulI : ∀ (A D : Row C) K, Mix A.grade D.grade × I A.obj K × I D.obj K ≃
    I (A.obj ⊗ₒ D.obj) K
  ev_tMap {A D A' D' : Row C} (a : A.Same A') (d : D.Same D')
      (f : Mor A.obj A'.obj) (g : Mor D.obj D'.obj) K m i j m' i' j' :
    ev (f ⊗ₐ g) K (mulI A' D' K (m', i', j')) (mulI A D K (m, i, j)) =
    if m' = Equiv.cast (congrArg₂ Mix a.grade_eq d.grade_eq) m
      then ev f K i' i * ev g K j' j else 0
  ev_tAssoc (A D E : Row C) K n m i j k q :
    ev (tAssoc _ _ _).hom K q (mulI (A * D) E K (n, mulI A D K (m, i, j), k)) =
    if q = mulI A (D * E) K
      ((assocMix _ _ _ (n, m)).1, i, mulI D E K ((assocMix _ _ _ (n, m)).2, j, k))
    then 1 else 0
  ev_tBraid (A D : Row C) K m i j q :
    ev (tBraid _ _).hom K q (mulI A D K (m, i, j)) =
    if q = mulI D A K (swapMix _ _ m, j, i) then 1 else 0
  ev_tLUnit (A : Row C) K m i j q :
    ev (tLUnit _).hom K q (mulI 1 A K (m, i, j)) =
    if q = j then 1 else 0
  ev_tRUnit (A : Row C) K m i j q :
    ev (tRUnit _).hom K q (mulI A 1 K (m, i, j)) =
    if q = i then 1 else 0

  Tape : (B → ℕ+) → Rows.Grade C → Type
  [finTape (p g) : Fintype (Tape p g)]
  [nonemptyTape (p g) : Nonempty (Tape p g)]
  uniqueTape (p) {g} : Bare g → Unique (Tape p g)
  bathTape p b : Fin (p b).val ≃ Tape p (bath b).grade
  mulTape (p) {g h} (m : Mix g h) : Tape p g × Tape p h ≃ Tape p (g * h)
  tape_assoc (p) {g h k} (n : Mix (g * h) k) (m : Mix g h) x y z :
    Equiv.cast (congrArg (Tape p) (mul_assoc ..)) (mulTape p n (mulTape p m (x, y), z)) =
    mulTape p (assocMix _ _ _ (n, m)).1 (x, mulTape p (assocMix _ _ _ (n, m)).2 (y, z))
  tape_swap (p) {g h} (m : Mix g h) x y :
    Equiv.cast (congrArg (Tape p) (mul_comm ..)) (mulTape p m (x, y)) =
    mulTape p (swapMix _ _ m) (y, x)
  tape_left (p) {g} (m : Mix 1 g) x y :
    Equiv.cast (congrArg (Tape p) (one_mul ..)) (mulTape p m (x, y)) = y
  tape_right (p) {g} (m : Mix g 1) x y :
    Equiv.cast (congrArg (Tape p) (mul_one ..)) (mulTape p m (x, y)) = x

  -- Tape addresses (for sorting shuffle products of coupons)
  Pos : Rows.Grade C → Type
  [finPos (g) : Fintype (Pos g)]
  label : {g : Rows.Grade C} → Pos g → B
  posBare {g} : Bare g → IsEmpty (Pos g)
  posBath b : Unique (Pos (bath b).grade)
  labelBath b (i : Pos (bath b).grade) : label i = b
  mulPos {g h} (m : Mix g h) : Pos g ⊕ Pos h ≃ Pos (g * h)
  labelL {g h} (m : Mix g h) i : label (mulPos m (.inl i)) = label i
  labelR {g h} (m : Mix g h) i : label (mulPos m (.inr i)) = label i
  readTape p {g} : Tape p g ≃ ((i : Pos g) → Fin (p (label i)).val)
  readBath p b x i : (readTape p (bathTape p b x) i).val = x.val
  readL p {g h} (m : Mix g h) x y i :
    (readTape p (mulTape p m (x, y)) (mulPos m (.inl i))).val = (readTape p x i).val
  readR p {g h} (m : Mix g h) x y i :
    (readTape p (mulTape p m (x, y)) (mulPos m (.inr i))).val = (readTape p y i).val

namespace Assay

attribute [instance] tensor rows finI finMix finTape finPos
attribute [instance] qlin nonemptyMix nonemptyTape

end Assay

/-- Supply of assay categories; used only at the final existence wrap-up. -/
def AssayExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : Type), Nonempty (Assay F B)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
