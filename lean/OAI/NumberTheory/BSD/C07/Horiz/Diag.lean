module

public import OAI.NumberTheory.BSD.C07.Horiz.Plain
public import OAI.NumberTheory.BSD.C07.Pair.Horiz
public import OAI.NumberTheory.BSD.C03.Nary
public import OAI.NumberTheory.BSD.AG.Unary.MarkDefs
public import OAI.NumberTheory.BSD.C04.Small.UnaryDefs

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

section

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage Lit Filter

structure ZSpec (E : Geo) (i : Axis) (w : ℚ) (t : Book.Table (unarySpace w)) : Prop where
  good : (Book.ofTable _ t).Good E {i} (w • i.sq)
  columns : ∀ᶠ D in dlarge, ∀ [NeZero (powerNat w D)] (j : Fin (powerNat w D)),
    AG.toS E i (powerNat w D) ((t D).vec j) =
      (AG.unaryBasis (i.color.geo E) (powerNat w D) j).val

def Ztable (E : Geo) (i : Axis) (w : ℚ) : Book.Table (unarySpace w) :=
  Classical.epsilon (ZSpec E i w)

theorem Ztable_spec {E : Geo} {i : Axis} {w : ℚ} (h : ∃ t, ZSpec E i w t) :
    ZSpec E i w (Ztable E i w) :=
  Classical.epsilon_spec h

@[expose, implicit_reducible]
def Zbook (E : Geo) (i : Axis) (w : ℚ) : Book :=
  Book.ofTable (unarySpace w) (Ztable E i w)

section

variable (E : Geo) (i : Axis) (a b : ℚ) (f : ℕ+ → MarkVal)

/-- Literal matrix of multiplication into a unary width. -/
def Zmat : (unarySpace a).Mat (unarySpace b) :=
  (Zbook E i a).mulMat (Zbook E i b) f

theorem Zmat_def :
    Zmat E i a b f = (Zbook E i a).mulMat (Zbook E i b) f := by rfl

end

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) (i : Axis) (a b : ℚ)

/-- Multiplication on unary bundles. -/
def Zmul (f : ℕ+ → MarkVal) : (Z C a).fiber ⟶ₒ (Z C b).fiber :=
  C.map (Zmat E i a b f)

theorem Zmul_def (f : ℕ+ → MarkVal) :
    Zmul C E i a b f = C.map (Zmat E i a b f) := by rfl

/-- Marker action on unary bundles. -/
def Zop (s : MarkVal) : Z C a ⟶ᵦ Z C b :=
  wrap _ _ (Zmul C E i a b (pluck s))

theorem Zop_def (s : MarkVal) :
    Zop C E i a b s = wrap _ _ (Zmul C E i a b (pluck s)) := by rfl

end

/-!
## Comparison at unary widths

The basis columns of `Zbook` give the arrow from `Z`; the reverse
is the exported comparison.
-/

section

open RankCircuits.EC

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo) (i : Axis) (U : Width) (w : ℚ)

@[expose]
def feed : Z C w ⟶ᵦ obj C E {i} U :=
  wrap _ _ (leaf C E {i} U (Zbook E i w).vec)

/-- Comparison with unary literal bundle. -/
def unary : obj C E {i} U ⟶ᵦ Z C w :=
  reverse (feed C E i U w)

theorem unary_def : unary C E i U w = reverse (feed C E i U w) := by rfl

end

/-!
## Unary action and comparison laws

`Zop` is the marker action between unary literal bundles, agreeing
with that on the plain module through the unary comparison.
Packet laws separate.
-/

section

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage Function Lit Filter

class UnaryAPI : Prop where
  Zmat_cost {E : Geo} {i : Axis} {a b : ℚ} {f d}
      (hi : i.div = true) (hf : OK E ((b - a) • i.sq) f d) :
    (Zmat E i a b f).Cost d

  Zmat_expansion {E : Geo} {i : Axis} {a b : ℚ} {f d}
      (hi : i.div = true) (ha : 0 < a) (hab : a ≤ b)
      (hf : OK E ((b - a) • i.sq) f d) :
    ∀ᶠ D in dlarge, ∀ [NeZero (powerNat a D)] [NeZero (powerNat b D)]
      (j : Fin (powerNat a D)),
      ∑ k : Fin (powerNat b D), Zmat E i a b f D k j •
        (AG.unaryBasis (i.color.geo E) (powerNat b D) k).val =
      AG.toS E i (powerNat ((b - a : ℚ) : ℝ) D) (f D) *
        (AG.unaryBasis (i.color.geo E) (powerNat a D) j).val

  Zop_fiber {A : AC} [A.Tensor] (C : A.Coord ⊤)
      {E : Geo} {i : Axis} {a b : ℚ} {s}
      (hi : i.div = true) (hs : s ∈ marks E ((b - a) • i.sq)) :
    (Zop C E i a b s).fiber = Zmul C E i a b (pluck s)

  Zop_rename {A : AC} [A.Tensor] (C : A.Coord ⊤)
      {E : Geo} {i j : Axis} {a b : ℚ} {s}
      (hi : i.div = true) (hj : j.div = true) (he : i.color = j.color)
      (hs : s ∈ marks E ((b - a) • i.sq)) :
    Zop C E j a b (pullM (FMat.single i j 1) s) = Zop C E i a b s

  unary_bijective {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {i U a} (h : Unary i U a) :
    Bijective (unary C E i U a).obj

  unary_mul {A : AC} [A.Tensor] (C : A.Coord ⊤)
      {E i U V a b f d} (h : Unary i U a) (h' : Unary i V b)
      (hf : OK E ((b - a) • i.sq) f d) :
    (unary C E i V b).fiber ∘ₒ mul C E {i} U V f =
      Zmul C E i a b f ∘ₒ (unary C E i U a).fiber

export UnaryAPI (Zmat_cost Zmat_expansion Zop_fiber Zop_rename unary_bijective unary_mul)

end

/-!
## Finite splitting

For a finite decomposition into disjoint scopes, the splitting
arrow to the tensor product over those scopes, using a fixed
ordering (we won't need permutation coherence). Also the
diagonal arrow to the tensor product of unary literal bundles.
-/

section

open RankCircuits.EC AC

variable {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)

@[expose] def splitFin : ∀ {n : ℕ} (s : Fin n → Scope) (J : Scope)
    (U : Fin n → Width) (V : Width),
    obj C E J V ⟶ᵦ Bundle.tensor (fun i => obj C E (s i) (U i))
  | 0, _, J, _, V =>
      (Bundle.tensorEmpty _).symm.hom ∘ᵦ reverse (empty C E J V)
  | n+1, s, J, U, V =>
      let T (i) := obj C E (s i) (U i)
      let I := Finset.univ.biUnion (fun i : Fin n => s i.succ)
      let W := ∑ i : Fin n, U i.succ
      let f := splitFin (fun i : Fin n => s i.succ) I (fun i => U i.succ) W
      (Bundle.tensorFinSucc T).symm.hom ∘ᵦ (T 0).id.tens f ∘ᵦ
        split₂ C E (s 0) I J (U 0) W V

variable {ι : Type} [Finite ι]

/-- Splitting into finitely many blocks. -/
def split (s : ι → Scope) (J : Scope) (U : ι → Width) (V : Width) :
    obj C E J V ⟶ᵦ Bundle.tensor (fun i => obj C E (s i) (U i)) :=
  (Bundle.tensorEquiv (Cat.enumFin ι) (fun i => obj C E (s i) (U i))).hom ∘ᵦ
    splitFin C E (s ∘ Cat.enumFin ι) J (U ∘ Cat.enumFin ι) V

theorem split_def (s : ι → Scope) (J : Scope) (U : ι → Width) (V : Width) :
    split C E s J U V =
    (Bundle.tensorEquiv (Cat.enumFin ι) (fun i => obj C E (s i) (U i))).hom ∘ᵦ
      splitFin C E (s ∘ Cat.enumFin ι) J (U ∘ Cat.enumFin ι) V := by rfl

/-- Split diagonal line into unary literal factors. -/
def diag (z : ι → Axis) (J : Scope) (c : ι → ℚ) (V : Width) :
    obj C E J V ⟶ᵦ C07.horizObj C c :=
  Bundle.Hom.tensor (fun i => unary C E (z i) (c i • (z i).sq) (c i)) ∘ᵦ
    split C E (fun i => {z i}) J (fun i => c i • (z i).sq) V

theorem diag_def (z : ι → Axis) (J : Scope) (c : ι → ℚ) (V : Width) :
    diag C E z J c V =
    Bundle.Hom.tensor (fun i => unary C E (z i) (c i • (z i).sq) (c i)) ∘ᵦ
      split C E (fun i => {z i}) J (fun i => c i • (z i).sq) V := by rfl

end

/-!
## Finite splitting laws

No permutation coherence is required.
-/

section

open RankCircuits.EC ShaFiniteness ShaFiniteness.Stage AC Function Lit

class DiagAPI : Prop where
  split_bijective {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {ι : Type} [Fintype ι] {s : ι → Scope} {J U W} (h : Parts s J U W) :
    Bijective (split C E s J U W).obj

  split_mul {A : AC} [A.Tensor] (C : A.Coord ⊤)
      {ι : Type} [Fintype ι] {s : ι → Scope} {E J U W U' W'}
      (h : Parts s J U W) (h' : Parts s J U' W')
      {f : ι → ℕ+ → MarkVal} {d : ι → Budget ⊤}
      (hf : ∀ i, OK E (U' i - U i) (f i) (d i)) :
    (split C E s J U' W').fiber ∘ₒ mul C E J W W' (∏ i, f i) =
      Obj.Hom.tensor (fun i => mul C E (s i) (U i) (U' i) (f i)) ∘ₒ
        (split C E s J U W).fiber

  diag_bijective {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
      {ι : Type} [Finite ι] {z : ι → Axis} {J c W} (h : Diag z J c W) :
    Bijective (diag C E z J c W).obj

  diag_mul {A : AC} [A.Tensor] (C : A.Coord ⊤)
      {ι : Type} [Fintype ι] {z : ι → Axis} {E J c W c' W'}
      (h : Diag z J c W) (h' : Diag z J c' W')
      {f : ι → ℕ+ → MarkVal} {d : ι → Budget ⊤}
      (hf : ∀ i, OK E ((c' i - c i) • (z i).sq) (f i) (d i)) :
    (diag C E z J c' W').fiber ∘ₒ mul C E J W W' (∏ i, f i) =
      Obj.Hom.tensor (fun i => Zmul C E (z i) (c i) (c' i) (f i)) ∘ₒ
        (diag C E z J c W).fiber

export DiagAPI (split_bijective split_mul diag_bijective diag_mul)

end

end OAI.NumberTheory.BSD.Horiz
