module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Pi
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import Mathlib.Data.Matrix.Basic

/-!
# Scalars, matrices and biproducts on stages

A `C.Scalars K` is a central action. `S.map X : K →+* X.End`.
Single-object actions need not be central; give `ρ : K →+* X.End` directly.
No global `SMul` instance (many actions may be present).

`C.Rational` (Prop) is the existence of rational scalars. Then `C.rat`
is such a scalar system. Equivalently, multiplication by each positive
natural is an isomorphism on each object (bridge in `Scalars`).

`C.copies I X`: `C.pi` of copies of `X`.
`Hom.desc`, `Hom.descPi`: assemble a map *out* of a biproduct.
`Hom.matrix (fun i j => f i j)`: assemble a map between pi objects,
from entries (`i`: target row; `j`: source column). `g.entry i j`: extract.
`X.matrix ρ M`: scalar matrix action on copies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Function

variable {C : Stage}

abbrev copies (C : Stage) (ι : Type) [Finite ι] (X : C.Obj) :=
  C.pi (fun _ : ι => X)

abbrev Obj.End (X : C.Obj) := X ⟶ₒ X

/-- Central scalar action on a stage. -/
structure Scalars (C : Stage) (K : Type*) [Semiring K] where
  map (X : C.Obj) : K →+* X.End
  comm {X Y : C.Obj} (f : X ⟶ₒ Y) (r : K) :
    f.comp (map X r) = (map Y r).comp f

variable {K : Type*} [Semiring K]
variable {X Y Z W : C.Obj}

/-- Left scalar multiplication on homs. -/
def Scalars.act (S : C.Scalars K) (r : K) (f : X ⟶ₒ Y) : X ⟶ₒ Y :=
  (S.map Y r).comp f

@[simp] lemma Scalars.act_apply (S : C.Scalars K) (r : K) (f : X ⟶ₒ Y) (x : X) :
    S.act r f x = S.map Y r (f x) := rfl

lemma Scalars.comm_apply (S : C.Scalars K) (f : X ⟶ₒ Y) (r : K) (x : X) :
    f (S.map X r x) = S.map Y r (f x) :=
  DFunLike.congr_fun (S.comm f r) x

def Scalars.restrict {R : Type*} [Semiring R] (S : C.Scalars K) (φ : R →+* K) :
    C.Scalars R where
  map X := (S.map X).comp φ
  comm f r := S.comm f (φ r)

@[simp] lemma Scalars.restrict_map {R : Type*} [Semiring R] (S : C.Scalars K)
    (φ : R →+* K) (X : C.Obj) :
    (S.restrict φ).map X = (S.map X).comp φ := rfl

class Rational (C : Stage) : Prop where
  scalars : Nonempty (C.Scalars ℚ)

def rat (C : Stage) [C.Rational] : C.Scalars ℚ :=
  (Rational.scalars (C := C)).some

namespace Obj

/-- Evaluation at a point, as additive hom. -/
def evalAt (x : X) : (X ⟶ₒ Y) →+ Y :=
  ⟨⟨fun f => f x, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma evalAt_apply (x : X) (f : X ⟶ₒ Y) : evalAt x f = f x := rfl

@[simp] lemma End.intCast_apply (r : ℤ) (x : X) :
    (r : X.End) x = r • x := by
  simpa using map_zsmul (evalAt x) r (1 : X.End)

@[simp] lemma End.natCast_apply (r : ℕ) (x : X) :
    (r : X.End) x = r • x := by
  simpa using map_nsmul (evalAt x) r (1 : X.End)

end Obj

def int (C : Stage) : C.Scalars ℤ where
  map X := Int.castRingHom X.End
  comm f r := by ext x; simp

@[simp] lemma int_map (X : C.Obj) : C.int.map X = Int.castRingHom X.End := rfl

namespace Obj
variable {ι κ : Type}

def Hom.desc (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z) : (X ×ₒ Y) ⟶ₒ Z :=
  f.comp (fst ..) + g.comp (snd ..)

@[simp] lemma Hom.desc_apply (f : X ⟶ₒ Z) (g : Y ⟶ₒ Z) (p : X ×ₒ Y) :
    f.desc g p = f p.1 + g p.2 := rfl

def Iso.prod (e : X ≅ₒ Y) (f : Z ≅ₒ W) : (X ×ₒ Z) ≅ₒ (Y ×ₒ W) :=
  ⟨e.hom.prodMap f.hom, (Equiv.prodCongr e.toEquiv.toEquiv f.toEquiv.toEquiv).bijective⟩

@[simp] lemma Iso.prod_apply (e : X ≅ₒ Y) (f : Z ≅ₒ W) (p : X ×ₒ Z) :
    e.prod f p = (e p.1, f p.2) := rfl

variable {A : ι → C.Obj} {B : κ → C.Obj}

def Hom.descPi [Finite ι] (f : ∀ i, A i ⟶ₒ X) : C.pi A ⟶ₒ X :=
  ∑ᶠ i, (f i).comp (eval A i)

lemma Hom.descPi_eq [Fintype ι] (f : ∀ i, A i ⟶ₒ X) :
    descPi f = ∑ i, (f i).comp (eval A i) :=
  finsum_eq_sum_of_fintype _

lemma Hom.descPi_apply [Fintype ι] (f : ∀ i, A i ⟶ₒ X) (x : C.pi A) :
    descPi f x = ∑ i, f i (x i) := by simp [descPi_eq]

@[simp] lemma Hom.descPi_single [Finite ι] [DecidableEq ι]
    (f : ∀ i, A i ⟶ₒ X) (i) (x : A i) :
    descPi f (single A i x) = f i x := by
  cases nonempty_fintype ι
  rw [descPi_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [hij]
  · simp

def Iso.pi [Finite ι] {B : ι → C.Obj} (e : ∀ i, A i ≅ₒ B i) :
    C.pi A ≅ₒ C.pi B :=
  ⟨Hom.piMap fun i => (e i).hom,
    (Equiv.piCongrRight (fun i => (e i).toEquiv.toEquiv)).bijective⟩

@[simp] lemma Iso.pi_apply [Finite ι] {B : ι → C.Obj} (e : ∀ i, A i ≅ₒ B i)
    (x : C.pi A) (i) :
    Iso.pi e x i = e i (x i) := rfl

def Hom.matrix [Finite ι] [Finite κ] (f : ∀ i j, A j ⟶ₒ B i) :
    C.pi A ⟶ₒ C.pi B :=
  Hom.pi fun i => Hom.descPi (f i)

lemma Hom.matrix_apply [Fintype ι] [Finite κ] (f : ∀ i j, A j ⟶ₒ B i)
    (x : C.pi A) (i) :
    matrix f x i = ∑ j, f i j (x j) :=
  descPi_apply _ x

@[simp] lemma Hom.matrix_single [Finite ι] [Finite κ] [DecidableEq ι]
    (f : ∀ i j, A j ⟶ₒ B i) (j) (x : A j) (i) :
    matrix f (single A j x) i = f i j x :=
  descPi_single _ _ _

open Classical in
def Hom.entry [Finite ι] [Finite κ] (f : C.pi A ⟶ₒ C.pi B) (i : κ) (j : ι) :
    A j ⟶ₒ B i :=
  (eval B i).comp (f.comp (single A j))

lemma Hom.entry_eq [Finite ι] [Finite κ] [inst : DecidableEq ι]
    (f : C.pi A ⟶ₒ C.pi B) (i j) :
    f.entry i j = (eval B i).comp (f.comp (single A j)) := by
  unfold entry
  rw [Subsingleton.elim inst (fun x y => Classical.propDecidable (x = y))]

lemma Hom.entry_apply [Finite ι] [Finite κ] [DecidableEq ι]
    (f : C.pi A ⟶ₒ C.pi B) (i j) (x : A j) :
    f.entry i j x = f (single A j x) i := by rw [entry_eq]; rfl

@[simp] lemma Hom.entry_matrix [Finite ι] [Finite κ]
    (f : ∀ i j, A j ⟶ₒ B i) :
    (matrix f).entry = f := by
  classical
  ext
  rw [entry_apply, matrix_single]

lemma Hom.sum_entry_apply [Fintype ι] [Finite κ] (f : C.pi A ⟶ₒ C.pi B)
    (x : C.pi A) (i) :
    ∑ j, f.entry i j (x j) = f x i := by
  classical
  have := congrArg ((eval B i).comp f) (sum_single x)
  simpa only [map_sum, comp_apply, eval_apply, entry_apply] using this

@[simp] lemma Hom.matrix_entry [Finite ι] [Finite κ]
    (f : C.pi A ⟶ₒ C.pi B) :
    matrix f.entry = f := by
  cases nonempty_fintype ι
  ext x
  funext i
  rw [matrix_apply, sum_entry_apply]

/-- Scalar matrix action (target `κ` indexes rows). -/
def matrix [Finite ι] [Finite κ] (X : C.Obj) (ρ : K →+* X.End)
    (M : Matrix κ ι K) : C.copies ι X ⟶ₒ C.copies κ X :=
  Hom.matrix (fun i j => ρ (M i j))

lemma matrix_apply [Fintype ι] [Finite κ] (ρ : K →+* X.End)
    (M : Matrix κ ι K) (x : C.copies ι X) (i) :
    X.matrix ρ M x i = ∑ j, ρ (M i j) (x j) :=
  Hom.matrix_apply _ _ _

end Obj
end OAI.NumberTheory.ShaFiniteness.Stage
