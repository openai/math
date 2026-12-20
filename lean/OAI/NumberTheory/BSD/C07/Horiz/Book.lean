module

public import OAI.NumberTheory.BSD.C03.Lit.Defs
public import OAI.NumberTheory.BSD.AG.Marks.Core

/-!
# Literal realization coordinates

Books encode ordinary sections (represented with `MarkVal`) as
columns in growing literal coordinate spaces. Unconstrained here;
for a book giving a *good basis* at width W we will in particular
require
* basis columns are sections of width K·W;
* the two linear maps (column combination, vector of reads) are
  inverse between columns over Kalg and that section space;
* field and norm control in both directions.

Books and material in this file are mainly implementation details
for plain horizontal systems; they will also let us compare with a
specific unary basis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open Lit

structure Book where
  space : Space
  vec (D : ℕ+) : space.idx D → MarkVal
  /-- Arbitrary linear extension off the valid section space. -/
  read (D : ℕ+) : MarkVal →ₗ[Kalg] (space.idx D → Kalg)

instance : Nonempty Book := ⟨⟨.unit, 0, 0⟩⟩

namespace Book

/-- Matrix whose columns are `v`, read in book coordinates (over Kalg). -/
def kmat (B : Book) {X : Space} (v : ∀ D, X.idx D → MarkVal) (D : ℕ+) :
    Matrix (B.space.idx D) (X.idx D) Kalg :=
  Matrix.of fun i j => B.read D (v D j) i

/-- Matrix whose columns are `v`, read in book coordinates. -/
def mat (B : Book) {X : Space} (v : ∀ D, X.idx D → MarkVal) : X.Mat B.space :=
  ⟨fun D => (B.kmat v D).map (↑·)⟩

/-- Matrix of an operator (no linearity required here). -/
def opMat (B B' : Book) (f : ℕ+ → MarkVal → MarkVal) : B.space.Mat B'.space :=
  B'.mat fun D j => f D (B.vec D j)

/-- Matrix of multiplication. -/
def mulMat (B B' : Book) (f : ℕ+ → MarkVal) : B.space.Mat B'.space :=
  B.opMat B' fun D s => f D * s

/-- Künneth matrix. -/
def joinMat (B B' T : Book) : (B.space.tens B'.space).Mat T.space :=
  T.mat fun D j => B.vec D j.1 * B'.vec D j.2

end Book
end OAI.NumberTheory.BSD.Horiz
