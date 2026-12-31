module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar

/-!
# A pair of reads
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion ED.Code Filter
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]

variable {C : Ac} [Scalar C]

/-- A read on a block: a framed tuple of marks over a commutative ring
represented on the block. -/
structure Read (d : Type) [Fintype d] (D : C) where
  R : Type
  [comm : CommRing R]
  [alg : Algebra K0 R]
  seat : Seat d R
  op : R →ₐ[K0] Mor D D

attribute [instance] Read.comm Read.alg

/-- A homogeneous row of forms. -/
structure Row (d : Type) [Fintype d] (I : Type) where
  W : Width d
  nonneg : W.Nonneg
  coeff : I → Param d → K0
  mem : ∀ i, coeff i ∈ gamma W

/-- Passing a row on a read at translation parameter c. -/
def Read.Pass [Abel C] [Phases] {D : C} (x : Read d D)
    (c : Param d) {I : Type} [Fintype I]
    (r : Row d I) (v : I → El D) : Prop :=
  ∑ i, (x.op (x.seat.read r.W (offset r.W c (r.coeff i)))) (v i) = 0

/-- Width pullback matrix for y−x. -/
def minus (d : Type) : Matrix d (d ⊕ d) P := by
  classical
  exact Matrix.of fun i => Sum.elim (fun j => if i = j then -1 else 0)
    (fun j => if i = j then 1 else 0)

variable [Tensor C] {D B : C}

/-- Operator on Z⊗B with a D spectator between. -/
def under {C : Ac} [Tensor C] (D : C) {Z B : C} (M : Mor (Z ⊗ₒ B) (Z ⊗ₒ B)) :
    Mor (Z ⊗ₒ (D ⊗ₒ B)) (Z ⊗ₒ (D ⊗ₒ B)) :=
  let e : IsoA (Z ⊗ₒ (D ⊗ₒ B)) (D ⊗ₒ (Z ⊗ₒ B)) :=
    (tAssoc Z D B).symm.trans <|
      ((tBraid Z D).tensor (.refl B)).trans (tAssoc D Z B)
  e.hom ≫ₐ D ◁ₐ M ≫ₐ e.inv

/-- Compatible pair of reads with a joint read on the product.
The scalar ring on the joint read should commute with all operators
on the right (with spectators) respecting the right scalar ring.
One way this can happen is for the joint ring to be generated, using
also inversion of units, by the two scalar rings of the reads. -/
structure Reads (d : Type) [Fintype d] (D B : C) where
  x : Read d D
  y : Read d B
  z : Read (d ⊕ d) (D ⊗ₒ B)
  left : x.R →ₐ[K0] z.R
  right : y.R →ₐ[K0] z.R
  op_left (a : x.R) : z.op (left a) = x.op a ▷ₐ B
  op_right (a : y.R) : z.op (right a) = D ◁ₐ y.op a
  agree_left (W : Width d) (hw : W.Nonneg) :
    ∃ u : z.Rˣ, ∀ f ∈ gamma W,
      z.seat.read (W.sum 0) (fun t => f (t ∘ Sum.inl)) = ↑u * left (x.seat.read W f)
  agree_right (W : Width d) (hw : W.Nonneg) :
    ∃ u : z.Rˣ, ∀ f ∈ gamma W,
      z.seat.read (Width.sum 0 W) (fun t => f (t ∘ Sum.inr)) = ↑u * right (y.seat.read W f)
  commutation {Z : C} (M : Mor (Z ⊗ₒ B) (Z ⊗ₒ B))
    (h : ∀ a, Commute M (Z ◁ₐ y.op a)) (r : z.R) :
    Commute (under D M) (Z ◁ₐ z.op r)

/-- Read on the displacement up to a chosen unit. -/
def Reads.disp (s : Reads d D B) (W : Width d) (u : s.z.Rˣ) (f : Param d → K0) :
    Mor (D ⊗ₒ B) (D ⊗ₒ B) :=
  s.z.op (↑u * s.z.seat.read (W.pull (minus d)) (fun t => f (t ∘ Sum.inr - t ∘ Sum.inl)))

end OAI.ArithmeticGeometry.Langlands.Script.Generic
