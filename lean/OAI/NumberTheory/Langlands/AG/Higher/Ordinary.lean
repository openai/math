module

public import OAI.NumberTheory.Langlands.AG.Higher.Chains
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.Length
public import OAI.NumberTheory.Langlands.AG.DimensionDegree
public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.QC.Sec.TensorSec

/-!
# Ordinary higher Chow: interface

Ordinary rational higher Chow groups represented as homology of the
cycle tape on ordinary quasi-projective schemes. Specify *exactly*
the face maps (on admissible cycles): cut by one coordinate. At a
point y of the facet with the new target dimension, coefficient is
length (including 0 off the support), at the corresponding point of
the ambient space, of the reduced cycle structure sheaf modulo that
coordinate. We express the cokernel via a short exact sequence of
quasi-coherent sheaves. On the middle term the tensor factor is the
unit. Also specify proper pushforward. These specifications don't
mention any perfected Chow choices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {n : ℕ}

def coord (X : Space k) (j : Fin n) : (QC.unit (pad X n)).Sec :=
  ⟨fun x => x.2.val j, by rintro _ _ _ _ _ rfl; rfl⟩

namespace Book

/-- Required properties of the ordinary Bloch complex with rational
coefficients; face lengths and proper push weight determine all maps. -/
structure Ordinary (B : Book k) : Prop where
  qp (X : Space k) [QP X] (n : ℕ) : QP (pad X n)
  face_closed (X : Space k) [QP X] {n : ℕ} (j : Fin (n+1)) :
    ClosedImm (rush X j.succAbove)

  -- Side conditions concerning dimension, local rings, and the point sheaf.
  geometry (X : Space k) [QP X] (x : X.Pt) :
    dimCl x ≠ ⊤ ∧ IsStalk x (stalkPoint x) ∧
    ClosedImm (redPt x).ι ∧ Reduced (redPt x).space ∧
    Set.range (ptMap (redPt x).ι) = closure {x} ∧ QC.HasPush (redPt x).ι

  laws (X : Space k) [QP X] (i : ℤ) : (B.tape X i).Laws

  face_chain {X : Space k} [QP X] (i : ℤ) {n : ℕ} (j : Fin (n+1)) {z} :
    z ∈ chain X i (n+1) → B.face X j z ∈ chain X i n

  face_length {X : Space k} [QP X] {i : ℤ} {n : ℕ}
      (j : Fin (n+1)) {x} (hx : Ready (X:=X) (n:=n+1) i x) :
    ∃ (M : QC (pad X (n+1))) (b : _ ⟶ M),
      SEPair ((coord X j).right (pointSheaf x)) b ∧
      ∀ y : (pad X n).Pt, iDim y = i+n-1 →
        ∃ m : ℕ, M.stalkLength (ptMap (rush X j.succAbove) y) = m ∧
          (B.face X j (Cy.gen x)) y = m

  map {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} :
    Proper f → ∀ i, (B.tape X i).Map (B.tape Y i) (B.send f)
  push_degree {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (hf : Proper f)
      (n : ℕ) (x : (pad X n).Pt) :
    B.send f n (Cy.gen x) = (ptDegree (along f n) x : ℚ) •
      Cy.gen (ptMap (along f n) x) ∧
    (0 < ptDegree (along f n) x ↔ iDim (ptMap (along f n) x) = iDim x)
  radicial {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
      {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (hf : PerfectEquiv p f) (i : ℤ) :
    Proper f ∧ (B.tape X i).Bij (B.tape Y i) (B.send f)

end Book
