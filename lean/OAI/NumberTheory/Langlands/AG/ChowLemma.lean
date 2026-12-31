module

public import OAI.NumberTheory.Langlands.AG.Lyn
public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# Chow's lemma, cubical form (API)

Here a cube means a power of P¹; cubical means a closed subspace of a cube
(relative to a specified base).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {B X Y : Space k}

/-- Closed subspace of a cube over B. -/
def Cubical (f : X ⟶ B) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Cube n B), ClosedImm i ∧ i ≫ Cube.π n B = f

/-- A modification that is QP over the base. -/
structure ChowMod (f : X ⟶ B) (r : Y ⟶ X) : Prop where
  reduced : Reduced Y
  irreducible : IrreducibleSpace Y.Pt
  proper : Proper r
  surj : Function.Surjective (ptMap r)
  birational : ∃ (U : Space k) (j : U ⟶ X) (i : U ⟶ Y),
    OpenImm j ∧ DenseRange (ptMap j) ∧ IsPullback i (𝟙 U) r j
  proj : ProjMap r
  cubical : Cubical r
  quasiProj : QuasiProjMap (r ≫ f)
  qp (h : IsAffine B) (hf : FiniteType (toPt B)) : QP Y
  cubical_comp : Proper f → Cubical (r ≫ f)

class ChowLemma : Prop where
  modification {k : Type} [CommRing k] {X B : Space k}
    (hB : IsAffine B) (hX : Reduced X) (hi : IrreducibleSpace X.Pt)
    {f : X ⟶ B} (h : FiniteType f) (hs : Separated f) :
    ∃ (Y : Space k) (r : Y ⟶ X), ChowMod f r
  through {k : Type} [CommRing k] {X B : Space k}
    (hB : IsAffine B) {f : X ⟶ B} (h : Proper f) {K : CommAlgCat.{0} k}
    (hK : IsField K) (x : X K) :
    ∃ (Y : Space k) (r : Y ⟶ X) (y : Y K), Cubical r ∧ Cubical (r ≫ f) ∧ r.app y = x
  embed {k : Type} [CommRing k] {X B : Space k}
    (hB : IsAffine B) (hX : IsAffine X) {f : X ⟶ B} (h : FiniteType f) :
    ∃ (n : ℕ) (i : X ⟶ Cube n B), Immersion i ∧ i ≫ Cube.π n B = f
  properCube {k : Type} [CommRing k] (n : ℕ) (B : Space k) : Proper (Cube.π n B)
  projective {k : Type} [CommRing k] {X B : Space k}
    {f : X ⟶ B} (h : Cubical f) : ProjMap f

lemma Cubical.proper [ChowLemma] {f : X ⟶ B} (h : Cubical f) : Proper f :=
  (ChowLemma.projective h).proper
