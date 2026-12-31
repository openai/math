module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.DimensionDefs
public import OAI.NumberTheory.Langlands.AG.SpaceRed
public import OAI.NumberTheory.Langlands.AG.ImIdeal
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Testing point classes (API) -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open CategoryTheory NumberTheory.Langlands.AG Space

variable {K : Type} [Field K] {X P : Space ℤ}

/-- A proper test scheme over X, admitting a map to P with control
of the pulled-back ideal of a specified point v. -/
structure TestChart (s : X ⟶ spec K) (r : P ⟶ spec K) (v : spec K ⟶ P) where
  Y : Space ℤ
  p : Y ⟶ X
  f : Y ⟶ P
  over : p ≫ s = f ≫ r
  proper : Proper (p ≫ s)
  reduced : Reduced Y
  irreducible : IrreducibleSpace Y.Pt
  dim_eq : dim Y = dim X
  dominant : DenseRange (ptMap f)
  W : Space ℤ
  j : W ⟶ P
  open_j : OpenImm j
  contains : Set.range (ptMap v) ⊆ Set.range (ptMap j)
  U : Space ℤ
  i : U ⟶ Y
  a : U ⟶ W
  sq : IsPullback i a f j
  finite : FiniteMap a
  etale : Etale a
  surj : Function.Surjective (ptMap a)
  open_x : OpenImm (i ≫ p)
  iso_x : IsPullback i (𝟙 _) p (i ≫ p)
  n : ℕ
  x : Fin n → (spec K ⟶ X)
  section_x (t : Fin n) : x t ≫ s = 𝟙 _
  inj_x : Function.Injective x
  through (t : Fin n) : ∃ y : spec K ⟶ U, y ≫ i ≫ p = x t ∧ y ≫ i ≫ f = v
  image_ideal : (imIdeal v).pull f = ∏ t, (imIdeal (x t)).pull p

class TestChartAPI : Prop where
  projective {K : Type} [Field K] [IsAlgClosed K] {X : Space ℤ}
    {s : X ⟶ spec K} (hp : Proper s) (hr : Reduced X) (hi : IrreducibleSpace X.Pt)
    {d : ℕ} (hd : dim X = d) {ι : Type} [Finite ι] (hc : Nat.card ι = d + 1)
    {v : spec K ⟶ ProjSpace (spec K) ι} (hv : v ≫ ProjSpace.π _ _ = 𝟙 _) :
    Nonempty (TestChart s (ProjSpace.π _ _) v)
  refine {K : Type} [Field K] {X Y U : Space ℤ}
    {s : X ⟶ spec K} (hs : FiniteType s) (hr : Reduced X) (hi : IrreducibleSpace X.Pt)
    {f : Y ⟶ X} (hf : FiniteType f)
    {j : U ⟶ X} (ho : OpenImm j) (hne : Nonempty U.Pt)
    {i : U ⟶ Y} (sq : IsPullback i (𝟙 _) f j) :
    ∃ (Z : Space ℤ) (k : Z ⟶ Y), ClosedImm k ∧ Reduced Z ∧ IrreducibleSpace Z.Pt ∧
      dim Z = dim X ∧ ∃ a : U ⟶ Z, IsPullback a (𝟙 _) (k ≫ f) j

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
