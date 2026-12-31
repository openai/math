module

public import OAI.CategoryTheory.Langlands.Projection.TensorProjection
public import OAI.CategoryTheory.Langlands.Arrow
public import OAI.CategoryTheory.Langlands.ProlongationTensor
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Finite-width cohomology interface

Active abelian tensor category `V`, with horizontal category `H` embedded via `i`.
Rank claims separate, also comparison under embeddings on `H` and `V`.

`Γ w` is an **exact** complex-valued functor with horizontal projection
formula. No derived category. Two distinguished radices provide exact
complex-level Koszul sequences. Prolongation (`Prolongation H`) allows
complex terms of infinite rank. At positive widths the H⁰ on horizontals
returns an actual horizontal object, given explicitly by the input tape
tensored with that horizontal. This comparison is specified at complex level
via a map `lift` to the degree-zero component.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open CategoryTheory.Langlands

open scoped Ac
open Arrow Prolongation

/-- Width tapes (in the horizontal category) with radix arrows.
Only used for positive widths. -/
structure CohomTape (H : Ac) where
  T : {w : ℝ} → 0 < w → H
  rad : Nat.Primes → ∀ {u v} (hu : 0 < u) (hv : 0 < v), Mor (T hu) (T hv)

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Tensor V]

/-- Horizontal coefficients for complexes. -/
@[instance_reducible]
def Cohom.coeff (H : Ac.{0}) [Abel H] [Measured H] [Tensor H] [TensorMeasured H] :
    TFun H (Arrow (Prolongation H)) :=
  (incT H).seq (Arrow.shape.constT _)

structure Cohom (i : TFun H V) (t : CohomTape H) where
  Γ : ℝ → AF V (Arrow (Prolongation H))
  pf : ∀ w, Projection i (Cohom.coeff H) (Γ w)
  rad : Nat.Primes → ∀ u v, AT (Γ u) (Γ v)
  lift : ∀ {w} (hw : 0 < w) A, Mor (inc H (t.T hw ⊗ₒ A)) (src (Γ w (i A)))

namespace Cohom

variable {i : TFun H V} {t : CohomTape H} (c : Cohom i t)

@[instance_reducible]
def H0 (w : ℝ) : AF V (Prolongation H) := (c.Γ w).seq ker

@[instance_reducible]
def H1 (w : ℝ) : AF V (Prolongation H) := (c.Γ w).seq coker

@[instance_reducible]
def rad0 (p : Nat.Primes) (u v : ℝ) : AT (c.H0 u) (c.H0 v) :=
  (c.rad p u v).post ker

@[instance_reducible]
def rad1 (p : Nat.Primes) (u v : ℝ) : AT (c.H1 u) (c.H1 v) :=
  (c.rad p u v).post coker

structure Good [Abel V] (used : Set Nat.Primes) : Prop where
  exact : ∀ w, (c.Γ w).Exact
  rad_refl : ∀ ⦃p⦄, p ∈ used → ∀ u X, (c.rad p u u).app X = aid _
  rad_trans : ∀ ⦃p u v w⦄, p ∈ used → u ≤ v → v ≤ w → ∀ X,
    (c.rad p u v).app X ≫ₐ (c.rad p v w).app X = (c.rad p u w).app X
  rad_comm : ∀ ⦃p q u v w z⦄, p ∈ used → q ∈ used → u ≤ v → u ≤ w → u+z=v+w → ∀ X,
    (c.rad p u v).app X ≫ₐ (c.rad q v z).app X = (c.rad q u w).app X ≫ₐ (c.rad p w z).app X
  rad_pf : ∀ ⦃p u v⦄, p ∈ used → u ≤ v →
    (c.pf u).Compatible (c.pf v) (c.rad p u v)
  lift_monic : ∀ ⦃w⦄ (hw : 0 < w) A, (c.lift hw A).Monic
  lift_exact : ∀ ⦃w⦄ (hw : 0 < w) A, ExactA (c.lift hw A) (d (c.Γ w (i A)))
  lift_natural : ∀ ⦃w⦄ (hw : 0 < w) ⦃A B⦄ (f : Mor A B),
    (inc H).map (t.T hw ◁ₐ f) ≫ₐ c.lift hw B =
      c.lift hw A ≫ₐ src.map ((c.Γ w).map (i.map f))
  lift_pf : ∀ ⦃w⦄ (hw : 0 < w) A B,
    ((incT H).mul (t.T hw ⊗ₒ A) B).hom ≫ₐ (inc H).map (tAssoc _ _ _).hom ≫ₐ
      c.lift hw (A ⊗ₒ B) =
    c.lift hw A ▷ₐ inc H B ≫ₐ src.map ((c.pf w).move (i A) B).hom ≫ₐ
      src.map ((c.Γ w).map (i.mul A B).hom)
  lift_rad : ∀ ⦃p u v⦄, p ∈ used → ∀ (hu : 0 < u) (h : u ≤ v) A,
    (inc H).map ((t.rad p hu (hu.trans_le h)) ▷ₐ A) ≫ₐ c.lift (hu.trans_le h) A =
      c.lift hu A ≫ₐ src.map ((c.rad p u v).app (i A))

/-- Koszul sequences for two radices. -/
def Koszul (p q : Nat.Primes) : Prop :=
  ∀ ⦃u v w z⦄, u ≤ v → u ≤ w → u + z = v + w → ∀ X, ShortExactA
    (bip.lift ((c.rad p u v).app X) ((c.rad q u w).app X))
    (bip.desc ((c.rad q v z).app X) (-((c.rad p w z).app X)))

end Cohom
end OAI.NumberTheory.Langlands.FundamentalCurve
