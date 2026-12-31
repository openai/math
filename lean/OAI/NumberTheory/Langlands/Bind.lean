module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip

/-! # Lattice binding of coefficient actions -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac

namespace FundamentalCurve.KEnd

variable {k R : Type} [Field k] [Ring R] [Algebra k R] {C : Ac.{0}}
  {s : k → (X : C) → Mor X X} {X : C}

/-- Isomorphism of a unit. -/
def iso (u : (KEnd s X)ˣ) : IsoA X X where
  hom := hom u.val
  inv := hom (u⁻¹ : (KEnd s X)ˣ).val
  hom_inv := by rw [← hom_mul, Units.inv_mul]; rfl
  inv_hom := by rw [← hom_mul, Units.mul_inv]; rfl

variable [KAction s] (ρ : R →ₐ[k] KEnd s X)

/-- Isomorphism obtained by a coefficient action. -/
def isoOf (u : Rˣ) : IsoA X X :=
  iso (Units.map ρ.toMonoidHom u)

@[simp] lemma isoOf_hom (u) : (isoOf ρ u).hom = hom (ρ u) := rfl

lemma isoOf_inv (u : Rˣ) : isoOf ρ u⁻¹ = (isoOf ρ u).symm := rfl

lemma isoOf_mul (u v : Rˣ) : isoOf ρ (u * v) = (isoOf ρ v).trans (isoOf ρ u) := by
  apply IsoA.ext
  simp only [isoOf_hom, IsoA.trans_hom, Units.val_mul, map_mul, Mor.mul_def]

end FundamentalCurve.KEnd

namespace ArithmeticIntersections.Arith

open FundamentalCurve
variable {k B : Type} [Field k] [Ring B] [Algebra k B] {R : Arith} (s : k →+* R.k)

lemma Bundle.map_scalar (X : R.Bundle) (a : k) :
    X.map X (tScalar (R.kEnd (s a)) X.obj) = R.genericScalar s a X.gen := by
  apply (X.map_eq_iff X).mpr
  erw [R.ηT.map_tScalar]
  exact tScalar_nat ..

namespace Form
variable {X : R.G}

lemma integral_genericScalar (L : Form X) (a : k) : L.Integral L (R.genericScalar s a X) :=
  ⟨_, L.rep.map_scalar ..⟩

variable {s} (ρ : B →ₐ[k] R.End s X)

/-- Coefficients binding two forms. -/
def binds (L M : Form X) : Submodule k B where
  carrier := {b | L.Integral M (KEnd.hom (ρ b))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq,map_add]
    exact Integral.add ha hb
  smul_mem' := by
    intro a b hb
    simp only [Set.mem_ofPred_eq,Algebra.smul_def,map_mul,AlgHom.commutes]
    exact Integral.seq hb (M.integral_genericScalar s a)

lemma unit_binds (u : Bˣ) (L M) :
    (u : B) ∈ binds ρ L M ↔ L.reframe (KEnd.isoOf ρ u) ≤ M :=
  (reframe_le_iff L M (KEnd.isoOf ρ u)).symm

end Form
end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
