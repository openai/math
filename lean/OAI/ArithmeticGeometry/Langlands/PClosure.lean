module

public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.QpBar

/-!
# Chosen lift from the p-adics
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open Analysis.Langlands NumberTheory.Langlands

/-- Embeddings for labelling local Hodge–Tate weights. For normalized local
fields these are the continuous embeddings into `QpBar`. -/
abbrev PEmbedding (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K] :=
  {τ : K →+* QpBar p // Isometry τ}

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]

theorem PEmbedding.resChar_eq (τ : PEmbedding p K) : (resChar K).val = p := by
  have := (resChar_eq_iff K ⟨p, Fact.out⟩).mpr (by
    rw [← τ.2.norm_map_of_map_zero (map_zero τ.1), map_natCast,
      ← map_natCast (algebraMap ℚ_[p] (QpBar p)), norm_algebraMap'']
    change ‖(p : ℚ_[p])‖ < 1
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  exact congrArg Subtype.val this

variable (K p) (h : (resChar K).val = p)

/-- A chosen lift of the embedding of the p-adic field to algebraic closures. -/
def pClosure : ClosureHom ℚ_[p] K :=
  ClosureHom.of (padicHom K (h ▸ norm_resChar K))

/-- Restriction to the p-adic absolute Galois group. -/
abbrev pGal : AbsGal K →* Gp p := (pClosure K p h).galMap.toMonoidHom

theorem isometry_pClosure : Isometry (pClosure K p h).base :=
  isometry_padicHom _ _

theorem finite_pClosure : (pClosure K p h).base.Finite := by
  let := normedAlgebraOfIsometry _ (isometry_pClosure K p h)
  exact LocalFld.finiteDimensional _ _

end OAI.ArithmeticGeometry.Langlands
