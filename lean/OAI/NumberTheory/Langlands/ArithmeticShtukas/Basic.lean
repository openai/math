module

public import OAI.NumberTheory.Langlands.Offset
public import OAI.NumberTheory.Langlands.SatakeDefs

/-!
# Basic data for the determinant construction

These are the properties of a cusp vector actually needed, with
normalizations for P5 ss:labels. The coefficient function is denoted
`Φ`. Roots are only used where the rational prime doesn't divide `b`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.MeasureTheory Filter MGL Topology
open scoped ComplexConjugate

/-- The last parameter is the actual level; `b` pins which primes have root data.
`Basic F n b` uses **principal** level at `b`.
Keeping the last parameter general is useful for working directly with the
geometry in P4, where the two levels needn't coincide. The main theorem
about determinant construction can still use the principal setting. -/
structure Basic (F : Type) [Field F] [NumberField F] (n b : ℕ)
    (U₀ : Subgroup (MGL n (Adele F)) := levelK n F b) where
  Φ : AutoSpace n F → ℂ
  roots : FinPlace F → Multiset ℂ
  continuous : Continuous Φ
  vanish : Tendsto Φ (cocompact _) (𝓝 0)
  level : ∀ (d) {k : MGL n (Adele F)}, k ∈ U₀ → Φ (k • d) = Φ d
  norm : (∫ d, conj (Φ d) * Φ d ∂markMeasure n F) = 1
  card {v} : ¬ (v : FinPlace F).p.val ∣ b → (roots v).card = n
  nonzero {v} : ¬ (v : FinPlace F).p.val ∣ b → 0 ∉ roots v
  unitary {v} : ¬ (v : FinPlace F).p.val ∣ b → (roots v).map conj = (roots v).map (·⁻¹)
  hecke {v : FinPlace F} (hv : ¬ v.p.val ∣ b) (r : ℕ) (hr : r ≤ n) (d : AutoSpace n F) :
    ∑ c : Satake.Cell n v.Comp r, Φ ((single v.toPlace c.rep)⁻¹ • d)
      = Satake.eigen n v.Comp (roots v) r * Φ d

namespace Basic

variable {F : Type} [Field F] [NumberField F] {n b : ℕ}
  {U₀ : Subgroup (MGL n (Adele F))} (B : Basic F n b U₀)

def correlation (u : Offset n F) : ℂ :=
  ∫ d, conj (B.Φ d) * B.Φ ((Offset.adel u)⁻¹ • d) ∂markMeasure n F

lemma correlation_one : B.correlation 1 = 1 := by
  simp only [correlation, map_one, inv_one, one_smul]
  exact B.norm

/-- Normalizing coefficient at a patch of offsets. -/
def coeff (U : Set (Offset n F)) : ℂ :=
  ∫ u in U, B.correlation u ∂Offset.Haar n F U₀

/-- The condition of P5 lem:offset-integral. -/
structure GoodPatch (U : Set (Offset n F)) : Prop where
  one_mem : 1 ∈ U
  isOpen : IsOpen U
  compact : IsCompact (closure U)
  frontier : Offset.Haar n F U₀ (frontier U) = 0
  re : (Offset.Haar n F U₀).real U / 2 < (B.coeff U).re

variable {B} {U : Set (Offset n F)}

lemma GoodPatch.coeff_ne (h : B.GoodPatch U) : B.coeff U ≠ 0 := by
  have pos : 0 < (B.coeff U).re := lt_of_le_of_lt (by positivity) h.re
  intro e
  exact pos.ne' (by rw [e]; rfl)

end Basic
end OAI.NumberTheory.Langlands.ArithmeticShtukas
