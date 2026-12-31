module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.PositiveDeterminant
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.BlochKato.WeightClosure
import OAI.ArithmeticGeometry.Langlands.FiltrationClosure

/-!
# Positive weights: character expansion and determinant

Final statements. See `Mixed.Final` for splitting statements.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Positive

open ArithmeticGeometry.Langlands

open scoped Period.Canonical
open FRep

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime]

/-- pos:thm:characters (in arbitrary number field, for any geometric
class function). -/
theorem pos_characters {f : AbsGal F → QpBar p} (hf : GeoClass f) :
    ∃ h : FiniteTranslates f,
      (translateRep h).Geometric ∧ (translateRep h).Semisimple ∧
        ∃ (s : Finset (Irr (QpBar p) (AbsGal F))) (C : Irr (QpBar p) (AbsGal F) → QpBar p),
          (∀ i ∈ s, i.out.Simple ∧ i.out.Geometric ∧
            i.out.IsSubquotient (translateRep h)) ∧
          ∀ g, f g = ∑ i ∈ s, C i * i.out.char g := by
  have := geoAPI
  have := weightFiltrationTheory
  obtain ⟨t, geo, ss, s, C, hs, e⟩ := characters hf
  exact ⟨t, geo, ss, s, C, fun i hi =>
    ⟨i.simple_out, (hs i hi).2, (mem_factors _ _).mp (hs i hi).1⟩, e⟩

/-- pos:determinant and pos:translates. -/
theorem pos_determinant {X : FRep (QpBar p) (AbsGal F)} (hx : X.Geometric) :
    Determinant (tautological X) := by
  have := geoAPI
  have := weightPurity
  have := weightFiltrationTheory
  have := PNT.frobeniusDensity
  exact determinant hx

end OAI.NumberTheory.Langlands.BlochKato.Positive
