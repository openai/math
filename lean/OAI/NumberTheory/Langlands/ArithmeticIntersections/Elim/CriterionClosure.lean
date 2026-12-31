module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Criterion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Ceiling
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Call
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Upper

/-!
# Conclusion of the lexicographic optimization
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type} {A B : C}
variable {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
variable {T : ∀ t, Trial S I (W t)} {t : Ω} {b : Book (T t)}


private theorem Ceiling.retains (h : Ceiling T b.score) (o : Optimizable T) :
    (T t).Retains h.optimal.retained where
  seed i := h.optimal.retained_read (.seed i)
  profit_eq := h.optimal.profit_eq
  full := {
    independent := h.independent o
    denseRat := h.optimal.denseRat
    upper := by
      intro A B x y J K _ _
      refine (T t).price.restrict_upper h.optimal.retained.incl x y J K
        (h.optimal.profit_eq x J) (h.optimal.profit_eq y K) ?_
      apply (T t).price.upper_closure x y b.read b.read (h.upper_read o x y) <;>
        exact (CutTilt.uses_refMap ..).mpr (fun r _ =>
          (show b.Retained (h.optimal.retained.incl r.2) from r.2.property).closure_read)
  }

/-- Conditioning criterion. -/
public theorem criterion : Criterion where
  exists_full T h := by
    obtain ⟨t, b, hc⟩ := h.exists_ceiling
    exact ⟨t, _, _, hc.retains h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
