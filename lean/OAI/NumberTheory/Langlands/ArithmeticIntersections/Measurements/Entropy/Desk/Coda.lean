module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Lyre
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Pipes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Treasury
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Record

/-!
# From a venue to a lyre
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy


namespace Desk

open ArithmeticGeometry.Langlands

open _root_.Filter MeasureTheory _root_.NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false


open Diptych _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

theorem lyre_of_venue [VerticalSystem] [SaveAPI] [DigitLaws] [BoxBranchAPI]
    [PNT.PrimeTheorem] (U : Venue) : LyreExists := by
  let := Observer.standard
  let F : GField := ⊥
  have hd : F.d = 1 := by
    let e : (⊥ : LField) ≃ₐ[ℚ] ℚ := AlgEquiv.ofRingEquiv (f := LField.botEquiv)
      LField.botEquiv.toRingHom.toRatAlgHom.commutes
    exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)
  let P : Palette := ⟨⟨F,RingOfIntegers.basis F⟩,AlgEquiv.refl⟩
  let V := { U with fields := {P.F} }
  have land : P.F ∈ V.fields := Set.mem_singleton _
  have s : Selection (V := V) (special {P}) := selection_special _
  obtain ⟨_,k,_⟩ := (pricing_of_venue V).fund ∅ Empty.elim (fun i => i.elim) _ s false
  let T := s.teller k
  refine ⟨_, arias.lower P.toGrid, ?_⟩
  rw [← show (P.d : ℝ) = 1 by exact_mod_cast hd]
  exact ⟨arias.model T P .plus land (stocked_special _ P (Set.mem_singleton _)) verticalContact (Rain.basic hd),
    T.lyre P .plus hd land (Rain.basic hd) (fun _ => Clear.basic hd)⟩

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
