module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.SameAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.KLV
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Comparison
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Vertical
import OAI.NumberTheory.Langlands.BlochKato.GCC.Sameness.Construct
import OAI.NumberTheory.Langlands.BlochKato.GCC.Orbit
import OAI.NumberTheory.Langlands.DualBridge
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Same assuming KLV
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

open Sameness

private lemma isometry (H : Type) [Group H] [TopologicalSpace H] : IsometryRule H := by
  intro X Y h
  rw [← URep.cl_eq_iff_isometric, URep.cl_eq_iff,
    X.rep_UNITARY.semisimple.iso_iff_char_eq Y.rep_UNITARY.semisimple,
    X.char_rep, Y.char_rep]
  exact funext h

theorem same [KLV] : Same where
  align G P _ _ _ _ t prep r h := by
    obtain ⟨D, rfl⟩ := framing r h
    choose d hd using fun x => exists_price D x t (isometry G.ker)
    have rel : Relative P := fun _ _ => Roof.relative
    have rates : Rates D (fun f x => d x f) := rates_of_prices hd rel
    exact rates.align prep

end OAI.NumberTheory.Langlands.BlochKato.GCC
