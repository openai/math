module

public import OAI.NumberTheory.Langlands.DG.SeqExtend
public import OAI.NumberTheory.Langlands.Fractions.DGFractions

/-!
# Extension and uniqueness from sequence presentations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits


variable [RoofLaw] {R D : DGCat.{0}} [Stable R] [Stable D]
variable {P : Diag seq R → Prop} {j : Enh R D}

theorem Presents.up (h : Presents P j) (T : DGCat.{0}) [Stable T] : ScriptUP P j T := by
  have : Stable (Scripts P) := (seq ⤇ R).stable_full h.stable
  obtain ⟨c,e⟩ := h.fractions
  exact c.up h.stops e.isVerdier

end OAI.NumberTheory.Langlands.DG.seq
