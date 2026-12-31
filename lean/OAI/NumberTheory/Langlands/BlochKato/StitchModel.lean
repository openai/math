module

public import OAI.NumberTheory.Langlands.BlochKato.Stitch
public import OAI.NumberTheory.Langlands.BlochKato.Section.ExternalFrame
public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-!
# Stitched square models

Each stitch is a panel with scalar ages, the full stitch a meet of
these changes inside free.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F]
  {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]
  (X : External F E) (H : External.Standard E)

namespace Stitch
variable (l : Stitch G E)

/-- Frame panel. -/
def model : F.Model :=
  (X.framer l.frame H).panel (fun j => -B.rel (l.f j))

lemma val_model :
    (l.model X H).val =
      ⨆ j, F.scalar (B.rel (l.f j)) ⊓ X.inc (l.frame.cell j) := by
  rw [model, Framer.val_panel]
  simp only [neg_neg]
  rfl

lemma Valid.le_free {l : Stitch G E} (h : l.Valid) : l.model X H ≤ F.free := by
  rw [model, ← (X.framer l.frame H).panel_zero]
  exact Framer.panel_mono _ (fun j => neg_nonpos.mpr (B.rel_nonneg.mpr (h.age_nonneg j)))

end Stitch

namespace Stitches
variable (l : Stitches G E)

/-- Stitch pattern model. -/
def model : F.Model :=
  Finset.univ.inf' Finset.univ_nonempty (fun j : Option l.ι =>
    j.elim F.free fun a => (l.pin a).model X H)


lemma core_le_model {x : F} :
    x ≤ (l.model X H).val ↔
      x ≤ F.scalar 0 ∧ ∀ i, x ≤ ((l.pin i).model X H).val := by
  have aux {s : Finset (Option l.ι)} (hs : s.Nonempty) (m : Option l.ι → F.Model) :
      x ≤ (s.inf' hs m).val ↔ ∀ i ∈ s, x ≤ (m i).val := by
    classical
    induction hs using Finset.Nonempty.cons_induction with
    | singleton => simp
    | cons _ _ _ hs ih => rw [Finset.inf'_cons hs, Fam.Model.val_inf, le_inf_iff, ih]; simp
  rw [model, aux]
  simp [Option.forall]

lemma le_model {x : F.Model} :
    x ≤ l.model X H ↔ x ≤ F.free ∧ ∀ i, x ≤ (l.pin i).model X H := by
  simp only [Fam.Model.le_def, core_le_model, Fam.val_free]

lemma le_free : l.model X H ≤ F.free := ((l.le_model X H).mp le_rfl).1

lemma val_model :
    (l.model X H).val = F.scalar 0 ⊓ ⨅ i, ((l.pin i).model X H).val :=
  eq_of_forall_le_iff fun _ => by rw [core_le_model, le_inf_iff, le_iInf_iff]

end Stitches
end OAI.NumberTheory.Langlands.BlochKato
