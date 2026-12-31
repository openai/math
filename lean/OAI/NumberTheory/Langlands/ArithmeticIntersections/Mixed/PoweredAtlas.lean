module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Powered
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Viewpoint
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Active atlases on powered paired stages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith First
open scoped Ac

namespace Hub

open CategoryTheory.Langlands

variable {R : Arith}

private theorem natural {A B C X Y : R.Bundle} (e : IsoA C.obj (A.tensor B).obj) (f : Mor X.obj Y.obj) :
    C.obj ◁ₐ f ≫ₐ (openCoverIso A B C Y e).hom =
      (openCoverIso A B C X e).hom ≫ₐ A.obj ◁ₐ B.obj ◁ₐ f := by
  change _ ≫ₐ e.hom ▷ₐ _ ≫ₐ (tAssoc _ _ _).hom =
    (e.hom ▷ₐ _ ≫ₐ (tAssoc _ _ _).hom) ≫ₐ _
  rw [Mor.seq_assoc, ← tAssoc_nat₃, raₐ% wl_seq_wr]
  exact ((raₐ% wr_seq_wl e.hom f) _).symm

variable {x y : Hub R} {K : Set GField} (e : x.SlotIso y K) (I : Ribbon R.B)

/-- Tensor the slot isomorphism across atlas. -/
abbrev SlotIso.chart (c : ℝ) :
    SlotIso (x.atlas I c) (y.atlas I c) K :=
  e.zoom _ _

/-- Naturality of width comparison under this identification. -/
theorem SlotIso.square (a b : ℝ) :
    (e.chart I (a+b)).iso.hom ≫ₐ (y.atlasIso I a b).hom =
      (x.atlasIso I a b).hom ≫ₐ (I.bun (-a)).obj ◁ₐ (e.chart I b).iso.hom :=
  natural (X := x.X) (Y := y.X) _ e.iso.hom

end Hub

/-- Combined-stage corollary. Begin with any simultaneous system
(with spindle s). At any paired stage we get both:
* direct paired scalar diagram (`DiagramOn`);
* choose the active family by atlasing from
  `((s.zoom 0 Z).hub w)` using the ribbon. Each atlas member
  is itself on another zoomed spindle (see `Hub.atlas_eq`), so
  features such as blade can be read by zooming the simultaneous data.
  By the `SlotIso`, this active family on the stage labels is still
  built from the *same* paired tape: amplify by Y then atlas
  (coherent slot identification via `SlotIso.chart`, `.square`).
  Here the comparison concerns slots only; no index assertion.
-/
theorem Viewpoint.powered_stages (v : Viewpoint) (p : PoweredAPI)
    (B : Base) [B.Valid] (o : OrdFrame) (T : PlaceTower)
    {s : Spindle B.R} (hs : s.Valid B.pal Set.univ 1) :
    ∃ M : Machine o T, M.Offer B ∧
      ∀ (k : ℕ) (w : ℝ), 0 < w →
        ∃ x : Hub B.R, OnStage B M k w x ∧ DiagramOn B x (.Iic (T.K k)) w ∧
          ∃ Y Z : B.R.Bundle, Y.Neutral ∧ Y.rank = 1 ∧ Z.Neutral ∧ Z.rank = 1 ∧
            Nonempty (Hub.SlotIso (x.amp Y) ((s.zoom 0 Z).hub w) (.Iic (T.K k))) := by
  obtain ⟨M, offer, h⟩ := v.stages B o T
  refine ⟨M, offer, ?_⟩
  intro k w hw
  obtain ⟨x, stage, diagram⟩ := h k w hw
  exact ⟨x, stage, diagram, p.identify hw diagram.1.works hs⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
