module

public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Hom
import OAI.NumberTheory.Langlands.BlochKato.Price.Chain

/-!
# Extending successively for a set of requests
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open Filter
open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I}

namespace Room

variable [UltraAPI]

/-- Well-order a set of requests and extend a room successively. The
extension relation should preserve widths and be inherited by
ultralimits. The step lemma should discharge one request stably. -/
theorem successive (ne : s.Nonempty) (C : Room k s)
    (rel : Room k s → Room k s → Prop)
    (refl : ∀ D, rel D D)
    (trans : ∀ {D E F}, rel D E → rel E F → rel D F)
    (map : ∀ {D E}, rel D E → Nonempty (D.Hom E))
    (limit : ∀ {J : Type} (U : Ultrafilter J) (D : J → Room k s)
      (E : Room k s), Ultra.Limit U D E → ∀ A, (∀ᶠ j in U, rel A (D j)) → rel A E)
    {T : Type} (goal : T → Room k s → Prop)
    (step : ∀ t D, rel C D → ∃ E, rel D E ∧ ∀ F, rel E F → goal t F) :
    ∃ D, rel C D ∧ ∀ t, goal t D := by
  -- A small linear chain of extensions has an upper bound.
  have upper {J : Type} [LinearOrder J] (D : J → Room k s)
      (ext : ∀ i, rel C (D i)) (chain : ∀ i j, i < j → rel (D i) (D j)) :
      ∃ E, rel C E ∧ ∀ i, rel (D i) E := by
    rcases isEmpty_or_nonempty J with h|h
    · exact ⟨C, refl _, isEmptyElim⟩
    let U : Ultrafilter J := .of atTop
    obtain ⟨E, ⟨L⟩⟩ := UltraAPI.limit ne U D (by
      intro a ha b hb
      exact ⟨_, Eventually.of_forall fun i =>
        ((map (ext i)).some.width (by simp [Set.insert_subset_iff, ha, hb])).le⟩)
    refine ⟨E, limit U D E L C (Eventually.of_forall ext), fun i =>
      limit U D E L (D i) (Ultrafilter.of_le _ ?_)⟩
    filter_upwards [eventually_ge_atTop i] with j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact refl _
    · exact chain i j lt
  let : LinearOrder T := IsWellOrder.linearOrder WellOrderingRel
  have wf : WellFounded ((· < ·) : T → T → Prop) :=
    IsWellOrder.wf (r := WellOrderingRel)
  exact in_order wf (fun _ => rel C) rel goal trans
    (fun _ _ => upper)
    (by
      intro t D x
      obtain ⟨E, h, g⟩ := step t D x
      exact ⟨E, trans x h, h, fun F _ => g F⟩)

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
