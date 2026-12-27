module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Here

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

/-!
# Wide rectangle layout

Useful for comparing scalar extensions.
-/

namespace BSD.P2

variable {A P S : Type*}
variable [AddCommGroup P] [PartialOrder P] [Controls P] [Mass P ℝ]
variable [AddCommGroup S] [PartialOrder S] [Controls S] [Mass S ℝ] [SeamFlip S]
variable {r : P}

variable (A S) in
def WideRectLayout (hr : 0 ≤ mass r) : Layout A P S r :=
  (LocalLayout A S r).cut (fun D => D.seam = 0 ∧ ∀ i, 0 ≤ D.width i)
    ⟨rfl, by simpa only [Twist.width_base] using fun _ => hr⟩ (by
      intro D E _ _ hd h k
      exact ⟨by rw [Twist.boxplus_seam, h.1, k.1, add_zero],
        Twist.boxplus_width_nonneg h.2 k.2 hd⟩)

variable (hr : 0 ≤ mass r)

lemma wideRect_le_rect : WideRectLayout A S hr ≤ RectLayout A S r :=
  Layout.le_cut Layout.cut_le (fun _ h => h.2.1)

lemma wideRect_le_wideNull [Nulls S] :
    WideRectLayout A S hr ≤ WideNullLayout A S hr :=
  Layout.le_cut Layout.cut_le (fun _ h => ⟨Twist.null_of_seam_eq_zero h.2.1,h.2.2⟩)

lemma wideRect_le_wide [Nulls S] [Apart S] [IsOrderedAddMonoid S] :
    WideRectLayout A S hr ≤ WideLayout A S hr :=
  (wideRect_le_wideNull hr).trans (wideNull_le_wide hr)

variable (S) in
lemma Box.good_wide (D : Box A r) (h : ∀ i, 0 ≤ mass (D i)) :
    (WideRectLayout A S hr).Good (D.twist S) := by
  refine ⟨?_,rfl,?_⟩
  · change ((D.twist S).live r).Finite; simpa using D.finite_live
  · simpa [Box.twist] using h

namespace Twist
variable {I : Type*} [Finite I]

lemma on_wideRect (k : I ↪ A) {D : Twist I P S} (h : D.seam = 0) (hw : 0 ≤ D.width) :
    (WideRectLayout A S hr).On (Set.range k) (D.inflate r k) := by
  have s := live_inflate_subset r k D
  refine ⟨⟨(Set.finite_range k).subset s, by simp [h], fun a => ?_⟩,s⟩
  by_cases ha : a ∈ Set.range k
  · rcases ha with ⟨i,rfl⟩; simpa using hw i
  · simpa [ha] using hr

variable [ControlsFlip S] [ControlsMass P] [ControlsMass S]
variable {ι : Type} {b : Log.Budget ι}

lemma fits_wideRect (k : ι → I ↪ A) {D : Twist I (Ctrl b.u P) (Ctrl b.u S)}
    (h : D.seam = 0) (hw : 0 ≤ D.width) :
    (WideRectLayout A S hr).Fits b (fun i => Set.range (k i))
      (fun i => (D.eval i).inflate r (k i)) := by
  have l := fits_rect k r h
  exact ⟨⟨l.fam.1,fun i => (on_wideRect hr _ (by simp [h])
    (fun a => by simpa using hw a i)).good.2⟩,l.span⟩

end Twist
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
