module

public import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Spans
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Basic

/-!
# Vertical rectangles and generators of cones

A raised rectangle equals intersection with the up-image due to tightness.
Cones are spans (`C14.Spans`) and one can map generators even when
tensoring.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Duo

open Sheet Coh Arr Ob Cut

variable {W : Coh} [W.Here] {d : ℕ} {Λ : Type}
variable {V : Vt W d Λ} {H : Hz W d Λ}

attribute [wt_fwd] Vt.Good.drum
attribute [wt] Hz.Good.le

namespace Vt.Good

variable (hv : V.Good)
include hv

lemma stable (r x B) : V.D.Stable B (V.rect r x B) :=
  let ⟨_,h⟩ := hv.stitched r x
  h.stable B

@[wt] lemma rect_le (r x B w) :
    V.rect r x B w ≤ (W.H (V.D.S B w)).full :=
  ((hv.stable r x B).regular w).le

lemma raised_le_rect {A B : Box} (h : A ≤ B) (r x w) :
    V.raised r x A B w ≤ V.rect r x B w :=
  let ⟨_,u⟩ := hv.stitched r x
  u.up h w

variable [BackAPI]

@[wt] lemma raised_le (r x A B w) :
    V.raised r x A B w ≤ (W.H (V.D.S B w)).full := by
  unfold raised
  wt

lemma raised_self (r x A w) :
    V.raised r x A A w = V.rect r x A w := by
  rwₒ [raised, hv.drum.up_self, map_id]
  exact inf_eq_left.mpr (hv.rect_le ..)

lemma map_up_raised {A B C} (a : A ≤ B) (b : B ≤ C) (r x w) :
    (V.D.up B C w).map (V.raised r x A B w) = V.raised r x A C w := by
  rw [raised, raised, ← map_comp, hv.drum.up_comp b a]

omit [BackAPI] in
lemma raised_inf {A B : Box} (a : A ≤ B) (r x w) :
    V.raised r x A B w = (V.D.up A B w).im ⊓ V.rect r x B w := by
  rw [raised, ← map_comap, hv.tight r x a]

lemma raised_mono {A B C : Box} (a : A ≤ B) (b : B ≤ C) (r x w) :
    V.raised r x A C w ≤ V.raised r x B C w := by
  rw [← hv.map_up_raised a b]
  exact map_mono _ (hv.raised_le_rect a ..)

end Vt.Good

variable [AddCommGroup Λ] [BackAPI]

lemma cone_spans (hv : V.Good) (hh : H.Good) (g e k B w) :
    Spans (cone V H g e k B w) (fun P =>
      ∀ A r x y, A ≤ B → Allows e k A x y → P (V.raised r x A B w * H.rect (r+g) y)) := by
  unfold cone
  refine (Spans.sSup ?_).iff (fun P _ => ?_)
  · refine ⟨(W.H (V.D.S B w * H.E)).full, ?_⟩
    rintro _ ⟨_,_,_,_,_,_,rfl⟩
    wt
  · simp only [Set.mem_ofPred_eq, forall_exists_index, and_imp]
    exact ⟨fun h _ _ _ _ a b => h _ _ _ _ _ a b rfl, by rintro h _ A r x y a b rfl; exact h A r x y a b⟩

lemma cone_le_full (hv : V.Good) (hh : H.Good) (g e k B w) :
    cone V H g e k B w ≤ (W.H (V.D.S B w * H.E)).full := by
  refine (cone_spans hv hh g e k B w).le ?_
  intros; wt

end OAI.NumberTheory.BSD.RADCOM.C14.Duo
