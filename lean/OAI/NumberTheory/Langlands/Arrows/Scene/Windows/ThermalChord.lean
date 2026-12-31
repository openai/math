module

public import OAI.NumberTheory.Langlands.HorizontalCategory
public import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Horizontal actions on thermal prefixes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows
open scoped Ac

variable {C : Ac.{0}} {S : Scene C} (W : S.Windows)

def chord (h : ℝ) (X : W.HC) (a : ℝ) : Sb (W.eval h X) :=
  W.drop (min a h) h 0 ⊤

variable {a h k : ℝ} {X Y : W.HC}

lemma read_rise (le : a ≤ h) (u : Sb (W.eval a X)) :
    W.read h (W.drop a h 0 u) = W.read a u := by
  rw [W.read_drop (.rise le), neg_zero, shift_zero,
    sup_eq_left.mpr (W.read_nonneg a u)]

lemma read_chord (X : W.HC) (a h : ℝ) :
    W.read h (W.chord h X a) = S.anchor _ (max 0 (min a h)) := by
  rw [chord, W.read_rise (min_le_right ..), W.read_top]

lemma chord_mono (X : W.HC) (h) : Monotone (W.chord h X) := by
  intro a b le
  rw [← W.read_le_read, W.read_chord,W.read_chord]
  exact S.anchor_mono _ (max_le_max_left _ (min_le_min_right _ le))

lemma chord_sends (f : Mor X Y) (a h : ℝ) :
    ((W.eval h).map f).Sends (W.chord h X a) (W.chord h Y a) := by
  rw [Mor.sends_iff_push,chord,chord]
  erw [← W.drop_push (.rise (min_le_right ..)) (X := W.row X) (Y := W.row Y) f]
  exact (W.gc_drop_trim (.rise (min_le_right ..))).monotone_l le_top

lemma push_chord (f : Mor X Y) (le : a ≤ h) :
    ((W.eval h).map f).push (W.chord h X a) =
      W.drop a h 0 ((W.eval a).map f).range := by
  rw [chord,min_eq_left le]
  erw [← W.drop_push (.rise le) (X := W.row X) (Y := W.row Y) f,Mor.push_top]
  rfl

lemma chord_nil (f : Mor X Y) (le : a ≤ h) (hz : (W.eval a).map f = 0) :
    W.chord h X a ≤ ((W.eval h).map f).ker := by
  rw [← Mor.pull_bot, ← Mor.push_le_iff, W.push_chord f le, hz, Mor.range_zero,
    ← W.read_le_read, W.read_rise le, W.read_bot, W.read_bot]

/-- Teich-shift image law at every width. -/
def Tone (k : ℝ) (f : Mor X X) : Prop :=
  ∀ h, ((W.eval h).map f).range = W.drop h h k ⊤

lemma tone_range (f : Mor X X) (z : W.Tone k f) (hk : 0 ≤ k) (le : k ≤ h) :
    W.read h ((W.eval h).map f).range = S.anchor _ (h-k) := by
  rw [z, W.read_drop ⟨hk,le_add_of_nonneg_right hk⟩, W.read_top,max_eq_right (hk.trans le),
    Scene.anchor, shift_shift, ← sub_eq_add_neg, sup_eq_left.mpr]
  · rfl
  have e := S.anchor_mono (W.row X) (sub_nonneg.mpr le)
  simpa [Scene.anchor] using e

lemma tone_chord (f : Mor X X) (z : W.Tone k f) (hk : 0 ≤ k) (le : k ≤ a) (ha : a ≤ h) :
    ((W.eval h).map f).push (W.chord h X a) = W.chord h X (a-k) := by
  rw [W.push_chord f ha, ← W.read_inj, W.read_rise ha, W.tone_range f z hk le, W.read_chord,
    min_eq_left ((sub_le_self _ hk).trans ha), max_eq_right (sub_nonneg.mpr le)]

lemma tone_ker (f : Mor X X) (z : W.Tone k f) (hk : 0 ≤ k) (le : k ≤ h) :
    W.chord h X k = ((W.eval h).map f).ker := by
  have hle : W.chord h X k ≤ ((W.eval h).map f).ker := by
    rw [← Mor.pull_bot, ← Mor.push_le_iff, W.tone_chord f z hk le_rfl le, ← W.read_le_read,
      W.read_chord, W.read_bot, sub_self,min_eq_left (hk.trans le),max_self,Scene.anchor,shift_zero]
  by_contra ne
  apply ((len_faithful W.D).sb_strictMono _ (hle.lt_of_ne ne)).ne
  rw [← add_left_inj ((len W.D).rk ((W.eval h).map f)), (len W.D).ker_add_rk,
    ← (len W.D).sb_top,Length.rk,W.sb_eq_rk,W.sb_eq_rk,W.sb_eq_rk,W.tone_range f z hk le,
    W.read_chord,min_eq_left le,max_eq_right hk,W.read_top,max_eq_right (hk.trans le)]
  simp only [Scene.anchor,rk_shift,S.rk_zero]
  ring

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
