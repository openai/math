module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HB

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {I : ℕ → Type}

namespace HB

/-- Reciprocal, truncated below argument one. -/
def recip (x : HB I) : HB I :=
  mk (fun n i => (max (reps x n i) 1)⁻¹) (by
    apply RowQP.one.of_abs_le
    filter_upwards with n i
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_max_right ..))

end HB

lemma Draw.recip {x : HB I} {f} (h : Draw x f) :
    Draw x.recip (fun n i => (max (f n i) 1)⁻¹) :=
  (HB.draw_mk _ _).iff.mpr (h.eventually.mono fun n hn i => by rw [hn])

namespace Slices

@[scoped ultra_rule] lemma reel_recip {x : HB I} {f} (h : Draw x f) :
    (reel h).recip = reel h.recip := rfl

end Slices

open scoped Slices

namespace HB

lemma recip_le (x : HB I) : x.recip ≤ 1 := by
  ultra with n i; exact inv_le_one_of_one_le₀ (le_max_right ..)

lemma recip_nonneg (x : HB I) : 0 ≤ x.recip := by
  ultra with n i; positivity

lemma mul_recip {x : HB I} (h : 1 ≤ x) : x * x.recip = 1 := by
  ultra [h] with n hn i
  rw [max_eq_left (hn i)]
  exact mul_inv_cancel₀ (by have := hn i; positivity)

lemma recip_anti : Antitone (recip (I := I)) := by
  intro _ _ h
  ultra [h] with n hn i
  exact inv_anti₀ (by positivity) (max_le_max (hn i) le_rfl)

variable (I) in
/-- Filter of (strictly positive, QP-inverse) tiny widths. -/
def tiny : Filter (HB I) := atTop.map recip

instance : (tiny I).NeBot := by unfold tiny; infer_instance

lemma eventually_tiny {p : HB I → Prop} :
    (∀ᶠ ε in tiny I, p ε) ↔ ∃ w : HB I, ∀ z ≥ w, p z.recip :=
  by rw [tiny, eventually_map, eventually_atTop]

lemma eventually_small (x : HB I) : ∀ᶠ ε in tiny I, 0 ≤ ε ∧ ε ≤ x.recip :=
  eventually_tiny.mpr ⟨x, fun z hz => ⟨z.recip_nonneg, recip_anti hz⟩⟩

end HB

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
