module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Cast.Tiny

/-!
# Interval windows via loose lifts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Ramp

namespace Cast

open Category Preadditive Filter Classical

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {s t : Seg} {a b : ℝ}

def live (s : Seg) (a : ℝ) : Act where
  wet := -s.lo
  dry := a
  gate := 0
  live := True
  depth := s.w
  positive := sub_nonneg.mpr s.le
  good h := (h trivial).elim

def win (s : Seg) : Act := live s 1

theorem live_le (h : t ≤ s) (ab : a ≤ b) : live s a ≤ live t b := by
  refine ⟨neg_le_neg h.1, ab, le_rfl, id, fun _ ↦ ?_⟩
  simp only [live, Seg.w]
  linarith [h.2]

theorem win_anti : Antitone win := fun _ _ h ↦ live_le h le_rfl

theorem lift_live_le (h : s.lo ≤ t.lo) (k : t.hi ≤ a) : lift t ≤ live s a :=
  ⟨neg_le_neg h, k, le_rfl, False.elim, False.elim⟩

theorem jog_live (h : a ≤ b) :
    IsIso (step (C := C) (live_le (le_refl s) h)) :=
  step_jog _ ⟨trivial, rfl, rfl, rfl⟩

theorem wake_live (h : s.hi ≤ a) :
    IsIso (step (C := C) (lift_live_le (le_refl s.lo) h)) := by
  have h₁ := step_wake (C := C) (lift_live_le (le_refl s.lo) le_rfl)
    ⟨id, trivial, rfl, rfl, rfl, width_lift s⟩
  have h₂ := jog_live (C := C) (s := s) h
  rw [← step_comp (lift_live_le (le_refl s.lo) le_rfl) (live_le le_rfl h)]
  infer_instance

theorem live_zero (hz : s.lo = s.hi) (ha : s.hi ≤ a) :
    𝟙 (mark C (live s a)) = 0 := by
  let f := step (C := C) (lift_live_le (le_refl s.lo) ha)
  have : IsIso f := wake_live ha
  rw [← cancel_epi f, ← id_comp f, lift_zero hz, zero_comp, zero_comp, zero_comp]

theorem win_live_le (h : 1 ≤ a) : win s ≤ live s a := live_le le_rfl h

theorem jog_win (h : 1 ≤ a) :
    IsIso (step (C := C) (win_live_le (s := s) h)) := jog_live h

/-- Lift and read through to a window at the passive dry setting. -/
def openWin (s : Seg) : mark C (lift s) ≅ mark C (win s) :=
  have := wake_live (C := C) (s := s) (le_max_left _ 1)
  have := jog_win (C := C) (s := s) (le_max_right s.hi _)
  asIso (step (lift_live_le le_rfl (le_max_left s.hi 1))) ≪≫
    (asIso (step (win_live_le (le_max_right s.hi 1)))).symm

theorem openWin_hom_live (h : s.hi ≤ a) (k : 1 ≤ a) :
    (openWin (C := C) s).hom ≫ step (win_live_le k) = step (lift_live_le le_rfl h) := by
  rw [← step_comp (win_live_le (le_max_right s.hi 1)) (live_le le_rfl (max_le h k))]
  have := jog_win (C := C) (s := s) (le_max_right s.hi _)
  unfold openWin
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, assoc, IsIso.inv_hom_id_assoc, step_comp]

def sample (u s : Seg) : Hop C (lift u) (win s) :=
  if h : Within u s then step h.le ≫ (openWin s).hom else 0

variable {u : Seg}

theorem sample_zero (hu : u.lo < u.hi) (h : ¬ Has s u.lo) :
    sample (C := C) u s = 0 :=
  _root_.dite_eq_right (fun w ↦ h (w.has ⟨le_rfl, hu⟩))

theorem zero_of_sample {x : Act} (s : Seg) (f : Hop C (win s) x)
    (h : ∀ᶠ u in tiny, Has s u.lo → sample u s ≫ f = 0) : f = 0 := by
  rw [← cancel_epi (openWin (C := C) s).hom]
  apply lift_ext
  filter_upwards [h, tiny_pos] with u k hu w
  specialize k (w.has ⟨le_rfl, hu⟩)
  rw [sample, _root_.dite_eq_left w, assoc] at k
  rw [k, comp_zero, comp_zero]

theorem sample_ext {x : Act} {f g : Hop C (win s) x}
    (h : ∀ᶠ u in tiny, Has s u.lo → sample u s ≫ f = sample u s ≫ g) : f = g := by
  apply sub_eq_zero.mp
  apply zero_of_sample
  filter_upwards [h] with u k w
  rw [comp_sub, k w, sub_self]

theorem sample_exists {x : Act} (f : ∀ t, Hop C (lift t) x)
    (h : ∀ᶠ t in tiny, ∀ᶠ u in tiny, ∀ h : Within u t, step h.le ≫ f t = f u)
    (s : Seg) :
    ∃ g : Hop C (win s) x, ∀ᶠ u in tiny, Has s u.lo → sample u s ≫ g = f u := by
  obtain ⟨g, a⟩ := lift_exists f h s
  refine ⟨(openWin s).inv ≫ g, ?_⟩
  filter_upwards [a, tiny_within s] with u k w hu
  rw [sample, _root_.dite_eq_left (w hu), assoc, Iso.hom_inv_id_assoc]
  exact k (w hu)

theorem sample_comp (s : Seg) : ∀ᶠ t in tiny, ∀ᶠ u in tiny,
    ∀ h : Within u t, step h.le ≫ sample (C := C) t s = sample u s := by
  filter_upwards [tiny_avoid s.lo, tiny_avoid s.hi] with t lo hi
  filter_upwards [tiny_pos] with u hu h
  by_cases w : Within t s
  · rw [sample, sample, _root_.dite_eq_left w, _root_.dite_eq_left (h.trans w), step_comp_assoc]
  have w' : ¬ Within u s := by
    intro k
    have a : s.lo < t.hi := k.1.trans_lt (hu.trans_le h.2)
    have b : t.lo < s.hi := h.1.trans_lt (hu.trans_le k.2)
    exact w ⟨lo.resolve_right a.not_ge, hi.resolve_left b.not_ge⟩
  rw [sample, sample, _root_.dite_eq_right w, _root_.dite_eq_right w', comp_zero]

/-- Identity on the overlap, zero outside, based on the compatible loose lifts. -/
def clip (s t : Seg) : Hop C (win s) (win t) :=
  (sample_exists _ (sample_comp t) s).choose

theorem sample_clip (s t : Seg) : ∀ᶠ u in tiny, Has s u.lo →
    sample u s ≫ clip (C := C) s t = sample u t :=
  (sample_exists _ (sample_comp t) s).choose_spec

@[simp] theorem clip_self : clip (C := C) s s = 𝟙 _ := by
  apply sample_ext
  filter_upwards [sample_clip (C := C) s s] with u k hu
  rw [k hu, comp_id]

/-- Window motion as clipping. Check after tiny lifts and before a dry jog:
beyond the shallower endpoint the comparison factors through a zero-length window. -/
theorem clip_eq_step (h : t ≤ s) :
    clip (C := C) s t = step (win_anti h) := by
  let a := max s.hi 1
  have ha : s.hi ≤ a := le_max_left ..
  have k : 1 ≤ a := le_max_right ..
  have := jog_win (C := C) (s := t) k
  apply sample_ext
  filter_upwards [sample_clip (C := C) s t, tiny_pos, tiny_within s, tiny_within t]
    with u q pos ws wt hu
  have w := ws hu
  rw [q hu, ← cancel_mono (step (C := C) (win_live_le (s := t) k)),
    assoc, step_comp, ← step_comp (win_live_le k) (live_le h le_rfl)]
  conv_rhs =>
    rw [sample, _root_.dite_eq_left w, assoc, ← assoc (openWin s).hom, openWin_hom_live ha k, step_comp,
      step_comp]
  rcases lt_or_ge u.lo t.hi with l | l
  · have v := wt ⟨h.1.trans hu.1, l⟩
    rw [sample, _root_.dite_eq_left v, assoc, openWin_hom_live (h.2.trans ha) k, step_comp]
  let p : Seg := ⟨u.lo, u.lo, le_rfl⟩
  have z := live_zero (C := C) (s := p) rfl (hu.2.le.trans ha)
  have tp : t ≤ p := ⟨t.le.trans l, l⟩
  rw [sample_zero pos (fun v ↦ l.not_gt v.2), zero_comp,
    ← step_comp (lift_live_le (s := p) (t := u) le_rfl (w.2.trans ha)) (live_le tp le_rfl),
    ← id_comp (step (C := C) (live_le tp (le_refl a))), z, zero_comp, comp_zero]

def Guard (f : Hop C (win s) (win t)) (P : ℝ → Prop) : Prop :=
  ∀ᶠ u in tiny, Has s u.lo → sample u s ≫ f = if P u.lo then sample u t else 0

namespace Guard

variable {f g : Hop C (win s) (win t)} {P Q : ℝ → Prop}

theorem eq (p : Guard f P) (q : Guard g Q)
    (h : ∀ x, Has s x → Has t x → (P x ↔ Q x)) : f = g := by
  apply sample_ext
  filter_upwards [p, q, tiny_pos] with u pu qu pos hu
  rw [pu hu, qu hu]
  by_cases ht : Has t u.lo
  · simp only [h _ hu ht]
  · rw [sample_zero pos ht, ite_self, ite_self]

theorem iff (p : Guard f P) (h : ∀ x, Has s x → (P x ↔ Q x)) : Guard f Q := by
  filter_upwards [p] with u pu hu
  rw [pu hu]
  simp only [h _ hu]

theorem comp {v : Seg} {g : Hop C (win t) (win v)} (p : Guard f P) (q : Guard g Q) :
    Guard (f ≫ g) (fun x ↦ P x ∧ Has t x ∧ Q x) := by
  filter_upwards [p, q, tiny_pos] with u pu qu pos hu
  rw [← assoc, pu hu]
  by_cases ht : Has t u.lo
  · by_cases a : P u.lo
    · simpa [a, ht] using qu ht
    simp [a]
  simp [sample_zero pos ht, ht]

theorem sub (p : Guard f P) (q : Guard g Q) (h : ∀ x, Q x → P x) :
    Guard (f - g) (fun x ↦ P x ∧ ¬ Q x) := by
  filter_upwards [p, q] with u pu qu hu
  rw [comp_sub, pu hu, qu hu]
  by_cases a : Q u.lo
  · simp [a, h _ a]
  simp [a]

end Guard

theorem zero_guard : Guard (0 : Hop C (win s) (win t)) (fun _ ↦ False) := by
  simp [Guard]

theorem clip_guard : Guard (clip (C := C) s t) (fun _ ↦ True) := by
  simpa [Guard] using sample_clip (C := C) s t

theorem id_guard : Guard (𝟙 (mark C (win s))) (fun _ ↦ True) := by
  rw [← clip_self]
  exact clip_guard

theorem step_guard (h : t ≤ s) : Guard (step (C := C) (win_anti h)) (fun _ ↦ True) := by
  rw [← clip_eq_step h]
  exact clip_guard

def streak (s : Seg) (a b : ℝ) : Hop C (win s) (win s) :=
  let t : Seg := ⟨a, max a b, le_max_left ..⟩
  clip s t ≫ clip t s

theorem streak_guard :
    Guard (streak (C := C) s a b) (fun x ↦ a ≤ x ∧ x < b) := by
  apply (clip_guard.comp clip_guard).iff
  intro x _
  simp only [Has, lt_max_iff, true_and, and_true]
  exact ⟨fun ⟨l, r⟩ ↦ ⟨l, r.resolve_left l.not_gt⟩, fun ⟨l, r⟩ ↦ ⟨l, .inr r⟩⟩

theorem streak_hi_guard :
    Guard (streak (C := C) s a s.hi) (fun x ↦ a ≤ x) :=
  streak_guard.iff (fun _ h ↦ and_iff_left h.2)

theorem clip_round : clip (C := C) s t ≫ clip t s = streak s t.lo t.hi :=
  (clip_guard.comp clip_guard).eq streak_guard (by simp [Has])

theorem streak_self : streak (C := C) s s.lo s.hi = 𝟙 _ := by
  rw [← clip_round, clip_self, id_comp]

theorem clip_streak : clip (C := C) s t ≫ streak t a b = streak s a b ≫ clip s t :=
  (clip_guard.comp streak_guard).eq (streak_guard.comp clip_guard)
    (fun _ p q ↦ by simp [p, q])

theorem Within.clip_back (h : Within s t) :
    clip (C := C) s t ≫ clip t s = 𝟙 _ :=
  (clip_guard.comp clip_guard).eq id_guard (fun _ p _ ↦ by simp [h.has p])

theorem streak_sub :
    streak (C := C) s a b = streak s a s.hi - streak s (max a b) s.hi :=
  streak_guard.eq (streak_hi_guard.sub streak_hi_guard (fun _ h ↦ (le_max_left ..).trans h))
    (fun x _ _ ↦ by
      by_cases p : a ≤ x
      · simp [p]
      simp [p])

end Cast

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
