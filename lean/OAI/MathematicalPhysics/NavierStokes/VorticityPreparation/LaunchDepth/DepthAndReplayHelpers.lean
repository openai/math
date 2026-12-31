module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Theater
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory

/-! # Staging a theater: depth and replay helpers -/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol Asymptotic.Hyper

variable [Scale]

lemma Drum.Fits.upper {d : Excursion.Drum} {W} (h : d.Fits W) : W.UpperDepth d.cap :=
  Hyper.upperDepth_iff.mpr fun _ he => h.atom he

namespace Theater

variable {T : Theater} {r : 𝓡}

@[simp] theorem base_last (T : Theater) (r) : T.base r T.L.passes = r := by
  simp [base]

@[simp] theorem pass_length (T : Theater) :
    T.pass.branch.length = T.L.span := by
  change (T.L.stem 1).length = _
  simp

namespace Frame

variable {W ε : ℝ} (h : T.Frame W ε)
include h

lemma single : T.D.s.Law := by
  obtain ⟨_, hl⟩ := h.deck.twin
  exact hl.law

lemma len_span : ‖T.D.s.len T.L.span‖ = T.L.turns := by
  rw [Single.len, ← h.m]; rfl

lemma fits_cap : T.D.s.fits T.L.cap := by
  rw [Single.fits, ← h.m]
  exact h.laws.cap

lemma fits_dcap : T.D.s.fits T.L.d.cap := h.fits_cap.mono T.L.dcap_le

lemma fits_steps {i} (hi : i ≤ T.L.passes) : T.D.s.fits (T.L.steps i) :=
  h.fits_cap.mono (T.L.steps_cap hi)

lemma fits_span : T.D.s.fits T.L.span := T.L.steps_one ▸ h.fits_steps h.loom.passes

lemma len_steps (i) : ‖T.D.s.len (T.L.steps i)‖ = T.L.turns ^ i := by
  rw [Single.len, ← h.m]
  exact h.laws.turns_steps i

lemma len_cap : ‖T.D.s.len T.L.cap‖ = T.L.turns ^ T.L.passes * T.L.turns ^ 3 := by
  rw [Single.len, ← h.m]; exact h.laws.turns_cap

lemma len_dcap : ‖T.D.s.len T.L.d.cap‖ = T.L.turns ^ 3 := by
  rw [Single.len, ← h.m]; exact h.laws.turns_drum

lemma base_pos (hr : 0 < r) (i) : 0 < T.base r i :=
  mul_pos hr (T.D.s.size_pos (h.fits_steps (Nat.sub_le ..)))

lemma base_norm (hr : ‖r‖ = 1) (i) : ‖T.base r i‖ = 1 := by
  rw [base, norm_mul, hr, one_mul]
  exact T.D.s.norm_size (h.fits_steps (Nat.sub_le ..))

lemma base_eq (r) {i} (hi : i < T.L.passes) :
    T.base r i = T.base r (i + 1) * T.D.s.size T.L.span := by
  rw [base, base, mul_assoc, ← T.D.s.size_add (h.fits_steps (Nat.sub_le ..)) h.fits_span,
    ← T.L.steps_succ, show T.L.passes - (i + 1) + 1 = T.L.passes - i by omega]

lemma factor_sq : T.pass.factor ^ 2 = T.L.turns := by
  rw [Pass.factor, Pass.h, pass_length, inv_pow, inv_eq_of_mul_eq_one_right]
  rw [← h.len_span]
  exact T.D.s.balance h.fits_span

lemma factor : T.pass.factor = Real.sqrt T.L.turns := by
  rw [← h.factor_sq, Pass.factor, Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg _))]

lemma factor_gt : 1 < T.pass.factor := by
  rw [h.factor]
  exact (Real.sqrt_one ▸ (Real.sqrt_lt_sqrt zero_le_one h.laws.turns_lt))

lemma factor_le : T.pass.factor ≤ T.L.turns :=
  h.factor_sq ▸ le_self_pow₀ h.factor_gt.le (by decide : 2 ≠ 0)

lemma pass_ok {e : EvalParams} (hl : T.L.turns ^ 3 ≤ e.L) : T.pass.OK e where
  law := h.single
  fits := T.pass_length.symm ▸ h.fits_span
  steps := by rw [pass_length]; exact h.laws.span_pos
  ge := h.factor_gt.le
  le := h.factor_le.trans ((le_self_pow₀ h.laws.turns_lt.le (by decide)).trans hl)

lemma can_short (hr : ‖r‖ = 1) {i} (hi : i ≤ T.L.passes) :
    T.D.Can r (T.L.short i) T.L.tick T.L.d.cap .nil .nil := by
  obtain ⟨f, p, t⟩ := h.laws.short hi
  exact ⟨hr, h.fits_dcap, Drum.Fits.upper f, t, p⟩

lemma can_graft (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes) :
    T.D.Can r (T.L.graft i) T.L.tick T.L.d.cap (T.L.stem 1) (T.L.stem 1) := by
  obtain ⟨f, p, t⟩ := h.laws.graft hi
  exact ⟨hr, h.fits_dcap, Drum.Fits.upper f, t, p⟩

lemma can_join (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes) :
    T.D.Can r (T.L.join i) T.L.tick T.L.d.cap (T.L.stem 1) .nil := by
  obtain ⟨f, p, t⟩ := h.laws.join hi
  exact ⟨hr, h.fits_dcap, Drum.Fits.upper f, t, p⟩

lemma can_deep (hr : ‖r‖ = 1) {i} (hi : i ≤ T.L.passes) :
    T.D.Can r (T.L.deep i) T.L.tick T.L.cap (T.L.stem i) .nil := by
  obtain ⟨f, p, t⟩ := h.laws.deep hi
  exact ⟨hr, h.fits_cap, f.mono (add_le_add_left (T.L.steps_le hi) _), t, p⟩

lemma fits_stem {i} (hi : i ≤ T.L.passes) :
    T.D.s.fits (T.L.stem i).length := by
  rw [Excursion.Loom.length_stem]
  exact h.fits_steps hi

lemma off_stem {i} (hi : i ≤ T.L.passes) :
    T.D.s.off (T.L.stem i) = 0 := by
  unfold Single.off
  have hp := (h.fits_stem hi).small.poly.card_range
  refine (Hyper.sum_congr hp ?_).trans (Hyper.sum_zero hp)
  intro x hx
  replace hx := Hyper.mem_range.mp hx
  have : (T.L.stem i).get x = 0 := by
    transfer k [hx]; simp [List.getElem?_eq_getElem hx]
  rw [this, Asymptotic.Hyper.colAng_zero, mul_zero]

lemma can_deep_prepend (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes) :
    T.D.Can r ((T.L.deep i).prependAll (T.L.stem 1)) T.L.tick T.L.cap
      (T.L.stem (i + 1)) (T.L.stem 1) := by
  obtain ⟨f, p, t⟩ := h.laws.deep hi.le
  refine ⟨hr, h.fits_cap, (f.prependAll _).mono ?_, ?_, p.prependAll _⟩
  · rw [Excursion.Loom.length_stem, ← add_assoc, ← Excursion.Loom.steps_add, Nat.add_comm]
    exact add_le_add_left (T.L.steps_le hi) _
  · rw [Nat.add_comm, Excursion.Loom.stem_add]
    simpa only [show T.L.stem 1 ++ Hyper.nil = T.L.stem 1 by transfer i; simp]
      using t.prependAll (T.L.stem 1)

lemma deep_time_succ {i} (hi : i < T.L.passes) :
    (T.L.deep (i + 1)).time = (T.L.deep i).time + (T.L.join i).time := by
  rw [Excursion.Loom.deep, ((h.laws.deep hi.le).2.1.prependAll _).time_append'
    (h.laws.join hi).2.1, Hyper.time_prependAll]

lemma can_join_outer (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes) :
    T.D.Can r (T.L.join i) T.L.tick T.L.cap (T.L.stem 1) .nil :=
  { h.can_join hr hi with
    fits := h.fits_cap
    upper := (h.can_join hr hi).upper.mono T.L.dcap_le }

lemma replays_short (hr : ‖r‖ = 1) {i} (hi : i ≤ T.L.passes) :
    T.D.Replays W ε r (T.L.short i) T.L.tick T.L.d.cap .nil .nil :=
  h.replay.replays (h.can_short hr hi)

lemma replays_join (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes) :
    T.D.Replays W ε r (T.L.join i) T.L.tick T.L.d.cap (T.L.stem 1) .nil :=
  h.replay.replays (h.can_join hr hi)

lemma replays_deep (hr : ‖r‖ = 1) {i} (hi : i ≤ T.L.passes) :
    T.D.Replays W ε r (T.L.deep i) T.L.tick T.L.cap (T.L.stem i) .nil :=
  h.replay.replays (h.can_deep hr hi)

lemma deep_left (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes) {t}
    (ht : t ∈ thicken T.L.tick (Icc 0 (T.L.deep i).time)) :
    let r' := T.base r (i + 1)
    let l := T.L.stem 1
    (T.D.replay r' 0 (T.L.deep (i + 1))).Same
      ((T.D.replay (T.base r i) 0 (T.L.deep i)).pre (T.D.anchor r' 0 l) (T.D.inv r' 0 l)) t := by
  have n := h.base_norm hr (i + 1)
  have hs := h.replay.left (h.can_deep_prepend n hi) (h.can_join_outer n hi)
    0 (by rw [Hyper.time_prependAll]; exact ht)
  rw [h.replay.prepend (h.can_deep n hi.le)
    (h.fits_stem h.loom.passes) (h.off_stem h.loom.passes),
    Excursion.Loom.length_stem, Excursion.Loom.steps_one, ← h.base_eq _ hi] at hs
  dsimp only
  rw [Excursion.Loom.deep]
  exact hs

lemma deep_right (hr : ‖r‖ = 1) {i} (hi : i < T.L.passes) {t}
    (ht : t ∈ thicken T.L.tick (Icc 0 (T.L.join i).time)) :
    ((T.D.replay r 0 (T.L.deep (i + 1))).inTime (T.L.deep i).time 1).Same
      (T.D.replay r 0 (T.L.join i)) t := by
  rw [Excursion.Loom.deep]
  simpa only [Hyper.time_prependAll] using
    h.replay.right (h.can_deep_prepend hr hi) (h.can_join_outer hr hi) 0 ht

end Frame

end Theater
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
