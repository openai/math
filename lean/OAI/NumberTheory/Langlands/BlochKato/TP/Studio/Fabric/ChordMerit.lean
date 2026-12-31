module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tuner
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Merit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Friends
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Chord guards for unary surgery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Local

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (Paint K)}

theorem Traces.chord {G : Fabric R (Paint K)} (h : F.Traces G) (c : F.Chord) : G.Chord := by
  intro i j ne p hp lo L H nn hs hh v η x y pos lt hy pay scale
  have hc : HasCompactSupport p := by
    apply Seam.InBox.compact (T := max (-lo) (lo + L))
    intro z hz
    have b := hs z (lt_of_le_of_ne (hp z) hz.symm)
    rw [abs_le]
    exact ⟨by linarith [le_max_left (-lo) (lo + L), b.1], b.2.trans (le_max_right ..)⟩
  exact h.seam_mark ne hp hc ((Pole.pin_nonneg ..).mpr (smul_nonneg hy (Pin.base_nonneg v)))
    (c ne hp nn hs hh v pos lt hy pay scale)

namespace Chord

variable {i j : ℕ} {e : Seam K}

/-- With compact support, stamps on the two ends eventually guard one another. -/
theorem tuned (c : F.Chord) (ne : i ≠ j) (he : 0 ≤ e) (hc : HasCompactSupport e)
    (v : Place ℚ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ b : ℝ, 0 ≤ b ∧ F.Guard {tack K i (a • Pin.base v), seam i j e}
      (tack K j (b • Pin.base v)) := by
  rw [← seam_turn j i e]
  have hp := turn_nonneg.mpr he
  have hd : HasCompactSupport (turn e : Seam K) := Seam.compact_flip hc
  obtain ⟨s, hs⟩ := Seam.exists_box hd
  let t := max 0 s
  have ht : 0 ≤ t := le_max_left ..
  obtain ⟨H, hH⟩ := (hd.isCompact_range (turn e).continuous).bddAbove
  refine ⟨max ((2 * t + 3 * (v.period + 1)) / (1 / 2) ^ 2 * H)
      (Real.exp (- -t) * a / (1 - 1 / 2) ^ 2), le_max_of_le_right (by positivity), ?_⟩
  · rw [Set.pair_comm]
    apply c ne.symm hp (lo := -t) (L := 2 * t) (H := H) (η := 1 / 2)
      (by positivity) _ (fun z => hH (Set.mem_range_self _)) v (by norm_num) (by norm_num) ha
      (le_max_left ..) (le_max_right ..)
    intro z hz
    rw [show -t + 2 * t = t by ring]
    exact abs_le.mp ((hs z hz.ne').trans (le_max_right ..))

theorem coTimerT (c : F.Chord) (u : Tuner)
    (ne : i ≠ j) (he : 0 ≤ e) (hc : HasCompactSupport e) :
    F.CoTimer (u.trig K i) (u.trig K j) {seam i j e} := by
  intro a ha
  obtain ⟨b, hb, h⟩ := c.tuned ne he hc u.v (mul_nonneg ha u.pos.le)
  refine ⟨b / u.gain, div_nonneg hb u.pos.le, ?_⟩
  simpa only [Tuner.trig_eq, div_mul_cancel₀ _ u.pos.ne'] using h

theorem coTimerT' (c : F.Chord) (u : Tuner)
    (ne : i ≠ j) (he : 0 ≤ e) (hc : HasCompactSupport e) :
    F.CoTimer (u.trig K j) (u.trig K i) {seam i j e} := by
  rw [← seam_turn j i e]
  exact c.coTimerT u ne.symm (turn_nonneg.mpr he) (Seam.compact_flip hc)

theorem cotuned (c : F.Chord) (p : ℕ) [Fact p.Prime] : F.Cotuned p :=
  fun _ _ ne _ he hc => c.coTimerT (tuner p) ne he hc

private theorem inf_base {v w : Place ℚ} (ne : v ≠ w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a • Pin.base v ⊓ b • Pin.base w = 0 := by
  apply le_antisymm _ (le_inf (smul_nonneg ha (Pin.base_nonneg _)) (smul_nonneg hb (Pin.base_nonneg _)))
  intro y
  by_cases e : y.rational = v
  · exact min_le_of_right_le (by simp [e, ne])
  · exact min_le_of_left_le (by simp [e])

theorem paddle (c : F.Chord) (P : Packets K) (b : ℕ → ℝ) :
    F.Paddle (P.bed b) (shortRoad K) := by
  intro i j e ne he hc a ha
  obtain ⟨v, w, d⟩ : ∃ v w : Place ℚ, v ≠ w :=
    ⟨.finite Classical.ofNonempty, .infinite Classical.ofNonempty, by simp⟩
  obtain ⟨g, hg, r⟩ := c.tuned ne he hc v ha
  obtain ⟨h, hh, s⟩ := c.tuned ne he hc w ha
  have nn (x : Place ℚ) : 0 ≤ Pole.pin K (a • Pin.base x) :=
    (Pole.pin_nonneg ..).mpr (smul_nonneg ha (Pin.base_nonneg _))
  simp only [tack_eq] at r s
  refine ⟨_, _, _, _, nn v, nn w, by simp, by simp, ?_, r, s⟩
  rw [← Pole.pin_inf, inf_base d hg hh, map_zero]

theorem coTimerP (c : F.Chord) (p : ℕ) [Fact p.Prime]
    (ne : i ≠ j) (he : 0 ≤ e) (hc : HasCompactSupport e) :
    F.CoTimer (timer p (tack K i)) (timer p (tack K j)) {seam i j e} :=
  c.cotuned p ne he hc

theorem coTimerP' (c : F.Chord) (p : ℕ) [Fact p.Prime]
    (ne : i ≠ j) (he : 0 ≤ e) (hc : HasCompactSupport e) :
    F.CoTimer (timer p (tack K j)) (timer p (tack K i)) {seam i j e} := by
  rw [← seam_turn j i e]
  exact c.coTimerP p ne.symm (turn_nonneg.mpr he) (Seam.compact_flip hc)

end Chord
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
