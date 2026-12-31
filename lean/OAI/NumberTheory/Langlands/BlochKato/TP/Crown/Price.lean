module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Scroll
import Mathlib.Tactic.Linarith

/-!
# Price of observed modules

Length comparison after asymptotic-small-loss comparison.
Keep both amplified factors (including the intrinsic doubling of the
finite side); cancel only the common amplifier numerically. The price
bounds mass in terms of a shaved financial rate, setting up comparison
and equality of masses at saturation.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

variable {I : Type} {l : Filter I} [l.NeBot] {f : I → ℝ≥0∞}

/-- Vanishing-loss comparison after cancellation of a positive finite
amplifier. -/
theorem payout {m : ℝ≥0∞} {k : ℕ} (hk : 0 < k)
    (w : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ i in l, k * m ≤ k * (2 * f i) + ε) :
    m ≤ 2 * l.liminf f := by
  rw [← ENNReal.mul_le_mul_iff_right (a := (k:ℝ≥0∞)) (by positivity) (by simp)]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hm : Monotone (fun b : ℝ≥0∞ ↦ k * (2 * b) + ε) := by
    intro a b hab
    exact add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl hab)) le_rfl
  refine le_trans ?_ (hm.map_liminf_of_continuousAt f ?_).symm.le
  · exact le_liminf_of_le (h := w ε hε)
  · exact ((ENNReal.continuousAt_const_mul (.inl (by simp))).comp
      (ENNReal.continuousAt_const_mul (.inl (by simp)))).add continuousAt_const

theorem rate_floor {z : ℝ} {r : ℕ} (hz : 0 ≤ z)
    (h : ∀ᶠ i in l, f i + r ≤ ENNReal.ofReal z) :
    r ≤ z ∧ 2 * l.limsup f ≤ ENNReal.ofReal (2 * (z - r)) := by
  constructor
  · obtain ⟨_, hi⟩ := h.exists
    rw [← ENNReal.ofReal_le_ofReal_iff hz, ENNReal.ofReal_natCast]
    exact le_trans le_add_self hi
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl (limsup_le_of_le (h :=
    h.mono fun _ ↦ ENNReal.le_sub_of_add_le_right (by simp)))

structure Price (l : Filter I) (f : I → ℝ≥0∞) (m : ℝ≥0∞)
    (z : ℝ) (r : ℕ) : Prop where
  r_le : r ≤ z
  arch : m ≤ 2 * l.liminf f
  fin : 2 * l.limsup f ≤ ENNReal.ofReal (2 * (z - r))

namespace Price

variable {m : ℝ≥0∞} {z : ℝ} {r : ℕ} (s : Price l f m z r)
include s

lemma cuts : m ≤ ENNReal.ofReal (2 * (z - r)) :=
  s.arch.trans ((mul_le_mul' le_rfl (liminf_le_limsup)).trans s.fin)

lemma earns {w : ℕ} (hw : ↑w ≤ m) : (w:ℝ) ≤ 2 * (z - r) := by
  rw [← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (sub_nonneg.mpr s.r_le)), ENNReal.ofReal_natCast]
  exact hw.trans s.cuts

theorem saturated {w : ℕ} (hw : ↑w ≤ m) (hz : 2 * (z - r) ≤ w) :
    m = w ∧ 2 * (z - r) = w ∧ Tendsto f l (𝓝 (w / 2 : ℝ≥0∞)) := by
  have h : ENNReal.ofReal (2 * (z - r)) ≤ (w:ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hz
  refine ⟨le_antisymm (s.cuts.trans h) hw, le_antisymm hz (s.earns hw), ?_⟩
  refine tendsto_of_le_liminf_of_limsup_le (ENNReal.div_le_of_le_mul ?_) ?_
  · rw [mul_comm]; exact hw.trans s.arch
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact s.fin.trans h

end Price

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]

variable {g : Gaze E X} {Δ : Type} [Fintype Δ] [Nonempty Δ]
  {s : I → Scroll E} {r : ℕ} {z : ℝ}

theorem Leads.arch {f : Ray X Δ s} (h : Leads g l s f) :
    g.mass ≤ 2 * l.liminf (fun i ↦ E.length (s i).Y) := by
  refine iSup_le fun d ↦ payout (Fintype.card_pos (α := Δ)) ?_
  intro ε hε
  filter_upwards [h d ε hε] with i hi
  rw [← g.batch_cost, Gaze.cost, ← (s i).bill_Y]
  let β := ((s i).bill Δ).peel ∘ₗ f i
  refine (Point.stable_univ.h_triangle (β.ker : Set (Δ → X)) _).trans ?_
  exact add_le_add ((E.length_range β).symm.le.trans (E.length_submodule_le _)) hi

namespace Charter
variable (h : Charter g Δ l s r z)
include h

theorem price (hz : 0 ≤ z) :
    Price l (fun i ↦ E.length (s i).Y) g.mass z r := by
  obtain ⟨low, fin⟩ := rate_floor hz (r := r) (f := fun i ↦ E.length (s i).Y)
    (h.limits.mono fun i ⟨a,b⟩ ↦ (add_le_add le_rfl b).trans ((s i).width.le.trans a))
  exact ⟨low, h.sends.choose_spec.arch, fin⟩

theorem saturated {w : ℕ} (hz : 0 ≤ z)
    (hw : w ≤ g.mass) (ceiling : 2 * (z - r) ≤ w) :
    Treaty g Δ l s w r ∧ 2 * (z - r) = w := by
  obtain ⟨a, eq, t⟩ := (h.price hz).saturated hw ceiling
  have v : ENNReal.ofReal z = w / 2 + r := by
    rw [show z = w / 2 + r by linarith, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have full : Tendsto (fun i ↦ E.length (s i).H) l (𝓝 (w / 2 + r : ℝ≥0∞)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (t.add tendsto_const_nhds)
      tendsto_const_nhds ?_ (h.limits.mono fun _ b ↦ b.1.trans v.le)
    exact h.limits.mono fun i b ↦ (add_le_add le_rfl b.2).trans (s i).width.le
  refine ⟨⟨a, t, full, ?_, h.sends⟩, eq⟩
  have nn : (w / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
  have split := ENNReal.Tendsto.sub full t (.inr nn)
  rw [ENNReal.add_sub_cancel_left nn] at split
  apply split.congr'
  filter_upwards [h.limits] with i hi
  rw [← (s i).width]
  exact ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_self_add.trans ((s i).width.le.trans hi.1)))

end Charter
end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
