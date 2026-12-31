module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Asymptotic inequalities at a scale
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

/-- A scale for asymptotic inequalities. -/
def IsScale {α : Type*} (l : Filter α) (s : α → ℝ) : Prop :=
  ∀ᶠ i in l, 0 < s i

namespace IsScale

variable {α : Type*} {l : Filter α} {s : α → ℝ}

/-- Inequality up to little-oh of the scale. -/
def Le (_ : IsScale l s) (f g : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, f i ≤ g i + ε * s i

variable {f g h u v : α → ℝ}

theorem Le.transfer {S : IsScale l s} (fg : S.Le f g)
    (e : ∀ᶠ i in l, u i - v i ≤ f i - g i) :
    S.Le u v := by
  intro ε hε
  filter_upwards [fg ε hε, e] with i hi ei
  linarith

theorem of_eventually (S : IsScale l s) (h : ∀ᶠ i in l, f i ≤ g i) : S.Le f g := by
  intro ε hε
  filter_upwards [show ∀ᶠ i in l, 0 < s i from S, h] with i hi e
  exact e.trans (le_add_of_nonneg_right (mul_nonneg hε.le hi.le))

theorem pos (S : IsScale l s) : ∀ᶠ i in l, 0 < s i := S

variable {S : IsScale l s}

namespace Le

@[refl] theorem refl (S : IsScale l s) (f) : S.Le f f :=
  S.of_eventually (.of_forall fun _ => le_rfl)

theorem add (fg : S.Le f g) (uv : S.Le u v) :
    S.Le (fun i => f i + u i) (fun i => g i + v i) := by
  intro ε hε
  filter_upwards [fg _ (half_pos hε), uv _ (half_pos hε)] with i hi ki
  linarith

theorem neg (fg : S.Le f g) :
    S.Le (fun i => -g i) (fun i => -f i) :=
  fg.transfer (.of_forall fun _ => (neg_sub_neg ..).le)

theorem sub (fg : S.Le f g) (uv : S.Le u v) :
    S.Le (fun i => f i - v i) (fun i => g i - u i) := by
  simp only [sub_eq_add_neg]
  exact fg.add uv.neg

theorem trans (fg : S.Le f g) (gh : S.Le g h) : S.Le f h :=
  (fg.add gh).transfer (.of_forall fun _ => by linarith)

instance : Trans S.Le S.Le S.Le where
  trans := trans

theorem mul_right (fg : S.Le f g) {C : ℝ}
    (hu : ∀ᶠ i in l, 0 ≤ u i ∧ u i ≤ C) :
    S.Le (fun i => f i * u i) (fun i => g i * u i) := by
  obtain ⟨D, hD, cD⟩ : ∃ D, 0 < D ∧ C ≤ D :=
    ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left ..), le_max_right ..⟩

  intro ε hε
  filter_upwards [fg _ (div_pos hε hD), hu, S.pos] with i hi ui si
  calc
    _ ≤ (g i + ε / D * s i) * u i := mul_le_mul_of_nonneg_right hi ui.1
    _ ≤ g i * u i + ε / D * s i * D := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ui.2.trans cD) (by positivity))
    _ = g i * u i + ε * s i := by field_simp

theorem const_mul (fg : S.Le f g) {c : ℝ} (hc : 0 ≤ c) :
    S.Le (fun i => c * f i) (fun i => c * g i) := by
  simp only [mul_comm c]
  exact fg.mul_right (.of_forall fun _ => ⟨hc, le_rfl⟩)

end Le

variable {a b : ℝ}

theorem le_const_iff (S : IsScale l s) [l.NeBot] :
    S.Le (fun i => a * s i) (fun i => b * s i) ↔ a ≤ b := by
  constructor
  · intro h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨i, hi, si⟩ := ((h _ hε).and S.pos).exists
    exact le_of_mul_le_mul_right (by rwa [add_mul]) si
  · exact fun h => S.of_eventually (S.pos.mono fun _ hi => mul_le_mul_of_nonneg_right h hi.le)

theorem relax (S : IsScale l s)
    (h : ∀ ε : ℝ, 0 < ε → S.Le f (fun i => g i + ε * s i)) : S.Le f g := by
  intro ε hε
  filter_upwards [h _ (half_pos hε) _ (half_pos hε)] with i hi
  linarith

/-- Match up to little-oh of the scale. -/
structure Match (S : IsScale l s) (f g : α → ℝ) : Prop where
  le : S.Le f g
  ge : S.Le g f

namespace Match

theorem symm (e : S.Match f g) : S.Match g f := ⟨e.ge, e.le⟩

theorem trans (e : S.Match f g) (d : S.Match g h) : S.Match f h :=
  ⟨e.le.trans d.le, d.ge.trans e.ge⟩

instance : Trans S.Match S.Match S.Match where trans := trans
instance : Trans S.Match S.Le S.Le where trans e d := e.le.trans d
instance : Trans S.Le S.Match S.Le where trans e d := e.trans d.le

theorem transfer (e : S.Match f g)
    (d : ∀ᶠ i in l, u i - v i = f i - g i) :
    S.Match u v :=
  ⟨e.le.transfer (d.mono fun _ h => h.le),
   e.ge.transfer (d.mono fun _ h => by linarith)⟩

theorem add (e : S.Match f g) (d : S.Match u v) :
    S.Match (fun i => f i + u i) (fun i => g i + v i) :=
  ⟨e.le.add d.le, e.ge.add d.ge⟩

theorem sub (e : S.Match f g) (d : S.Match u v) :
    S.Match (fun i => f i - u i) (fun i => g i - v i) :=
  ⟨e.le.sub d.ge, e.ge.sub d.le⟩

theorem mul_right (e : S.Match f g) {C : ℝ} (hu : ∀ᶠ i in l, 0 ≤ u i ∧ u i ≤ C) :
    S.Match (fun i => f i * u i) (fun i => g i * u i) :=
  ⟨e.le.mul_right hu, e.ge.mul_right hu⟩

theorem const_mul (e : S.Match f g) (c : ℝ) :
    S.Match (fun i => c * f i) (fun i => c * g i) := by
  rcases le_total 0 c with hc|hc
  · exact ⟨e.le.const_mul hc, e.ge.const_mul hc⟩
  · have w := neg_nonneg.mpr hc
    exact (show S.Match (fun i => -c * g i) (fun i => -c * f i) from
      ⟨e.ge.const_mul w, e.le.const_mul w⟩).transfer (.of_forall fun _ => by ring)

end Match

variable (S : IsScale l s)

theorem of_eventuallyEq (h : f =ᶠ[l] g) : S.Match f g :=
  ⟨S.of_eventually h.le, S.of_eventually h.ge⟩

theorem match_const_iff :
    S.Match f (fun i => a * s i) ↔ Tendsto (fun i => f i / s i) l (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro h
    constructor
    · intro x hx
      filter_upwards [h.ge _ (half_pos (sub_pos.mpr hx)), S.pos] with i hi si
      exact (lt_div_iff₀ si).mpr (by nlinarith)
    · intro x hx
      filter_upwards [h.le _ (half_pos (sub_pos.mpr hx)), S.pos] with i hi si
      exact (div_lt_iff₀ si).mpr (by nlinarith)

  · rintro ⟨h, k⟩
    constructor
    · intro ε hε
      filter_upwards [k (a+ε) (by linarith), S.pos] with i hi si
      linarith [(div_lt_iff₀ si).mp hi]
    · intro ε hε
      filter_upwards [h (a-ε) (by linarith), S.pos] with i hi si
      linarith [(lt_div_iff₀ si).mp hi]

theorem match_iff :
    S.Match f g ↔ Tendsto (fun i => (f i - g i)/s i) l (𝓝 0) := by
  rw [← S.match_const_iff]
  exact ⟨fun h => h.transfer (.of_forall fun _ => by simp),
    fun h => h.transfer (.of_forall fun _ => by simp)⟩

theorem of_tendsto (h : Tendsto f l (𝓝 a)) :
    S.Match (fun i => f i * s i) (fun i => a * s i) :=
  S.match_const_iff.mpr (h.congr' (S.pos.mono fun _ hi =>
    (mul_div_cancel_right₀ _ hi.ne').symm))

theorem le_limits [l.NeBot] (e : S.Le f g)
    (h : Tendsto (fun i => f i / s i) l (𝓝 a))
    (k : Tendsto (fun i => g i / s i) l (𝓝 b)) : a ≤ b :=
  S.le_const_iff.mp ((S.match_const_iff.mpr h).ge.trans (e.trans (S.match_const_iff.mpr k).le))

variable {β : Type*} {m : Filter β}

theorem le_of_close [m.NeBot] {d : β → ℝ} (d0 : Tendsto d m (𝓝 0))
    (h : ∀ᶠ j in m, S.Le f (fun i => g i + d j * s i)) :
    S.Le f g := by
  refine S.relax fun ε hε => ?_
  obtain ⟨j, hj, je⟩ := (h.and (d0.eventually (gt_mem_nhds hε))).exists
  exact hj.trans (S.of_eventually (S.pos.mono fun i hi =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_of_lt je) hi.le)))

theorem le_of_close_left [m.NeBot] {d : β → ℝ} (ha : Tendsto d m (𝓝 a))
    (h : ∀ᶠ j in m, S.Le (fun i => d j * s i) g) :
    S.Le (fun i => a * s i) g := by
  have w : Tendsto (fun j => a-d j) m (𝓝 0) := by
    simpa only [sub_self] using tendsto_const_nhds (x := a) |>.sub ha
  exact S.le_of_close w (h.mono fun _ e => e.transfer (.of_forall fun _ => by linarith))

theorem le_of_close_right [m.NeBot] {d : β → ℝ} (ha : Tendsto d m (𝓝 a))
    (h : ∀ᶠ j in m, S.Le f (fun i => d j * s i)) :
    S.Le f (fun i => a * s i) := by
  have w : Tendsto (fun j => d j-a) m (𝓝 0) := by
    simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := a))
  exact S.le_of_close w (h.mono fun _ e => e.transfer (.of_forall fun _ => by linarith))

end IsScale

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
