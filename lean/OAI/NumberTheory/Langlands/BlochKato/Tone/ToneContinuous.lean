module

public import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Continuity of tone state

For fixed finite alphabet, nearby tones refine the order pattern; map back monotonically
to use one common set of product coordinates, hence a Euclidean distance estimate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open Lab EN
open scoped Classical

variable {A B : Lab finiteKit}
  {ι κ : Type} [Fintype ι] [Fintype κ] {L : ι → Lab finiteKit} {K : κ → Lab finiteKit}

open Filter Set
open scoped Topology

variable (G : Geo finiteKit) {t u : Tone A}

lemma dist_state_remap_le (ht : Good t) {f : ℝ → ℝ} (hf : Monotone f)
    {d : ℝ} (hd : ∀ x, |x - f x| ≤ d) :
    dist (state G t) (state G (remap f t)) ≤ d * Real.sqrt (rate G A) := by
  have hd' := (abs_nonneg _).trans (hd 0)
  obtain ⟨_, _, _, p, s, rfl⟩ := ht
  rw [remap_ofParts _ _ hf, state_eq_flat, state_eq_flat]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [flat_dist_sq, mul_pow, Real.sq_sqrt (rate_nonneg ..), rate_parts G p, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hd _)).1 (abs_le.mp (hd _)).2)
      (rate_nonneg ..)

lemma remap_of_pattern (diag : ∀ a, t a a = 0)
    (ord : ∀ a b c e, u a b ≤ u c e → t a b ≤ t c e)
    {d : ℝ} (hd : 0 ≤ d) (near : ∀ a b, |u a b - t a b| ≤ d) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, |x - f x| ≤ d) ∧ remap f u = t := by
  let s (x : ℝ) : Set ℝ :=
    {y | y ≤ x - d ∨ ∃ a b, u a b ≤ x ∧ t a b = y}
  have lower x : x - d ∈ s x := .inl le_rfl
  have upper x : x + d ∈ upperBounds (s x) := by
    rintro y (hy | ⟨a, b, h, rfl⟩)
    · linarith
    · linarith [(abs_le.mp (near a b)).1]
  refine ⟨fun x => sSup (s x), ?_, ?_, ?_⟩
  · intro x y hxy
    refine csSup_le_csSup ⟨_, upper y⟩ ⟨_, lower x⟩ ?_
    rintro z (hz | ⟨a, b, h, e⟩)
    · exact .inl (by linarith)
    · exact .inr ⟨a, b, h.trans hxy, e⟩
  · intro x
    have lo := le_csSup ⟨_, upper x⟩ (lower x)
    have hi := csSup_le ⟨_, lower x⟩ (fun _ hz => upper x hz)
    rw [abs_le]
    constructor <;> linarith
  · funext a b
    rw [remap]
    split
    · subst b; exact (diag a).symm
    apply le_antisymm
    · apply csSup_le ⟨_, lower _⟩
      rintro z (hz | ⟨c, e, h, rfl⟩)
      · linarith [(abs_le.mp (near a b)).2]
      · exact ord _ _ _ _ h
    · exact le_csSup ⟨_, upper _⟩ (.inr ⟨a, b, le_rfl, rfl⟩)

lemma dist_state_zero_le {d : ℝ} (ht : ∀ a b, |t a b| ≤ d) :
    dist (state G t) 0 ≤ d * Real.sqrt (rate G A) := by
  have hd : 0 ≤ d := (abs_nonneg _).trans (ht Classical.ofNonempty Classical.ofNonempty)
  by_cases hg : Good t
  · obtain ⟨f, hf, hx, he⟩ := remap_of_pattern (t := 0) (u := t)
      (fun _ => rfl) (fun _ _ _ _ _ => le_rfl) hd (by simpa)
    simpa [he] using dist_state_remap_le G hg hf hx
  · rw [state, ite_eq_right hg, dist_self]
    positivity

lemma eventually_remap (t : Tone A) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ u in 𝓝 t, Good u →
      ∃ f : ℝ → ℝ, Monotone f ∧ (∀ x, |x - f x| ≤ d) ∧ remap f u = t := by
  have tend (a b : A) : Tendsto (fun u : Tone A => u a b) (𝓝 t) (𝓝 (t a b)) :=
    ((continuous_apply b).comp (continuous_apply a)).continuousAt
  have diag : ∀ᶠ u : Tone A in 𝓝 t, ∀ a, u a a = 0 → t a a = 0 := by
    rw [eventually_all]
    intro a
    by_cases h : t a a = 0
    · simp [h]
    · exact ((tend a a).eventually_ne h).mono fun _ hn hu => (hn hu).elim
  have ord : ∀ᶠ u : Tone A in 𝓝 t, ∀ a b c e, u a b ≤ u c e → t a b ≤ t c e := by
    simp only [eventually_all]
    intro a b c e
    by_cases h : t a b ≤ t c e
    · simp [h]
    · exact ((tend c e).eventually_lt (tend a b) (not_le.mp h)).mono
        fun _ hl hu => (not_le.mpr hl hu).elim
  have near : ∀ᶠ u : Tone A in 𝓝 t, ∀ a b, |u a b - t a b| ≤ d := by
    simp only [eventually_all]
    intro a b
    exact ((tend a b).eventually (Metric.ball_mem_nhds _ hd)).mono
      fun _ hu => (show dist _ _ < d from hu).le
  filter_upwards [diag, ord, near] with u diag ord near hu
  exact remap_of_pattern (fun a => diag a (hu.self a)) ord hd.le near

lemma isClosed_good : IsClosed {t : Tone A | Good t} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro t ht
  filter_upwards [eventually_remap t zero_lt_one] with u hu gu
  obtain ⟨_, hf, _, he⟩ := hu gu
  exact ht (he ▸ gu.remap hf)

lemma continuousOn_state : ContinuousOn (state G) {t : Tone A | Good t} := by
  intro t _
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, h⟩ : ∃ d > 0, d * Real.sqrt (rate G A) < ε := by
    refine ⟨ε / (Real.sqrt (rate G A) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_remap t hd),
    self_mem_nhdsWithin] with u hu gu
  obtain ⟨f, hf, hx, he⟩ := hu gu
  rw [← he]
  exact (dist_state_remap_le G gu hf hx).trans_lt h

open MeasureTheory in
lemma stronglyMeasurable_state : StronglyMeasurable (state G : Tone A → State G A) := by
  apply stronglyMeasurable_of_restrict_of_restrict_compl isClosed_good.measurableSet
  · exact (continuousOn_state G).domRestrict.stronglyMeasurable
  · have : {t : Tone A | Good t}ᶜ.domRestrict (state G) = fun _ => 0 := by
      funext t
      exact ite_eq_right t.property
    rw [this]
    exact stronglyMeasurable_const

lemma continuous_ofParts (p : Parts A L) : Continuous (ofParts p) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [ofParts]
  split_ifs with h
  · exact Continuous.finset_sup'_apply (f := fun i (s : ι → ℝ) => s i) h
      fun i _ => continuous_apply i
  · exact continuous_const

lemma continuous_full (A : Lab finiteKit) : Continuous (full A) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [full]; split_ifs <;> fun_prop

lemma continuous_single {Y : Type*} (f : A → Y) : Continuous (single f) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [single]; split_ifs <;> fun_prop

lemma continuous_pull (e : A → B) : Continuous (pull e) :=
  continuous_pi fun a => continuous_pi fun b =>
    (continuous_apply (e b)).comp (continuous_apply (e a))

lemma continuous_product : Continuous (fun z : Tone A × Tone B => product z.1 z.2) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [product]; split_ifs <;> fun_prop

lemma continuous_shift : Continuous (fun z : Tone A × ℝ => shift z.1 z.2) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [shift]; split_ifs <;> fun_prop

end OAI.NumberTheory.Langlands.BlochKato.Tone
