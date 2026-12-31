module

public import OAI.NumberTheory.Langlands.Response
public import OAI.NumberTheory.Langlands.Explicit.Spectral
import OAI.NumberTheory.Langlands.ExplicitBasic

/-!
# Recurrence of a residual distribution

Combining the meromorphic explicit-formula distribution with spectral series.
Assumes only a right-tail bound and uniform continuity after smoothing.
-/

@[expose] public section
noncomputable section

open Complex Filter Set
open scoped Topology ComplexConjugate Classical

namespace OAI.NumberTheory.Langlands.Explicit

open Analysis.Langlands

lemma returns_phase {S : Set ℝ} (hs : S.Countable) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ t ∈ S, Tendsto (fun n ↦ phase t (u n)) atTop (𝓝 1) := by
  have : Countable S := hs.to_subtype
  let a (n : ℕ) (t : S) : ℂ := phase t n
  have hK : IsCompact {v : S → ℂ | ∀ t, v t ∈ Metric.sphere 0 1} :=
    isCompact_pi_infinite (fun _ ↦ isCompact_sphere _ _)
  obtain ⟨v,hv,m,hm,h⟩ := hK.tendsto_subseq (x := a) (by intro n t; simp [a])
  -- Choose the second index far enough ahead.
  let b n := m n + n
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _) tendsto_id
  refine ⟨fun n ↦ (m (b n) : ℝ) - m n,
    tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop, ?_⟩
  · rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hm.id_le (b n)
  · intro t ht
    have hx := tendsto_pi_nhds.mp h (⟨t,ht⟩ : S)
    have hn : v ⟨t,ht⟩ ≠ 0 := by
      intro he; simpa [he] using hv ⟨t,ht⟩
    simpa only [div_self hn, a, phase, ofReal_sub, mul_sub, exp_sub, Function.comp_def] using!
      (hx.comp hb).div hx hn

lemma returns_series {R c : ℝ → ℂ} {r : ℂ → ℂ}
    (h : Splits (fun y ↦ R y + expSeries c y) r) (hc : Summable c)
    (hr : ∃ C : ℝ, ∀ᶠ y in atTop, ‖R y‖ ≤ C)
    (hl : ∃ C : ℝ, ∀ᶠ y in atBot, ‖R y‖ ≤ C) (ht : TailUC R)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hp : ∀ t, c t ≠ 0 ∨ r (I*t) ≠ 0 → Tendsto (fun n ↦ phase t (u n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ R (u n)) atTop (𝓝 (R 0)) := by
  have aux {l : Filter ℝ} (hb : ∃ C : ℝ, ∀ᶠ y in l, ‖R y‖ ≤ C) :
      ∃ C : ℝ, ∀ᶠ y in l, ‖R y + expSeries c y‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C + ∑' t, ‖c t‖, hC.mono fun y hy ↦
      (norm_add_le _ _).trans (add_le_add hy (expSeries.norm_le hc y))⟩
  obtain ⟨_,_,e,hB⟩ := h.bandCondition (aux hr) (aux hl)
  have ht' : TailUC (expSeries c) := by
    refine expSeries.tendsto_sub hc (fun t _ ↦ ?_)
    simp only [add_sub_cancel_left]
    rw [← phase_zero t]
    exact ((continuous_phase _).tendsto _).comp tendsto_snd
  have ht'' : TailUC (fun y ↦ R y + expSeries c y) := by
    unfold TailUC at *
    simp_rw [add_sub_add_comm]
    exact (add_zero (0 : ℂ)) ▸ ht.add ht'
  have h1 := hB.returns e h.1 ht'' hu (fun t h ↦ hp t (.inr h))
  have h2 : Tendsto (fun n ↦ expSeries c (u n)) atTop (𝓝 (expSeries c 0)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact expSeries.tendsto_sub hc fun t ht ↦ by simpa using hp t (.inl ht)
  simpa using h1.sub h2

/-- Total coefficient of a polar term at one exponent. -/
def polarCoeff (p : Multiset (ℂ × ℂ)) (z : ℂ) : ℂ :=
  (p.map (fun i ↦ if i.1 = z then i.2 else 0)).sum

lemma polar_splits (p : Multiset (ℂ × ℂ)) (f : ℝ → ℂ) :
    Splits (fun y ↦ polarTerm p (slide f y)) (fun z ↦ polarCoeff p z * laplace f z) := by
  induction p using Multiset.induction_on with
  | empty => simpa [polarTerm,polarCoeff] using Splits.zero
  | @cons i p ih =>
    convert (Splits.pole i.1 (i.2 * laplace f i.1)).add ih using 1
    · ext y; simp [polarTerm,laplace_slide]; ring
    · ext z; by_cases h : i.1 = z <;> simp [polarCoeff,h,add_mul]

lemma polar_support (p : Multiset (ℂ × ℂ)) : (Function.support (polarCoeff p)).Finite := by
  induction p using Multiset.induction_on with
  | empty => simp [polarCoeff, Function.support]
  | @cons i p ih =>
    refine (ih.insert i.1).subset ?_
    intro z hz
    rcases eq_or_ne i.1 z with rfl | he
    · exact mem_insert ..
    exact mem_insert_of_mem _ (by simpa [Function.mem_support,polarCoeff,he] using hz)

/-- Recurs under a sequence of positive translations. -/
def Returns (R : (ℝ → ℂ) → ℂ) : Prop :=
  ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
    ∀ f, Test f → Tendsto (fun n ↦ R (slide f (u n))) atTop (𝓝 (R f))

def RightTame (R : (ℝ → ℂ) → ℂ) : Prop :=
  ∀ f, Test f → (∃ C : ℝ, ∀ᶠ y in atTop, ‖R (slide f y)‖ ≤ C) ∧
    TailUC (fun y ↦ R (slide f y))

variable {E : (ℝ → ℂ) → ℂ} {D : ExplicitData}
  {g r : ℂ → ℂ} {p : Multiset (ℂ × ℂ)}

lemma trace_polar_splits (hg : D.Witness g) (hm : SimpleMer g r) {f} (hf : Test f) :
    Splits (fun y ↦ D.trace (slide f y) - polarTerm p (slide f y))
      (fun z ↦ (r z - polarCoeff p z) * laplace f z) := by
  simp only [sub_mul]
  exact (hg.splits hm hf).sub (polar_splits p f)

lemma returns (ha : D.IsAnalytic) (hs : IsSpectral E)
    (ht : RightTame (fun f ↦ D.trace f - E f)) :
    Returns (fun f ↦ D.trace f - E f) := by
  obtain ⟨g,hg⟩ := ha.witness
  obtain ⟨r,hr⟩ := SimpleMer.of_order hg.meromorphic hg.simple
  obtain ⟨p,w,hw,he⟩ := hs.expansion
  change SpectralWeight w at hw
  obtain ⟨u,hu,hp⟩ := returns_phase (hw.countable_support.union
    ((hr.countable_support.union (polar_support p).countable).image im))
  refine ⟨u,hu,fun f hf ↦ ?_⟩
  let R := fun y ↦ D.trace (slide f y) - E (slide f y)
  let c := fun t ↦ w t * angFT f t
  have h : Splits (fun y ↦ R y + expSeries c y)
      (fun z ↦ (r z - polarCoeff p z) * laplace f z) := by
    convert trace_polar_splits (p := p) hg hr hf using 1
    funext y
    have e : E (slide f y) = polarTerm p (slide f y) + expSeries c y :=
      (he _ (hf.slide y).smooth (hf.slide y).compact).trans
        (congrArg _ (spectralTerm_translate ..))
    simp only [R, e]; ring
  suffices H : Tendsto (fun n ↦ R (u n)) atTop (𝓝 (R 0)) by simpa [R] using H
  refine returns_series h (hw.summable hf.smooth hf.compact)
    (ht _ hf).1 ?_ (ht _ hf).2 hu (fun t hn ↦ hp t ?_)
  · obtain ⟨C,hC⟩ := (ht _ hf.mirror).1
    refine ⟨C,(tendsto_neg_atBot_atTop.eventually hC).mono fun y hy ↦ ?_⟩
    have e : conj (R y) =
        D.trace (slide (mirror f) (-y)) - E (slide (mirror f) (-y)) := by
      rw [← mirror_slide]
      unfold mirror R
      rw [map_sub, D.trace_conj, hs.hermitian _ (hf.slide y).smooth (hf.slide y).compact,
        starRingEnd_self_apply]
    rwa [← norm_conj, e]
  · rcases hn with hn | hn
    · exact .inl (left_ne_zero_of_mul hn)
    · refine .inr ⟨I*t,?_,by simp⟩
      by_contra! hn'
      simp only [mem_union,Function.mem_support,not_or,not_not] at hn'
      simp [hn'.1,hn'.2] at hn

end OAI.NumberTheory.Langlands.Explicit
