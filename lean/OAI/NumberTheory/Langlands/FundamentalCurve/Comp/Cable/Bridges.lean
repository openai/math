module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
public import OAI.NumberTheory.Langlands.PrimeBasic

/-! Enough crossing duration over the split primes, relative to slot mass. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


def Bridges (I K : Box L) (d : ℝ) :=
  ∃ (P : Finset Nat.Primes) (b : Nat.Primes → ℝ),
    d ≤ ∑ r ∈ P, b r ∧
    ∀ r ∈ P, r ∈ t.split ∧ 5 ≤ r.val ∧ r ≠ t.p ∧ r ≠ t.q ∧ ∃ J ≤ I, Cross r 1 J K 0 (b r)

lemma leap {I K : Box L} (ha : K.age < I.age) (r : Nat.Primes)
    (h : logPrime r ∈ Set.Icc (K.band.hi-I.band.hi) (K.band.lo-I.band.lo)) :
    ∃ J ≤ I, Cross r 1 J K 0 ((I.age-K.age)*K.band.lower*deltaPrime r) := by
  refine ⟨I.withBand (K.band.shift (-logPrime r)), ?_, ⟨?_,ha,?_,?_⟩⟩
  · simp only [Box.le_iff, Box.withBand_band, Box.withBand_age, FBand.le_iff, FBand.shift_lo,
      FBand.shift_hi]
    exact ⟨⟨by linarith [h.2],by linarith [h.1]⟩,le_rfl⟩
  · simp [←FBand.shift_add]
  · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) K.band.lower_pos.le)
      (div_nonneg (logPrime_pos r).le (by positivity))
  · simp only [sub_zero,crossDepth,FBand.lower,deltaPrime,Box.withBand_band,Box.withBand_age,
      FBand.shift_lo]
    rw [min_eq_left (Real.exp_le_exp.mpr (by linarith [logPrime_pos r])),
      Real.exp_add,Real.exp_neg,logPrime,Real.exp_log (by exact_mod_cast r.property.pos)]
    exact (by ring : _ = _).le

open Filter Topology

lemma bridges {ℓ α : ℝ} (l : 0 < ℓ) (p : 0 < α) (a : α < 1) :
    ∃ δ, 0 < δ ∧ ∃ N, ∀ (I K : Box L), I.band.len = ℓ → K.band.len ≤ δ →
      K.age ≤ δ*I.age → N ≤ K.band.hi-I.band.hi →
      t.Bridges I K (α*t.mass I*K.band.upper) := by
  have g := t.law.g_pos
  have c : ∀ᶠ δ : ℝ in 𝓝[>] 0, α*ℓ*Real.exp δ < (1-δ)*(ℓ-2*δ) := by
    apply (Filter.Tendsto.eventually_lt (by fun_prop : ContinuousAt (fun x => α*ℓ*Real.exp x) 0)
      (by fun_prop : ContinuousAt (fun x => (1-x)*(ℓ-2*x)) 0)
      (by simp; nlinarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,r,u,v,s⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ℓ/2 ∧ δ < 1 ∧
      α*ℓ*Real.exp δ < (1-δ)*(ℓ-2*δ) :=
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))).and
        ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))).and c))).exists

  refine ⟨δ,r,?_⟩
  obtain ⟨z,hz⟩ := eventually_atTop.1 (t.law.pulse (w:=ℓ-δ) (by linarith)
    (show (ℓ-2*δ)/t.g < _ from (div_lt_div_iff_of_pos_right g).mpr (by linarith)))
  refine ⟨max (max z (Real.log 5)) (max (logPrime t.p) (logPrime t.q)+1), fun I K li lk age h => ?_⟩
  obtain ⟨h,h'⟩ := max_le_iff.mp h
  obtain ⟨h,five⟩ := max_le_iff.mp h
  obtain ⟨P,k,j⟩ := hz _ h
  have age' : K.age < I.age := age.trans_lt (by nlinarith [I.pos])
  refine ⟨P,(fun r => (I.age-K.age)*K.band.lower*deltaPrime r),?_,fun r pr => ⟨(k r pr).1,?_,?_,?_,leap age' r ⟨(k r pr).2.1,?_⟩⟩⟩
  · rw [←Finset.mul_sum]
    calc
      _ ≤ α*t.mass I*(K.band.lower*Real.exp δ) := by
        unfold FBand.upper FBand.lower
        have mass : 0 < t.mass I := div_pos I.mass_pos g
        gcongr
        rw [←Real.exp_add,Real.exp_le_exp]
        unfold FBand.len at lk; linarith
      _ ≤ ((1-δ)*I.age)*K.band.lower*((ℓ-2*δ)/t.g) := by
        rw [Reed.mass, Box.mass,li]
        field_simp
        linarith only [mul_le_mul_of_nonneg_right s.le (mul_pos I.pos K.band.lower_pos).le]
      _ ≤ _ := by
        have k := K.band.lower_pos
        have := sub_nonneg.mpr age'.le
        have : 0 ≤ ℓ-2*δ := by linarith
        gcongr
        linarith
  · have pos : (0:ℝ) < r.val := by exact_mod_cast r.prop.pos
    exact_mod_cast (Real.log_le_log_iff (by norm_num) pos).mp (five.trans (k _ pr).2.1)
  · rintro rfl; linarith [(k _ pr).2.1,le_max_left (logPrime t.p) (logPrime t.q)]
  · rintro rfl; linarith [(k _ pr).2.1,le_max_right (logPrime t.p) (logPrime t.q)]
  · unfold FBand.len at li lk; linarith [(k r pr).2.2]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
