module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler.Analytic

/-!
# The q-expansion argument

Consider an analytic projective family with a Mahler relation (Samples).
Taking ratios by a common denominator f of minimum order, we obtain
analytic functions d(q) satisfying algebraic dependences with d(q⁴). This
also holds for f(q⁴)/f(q). These functions therefore have tight arithmetic
control by the preceding lemmas, letting us recover f and the entire family
up to a scalar.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler

open PowerSeries Filter _root_.Topology OAI.NumberTheory.Transcendence

variable {ι : Type} (K : Type) [Field K] [Algebra K ℂ]

/-- A nonconstant analytic projective family. Assume that, after rescaling,
its values at q, q⁴, q¹⁶ belong to a common field of joint trdeg ≤ 1. -/
structure Samples (f : ι → ℂ → ℂ) where
  hol (i) : At (f i)
  wave : ¬ ∃ (g : ℂ → ℂ) (v : ι → ℂ), ∀ i, ∀ᶠ q in 𝓝 0, f i q = v i * g q
  F : ℂ → Subfield ℂ
  c : ℂ → ℂ
  low : ∀ᶠ q in 𝓝[≠] 0,
    ∀ a ∈ F q, ∀ b ∈ F q, ¬ AlgebraicIndependent K ![a,b]
  scaled (i : ι) (n : ℕ) (le : n ≤ 2) :
    ∀ᶠ q in 𝓝[≠] 0, ∃ a ∈ F q, f i (q ^ (4^n)) = a * c q

namespace Samples
variable {K} {f : ι → ℂ → ℂ} (s : Samples K f)

include s in
lemma bottom : ∃ j, T (f j) ≠ 0 ∧ ∀ i, (T (f j)).order ≤ (T (f i)).order := by
  have : ∃ i, T (f i) ≠ 0 := by
    by_contra! h
    refine s.wave ⟨0,0, fun i => ?_⟩
    simpa only [EventuallyEq,Pi.zero_apply,zero_mul] using (taylorSeries_eq_zero_iff (s.hol i)).mp (h i)
  let d i := (T (f i)).order
  obtain ⟨i,hi⟩ := this
  obtain ⟨j,-,hj⟩ := (InvImage.wf d wellFounded_lt).has_min Set.univ ⟨i,trivial⟩
  have lo (x) : d j ≤ d x := not_lt.mp (hj x trivial)
  exact ⟨j, order_eq_top.not.mp (lt_of_le_of_lt (lo i)
    (lt_top_iff_ne_top.mpr (order_eq_top.not.mpr hi))).ne, lo⟩

def Fits (d : ℂ → ℂ) :=
  At d ∧ ∀ n : ℕ, n ≤ 1 → ∀ᶠ q in 𝓝[≠] 0, d (q ^ (4^n)) ∈ s.F q

lemma fits_ratio {j} (ne : T (f j) ≠ 0) (i : ι) (m : ℕ) (hm : m ≤ 1)
    (d) (hd : At d)
    (eq : (fun q => f i (q ^ (4^m))) =ᶠ[𝓝 0] d*f j) : s.Fits d := by
  have nz := (s.hol j).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (mt (taylorSeries_eq_zero_iff (s.hol j)).mpr ne)
  refine ⟨hd, fun n hn => ?_⟩
  have t : Tendsto (fun q : ℂ => q ^ (4^n)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [zero_pow] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0:ℂ)))).pow (4^n)
    · filter_upwards [self_mem_nhdsWithin] with q h using pow_ne_zero _ h
  filter_upwards [t.eventually nz,
    (t.mono_right nhdsWithin_le_nhds).eventually eq,
    s.scaled j n (by omega), s.scaled i (n+m) (by omega)] with q nz e b a
  obtain ⟨x,hx,a⟩ := a
  obtain ⟨y,hy,b⟩ := b
  rw [pow_add, pow_mul] at a
  rw [← mul_div_cancel_right₀ (d _) nz, ← Pi.mul_apply, ← e,a,b,
    mul_div_mul_right _ _ (right_ne_zero_of_mul (b ▸ nz))]
  exact (s.F q).div_mem hx hy

variable [Countable K]

lemma fit_tidy {d g} (hd : s.Fits d) (hg : s.Fits g) (hg' : Rolling (T g)) :
    Tidy K (T d) := by
  have : CharZero K := CharZero.of_module ℂ
  refine tidy ?_ hg' ?_
  · rw [← T_four hd.1]
    apply series_dep hd.1 hd.1.comp4
    filter_upwards [s.low,hd.2 0 (by decide),hd.2 1 le_rfl] with q h a b
    simp at a b
    exact h _ a _ b
  · apply series_dep hd.1 hg.1
    filter_upwards [s.low,hd.2 0 (by decide),hg.2 0 (by decide)] with q h a b
    simp at a b
    exact h _ a _ b

lemma lead_C (a : ℂ) : lead (C a) = a := by
  by_cases h : a = 0
  · simp [lead,h]
  have : order (C a) = 0 := by
    rw [← not_ne_iff, order_ne_zero_iff_constCoeff_eq_zero]
    simpa using h
  simp [lead,this]

include s
lemma scale : ∃ a : ℂ, a ≠ 0 ∧ ∀ i, Tidy K (C a * T (f i)) := by
  obtain ⟨j,ne,min⟩ := s.bottom
  choose d hd e t using fun i => ratio (s.hol i) (s.hol j) ne (min i)
  have fit i := s.fits_ratio ne i 0 (by decide) (d i) (hd i) (by simpa using e i)
  obtain ⟨k,hk⟩ : ∃ k, Rolling (T (d k)) := by
    by_contra! h
    refine s.wave ⟨f j,fun i => d i 0,fun i => ?_⟩
    filter_upwards [e i, quiet (hd i) (fun z => z (h i))] with q eq hq
    rw [eq,Pi.mul_apply,hq]
  have o : (T (f j)).order ≤ (T (f j ∘ four)).order := by
    rw [T_four (s.hol j),fourth,order_expand]
    simpa using nsmul_le_nsmul_left (show 0 ≤ (T (f j)).order from zero_le) (show 1 ≤ 4 by decide)
  obtain ⟨b,hb,eb,tb⟩ := ratio (s.hol j).comp4 (s.hol j) ne o
  have bt := s.fit_tidy (s.fits_ratio ne j 1 le_rfl b hb (by simp only [pow_one]; exact eb))
    (fit k) hk
  rw [T_four (s.hol j)] at tb
  let a := (lead (T (f j)))⁻¹
  have l : lead (C a * T (f j)) = 1 := by
    rw [lead_mul,lead_C,inv_mul_cancel₀ (lead_ne.mpr ne)]
  have base : Tidy K (C a * T (f j)) := by
    refine recover (lead_ne.mp (by rw [l]; exact one_ne_zero)) (by rw [l];exact isAlgebraic_one) ?_ bt
    rw [map_mul,tb,mul_left_comm,fourth,expand_C]
  refine ⟨a,inv_ne_zero (lead_ne.mpr ne), fun i => ?_⟩
  rw [t i,mul_left_comm]
  exact (s.fit_tidy (fit i) (fit k) hk).mul base

lemma normalized (j m) (i) :
    Tidy K (C ((coeff m (T (f j)))⁻¹) * T (f i)) := by
  obtain ⟨a,na,h⟩ := s.scale
  have c := (h j).alg m
  rw [coeff_C_mul] at c
  have t := (tidy_C c.inv).mul (h i)
  rwa [← mul_assoc,← map_mul,mul_inv_rev,inv_mul_cancel_right₀ na] at t

lemma one {j m} (e : coeff m (T (f j)) = 1) (i) : Tidy K (T (f i)) := by
  simpa [e] using s.normalized j m i

end Samples

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler
