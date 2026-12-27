module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Lat

variable {P : Probe.{u}} {I J : Type*} {X Y Z : I → Lat P}

/-- The tolerance exp(-t) in the capacity estimates. -/
def err (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-t))

/-- Tameness for the denominator part. Uniform bound up to a common
denominator depending only on the test parameter. -/
def DenomTame (u : I → ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ Q : Growth, ∀ t : ℝ, 1 ≤ t →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (Q t) ∧
      ∀ i, |u i| ≤ t → (m • f i).denom ≤ err t

@[gcongr]
theorem err_anti {s t : ℝ} (h : s ≤ t) : err t ≤ err s := by
  unfold err; gcongr

@[simp] theorem err_pos (t : ℝ) : 0 < err t := by unfold err; positivity
@[simp] theorem err_lt_top (t : ℝ) : err t < ⊤ := ENNReal.ofReal_lt_top
@[simp] theorem err_zero : err 0 = 1 := by simp [err]

theorem mul_err_le {t c : ℝ} {n : ℕ} (hn : n ≤ Real.exp c) :
    n * err (t + c) ≤ err t := by
  unfold err
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
  rw [← Real.exp_add, show c + -(t+c) = -t by ring]

theorem add_err_le (t : ℝ) : err (t + 1) + err (t + 1) ≤ err t := by
  simpa [two_mul] using mul_err_le (n := 2) (t := t) (c := 1)
    (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1)

theorem sum_err_le {ι : Type*} {t c : ℝ} {f : ι → ℝ≥0∞} {s : Finset ι}
    (hs : s.card ≤ Real.exp c) (hf : ∀ i ∈ s, f i ≤ err (t + c)) : ∑ i ∈ s, f i ≤ err t :=
  le_trans (Finset.sum_le_card_nsmul s f _ hf) (by simpa using mul_err_le hs)

variable {u v : I → ℝ} {f g : ∀ i, X i ⟶ Y i}

namespace DenomTame

theorem reindex (hf : DenomTame u f) (r : J → I) :
    DenomTame (fun j ↦ u (r j)) (fun j ↦ f (r j)) := by
  obtain ⟨Q, h⟩ := hf
  refine ⟨Q, fun t ht ↦ ?_⟩
  obtain ⟨m, hm, hb, hf⟩ := h t ht
  exact ⟨m, hm, hb, fun j ↦ hf _⟩

theorem mono (hf : DenomTame u f) (hu : Poly v u) : DenomTame v f := by
  obtain ⟨Q, h⟩ := hf
  obtain ⟨R, hr⟩ := hu
  refine ⟨Q.comp (Growth.id + R), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht' : t ≤ t + R t := le_add_of_nonneg_right (R.nonneg t)
  obtain ⟨m, hm, hb, hf⟩ := h _ (ht.trans ht')
  refine ⟨m, hm, by simpa [ht0], fun i hi ↦ le_trans (hf i ?_) (err_anti ht')⟩
  exact (hr i).trans ((R.mono hi).trans (le_add_of_nonneg_left ht0))

theorem of_surjective {r : J → I} (hr : Function.Surjective r)
    (hf : DenomTame (fun j ↦ u (r j)) (fun j ↦ f (r j))) : DenomTame u f := by
  obtain ⟨Q, h⟩ := hf
  refine ⟨Q, fun t ht ↦ ?_⟩
  obtain ⟨m, hm, hb, hf⟩ := h t ht
  refine ⟨m, hm, hb, fun i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hr i
  exact hf j

theorem congr (hf : DenomTame u f) (h : ∀ i, f i = g i) : DenomTame u g := funext h ▸ hf

theorem of_denom_le {X' Y' : I → Lat P} {g : ∀ i, X' i ⟶ Y' i} (hf : DenomTame u f)
    (h : ∀ (m : ℕ), 0 < m → ∀ i, (m • g i).denom ≤ (m • f i).denom) : DenomTame u g := by
  obtain ⟨Q, hq⟩ := hf
  refine ⟨Q, fun t ht ↦ ?_⟩
  obtain ⟨m, hm, hb, hf⟩ := hq t ht
  exact ⟨m, hm, hb, fun i hi ↦ (h m hm i).trans (hf i hi)⟩

theorem of_integral (hf : ∀ i, (f i).Integral) : DenomTame u f :=
  ⟨0, fun _ _ ↦ ⟨1, by decide, by simp, fun i _ ↦ by simp [(hf i).denom_eq_zero]⟩⟩

theorem zero : DenomTame u (fun i ↦ (0 : X i ⟶ Y i)) := of_integral (by simp)

theorem id : DenomTame u (fun i ↦ 𝟙 (X i)) := of_integral (by simp)

theorem neg (hf : DenomTame u f) : DenomTame u (fun i ↦ -f i) :=
  hf.of_denom_le (by simp)

theorem zsmul (hf : DenomTame u f) (a : I → ℤ) : DenomTame u (fun i ↦ a i • f i) := by
  apply hf.of_denom_le
  intro m _ i
  rw [smul_comm]
  exact denom_zsmul ..

private theorem binary {X₁ Y₁ X₂ Y₂ : I → Lat P}
    {g : ∀ i, X₁ i ⟶ Y₁ i} {k : ∀ i, X₂ i ⟶ Y₂ i}
    (hf : DenomTame u f) (hg : DenomTame u g)
    (hk : ∀ (m n : ℕ) i, ((m*n) • k i).denom ≤ (m • f i).denom + (n • g i).denom) :
    DenomTame u k := by
  obtain ⟨Q, hq⟩ := hf
  obtain ⟨R, hr⟩ := hg
  refine ⟨(Q + R).comp (Growth.id + 1), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht' : t ≤ t+1 := by linarith
  obtain ⟨m, hm, hmb, hf⟩ := hq _ (ht.trans ht')
  obtain ⟨n, hn, hnb, hg⟩ := hr _ (ht.trans ht')
  refine ⟨m*n, Nat.mul_pos hm hn, ?_, ?_⟩
  · simp [ht0, Real.exp_add]
    gcongr
  intro i hi
  exact (hk m n i).trans
    ((add_le_add (hf i (hi.trans ht')) (hg i (hi.trans ht'))).trans (add_err_le _))

theorem add (hf : DenomTame u f) (hg : DenomTame u g) : DenomTame u (fun i ↦ f i + g i) := by
  apply binary hf hg
  intro m n i
  rw [smul_add]
  refine (denom_add ..).trans (add_le_add ?_ ?_)
  · rw [Nat.mul_comm, mul_smul]; exact denom_nsmul ..
  · rw [mul_smul]; exact denom_nsmul ..

theorem sub (hf : DenomTame u f) (hg : DenomTame u g) : DenomTame u (fun i ↦ f i - g i) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem comp {g : ∀ i, Y i ⟶ Z i} (hf : DenomTame u f) (hg : DenomTame u g) :
    DenomTame u (fun i ↦ f i ≫ g i) := by
  apply binary hf hg
  intro m n i
  rw [mul_smul, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp]
  exact denom_comp ..

theorem pad (p : I → Prop) [DecidablePred p]
    (hf : DenomTame (fun i : Subtype p ↦ u i) (fun i ↦ f i)) :
    DenomTame u (fun i ↦ if p i then f i else 0) := by
  obtain ⟨Q, hq⟩ := hf
  refine ⟨Q, fun t ht ↦ ?_⟩
  obtain ⟨m, hm, hb, hf⟩ := hq t ht
  refine ⟨m, hm, hb, fun i hi ↦ ?_⟩
  beta_reduce
  split
  · rename_i h; exact hf ⟨i, h⟩ hi
  · simp

theorem cases (p : I → Prop)
    (h₁ : DenomTame (fun i : Subtype p ↦ u i) (fun i ↦ f i))
    (h₂ : DenomTame (fun i : {i // ¬p i} ↦ u i) (fun i ↦ f i)) :
    DenomTame u f := by
  classical
  apply ((pad p h₁).add (pad (fun i ↦ ¬ p i) h₂)).congr
  intro i
  by_cases p i <;> simp [*]

/-- Sums over moderate index types. -/
theorem sum {κ : I → Type*} [∀ i, Fintype (κ i)] (f : ∀ i, κ i → (X i ⟶ Y i))
    (hc : Moderate u (fun i ↦ Fintype.card (κ i)))
    (hf : DenomTame (fun k : Σ i, κ i ↦ u k.1) (fun k ↦ f k.1 k.2)) :
    DenomTame u (fun i ↦ ∑ j, f i j) := by
  obtain ⟨R, hr⟩ := hc.bound
  obtain ⟨Q, hq⟩ := hf
  refine ⟨Q.comp (Growth.id + R), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht' : t ≤ t + R t := le_add_of_nonneg_right (R.nonneg t)
  obtain ⟨m, hm, hb, hf⟩ := hq _ (ht.trans ht')
  refine ⟨m, hm, by simpa [ht0], fun i hi ↦ ?_⟩
  rw [Finset.smul_sum]
  refine (denom_sum ..).trans (sum_err_le (c := R t) ?_ fun j _ ↦ hf ⟨i, j⟩ (hi.trans ht'))
  rw [Finset.card_univ]
  exact (le_abs_self _).trans ((hr i).trans (Real.exp_le_exp.mpr (R.mono hi)))

/-- Denominator bound used for products of polynomially many factors.
We take a denominator m common to all factors, then raise m to a
uniform (polynomially bounded) upper bound on the number of factors. -/
theorem of_prod_bound {κ : I → Type*} [∀ i, Fintype (κ i)]
    {X₁ Y₁ : ∀ i, κ i → Lat P} (f : ∀ i j, X₁ i j ⟶ Y₁ i j)
    (hc : Poly u (fun i ↦ Fintype.card (κ i)))
    (hf : DenomTame (fun k : Σ i, κ i ↦ u k.1) (fun k ↦ f k.1 k.2))
    (hg : ∀ (m : ℕ) i, ((m ^ Fintype.card (κ i)) • g i).denom ≤ ∑ j, (m • f i j).denom) :
    DenomTame u g := by
  obtain ⟨R, hr⟩ := hc
  obtain ⟨Q, hq⟩ := hf
  refine ⟨R * Q.comp (Growth.id + R), fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have ht' : t ≤ t + R t := le_add_of_nonneg_right (R.nonneg t)
  obtain ⟨m, hm, hb, hf⟩ := hq _ (ht.trans ht')
  refine ⟨m ^ ⌊R t⌋₊, pow_pos hm _, ?_, fun i hi ↦ ?_⟩
  · rw [Nat.cast_pow]
    apply le_trans (pow_le_pow_left₀ (by positivity) hb _)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    simp [ht0]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (R.nonneg _)) (Q.nonneg _)
  have hc : Fintype.card (κ i) ≤ R t := (le_abs_self _).trans ((hr i).trans (R.mono hi))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_floor hc)
  rw [hk, Nat.add_comm, pow_add, mul_smul]
  refine (denom_nsmul ..).trans ((hg m i).trans (sum_err_le (c := R t) ?_
    fun j _ ↦ hf ⟨i, j⟩ (hi.trans ht')))
  rw [Finset.card_univ]
  linarith [Real.add_one_le_exp (R t)]

theorem of_seq (hf : ∀ r : ℕ → I, DenomTame (fun n ↦ u (r n)) (fun n ↦ f (r n))) :
    DenomTame u f := by
  cases isEmpty_or_nonempty I
  · exact of_integral (fun i ↦ isEmptyElim i)
  by_contra h
  unfold DenomTame at h
  push Not at h
  choose t ht h using fun n : ℕ ↦ h ((2 + Growth.id) ^ n)
  choose! i hi h using h
  obtain ⟨Q, hq⟩ := hf fun k ↦ i k.unpair.1 k.unpair.2
  obtain ⟨n, hn⟩ := Q.power
  obtain ⟨m, hm, hb, hf⟩ := hq _ (ht n)
  have hb' : m ≤ Real.exp (((2 + Growth.id) ^ n).eval (t n)) := by
    have ht0 : 0 ≤ t n := zero_le_one.trans (ht n)
    exact hb.trans (Real.exp_le_exp.mpr (by simpa [ht0] using hn _ ht0))
  specialize hf (n.pair m)
  beta_reduce at hf
  rw [Nat.unpair_pair] at hf
  exact (h n m hm hb').not_ge (hf (hi n m hm hb'))

theorem of_nsmul {n : ℕ} (hn : 0 < n) (hf : DenomTame u (fun i ↦ n • f i)) :
    DenomTame u f := by
  obtain ⟨Q, hq⟩ := hf
  refine ⟨Q + Growth.const n, fun t ht ↦ ?_⟩
  obtain ⟨m, hm, hb, hf⟩ := hq t ht
  refine ⟨m*n, Nat.mul_pos hm hn, ?_, fun i hi ↦ by rw [mul_smul]; exact hf i hi⟩
  rw [Nat.cast_mul, Growth.add_apply, Growth.const_apply, Real.exp_add]
  gcongr
  apply le_trans (le_abs_self _)
  linarith [Real.add_one_le_exp |(n : ℝ)|]

/-- Test the denominator bound at polynomially bounded expenditures.
(This is a consequence; not claimed equivalent, since we don't ask
for a common denominator in the conclusion.) -/
theorem test (hf : DenomTame u f) {v : J → ℝ} (r : J → I)
    (hu : Poly v (fun j ↦ u (r j))) (t : J → ℝ) (ht : Poly v t) :
    ∃ m : J → ℕ, (∀ j, 0 < m j) ∧ Moderate v (fun j ↦ m j) ∧
      ∀ j, (m j • f (r j)).denom ≤ err (t j) := by
  obtain ⟨Q, h⟩ := hf
  choose m hm hb h using fun j ↦ h (max (max |u (r j)| (t j)) 1) (le_max_right ..)
  refine ⟨m, hm, ?_, fun j ↦ ?_⟩
  · apply (((hu.abs.max ht).max (.const _ 1)).growth Q).exp.of_le'
    intro j
    simpa using hb j
  · exact (h j _ ((le_max_left ..).trans (le_max_left ..))).trans
      (err_anti ((le_max_right ..).trans (le_max_left ..)))

end DenomTame
end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
