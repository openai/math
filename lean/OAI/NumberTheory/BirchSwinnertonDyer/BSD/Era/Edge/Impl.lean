module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Pre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Chebotarev
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic

/-! # Sharp transfer at the prime squares for rational AVs -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge

open MeasureTheory Set Filter
open scoped Topology

open BSDSpec Abelian BSDSpec.Sonar BSD.Sonar

private abbrev PlacesQ := FinitePrime ℚ

private def t (v : PlacesQ) : ℝ := Real.log (q v)
private def c (A : Points ℚ) (v : PlacesQ) : ℂ :=
  tones A.euler v 2 / (q v : ℂ)^2
private def wgt (v : PlacesQ) : ℝ := t v / q v

private lemma q_one (v : PlacesQ) : 1 < (q v : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

private lemma qp (v : PlacesQ) : 0 < (q v : ℝ) :=
  zero_lt_one.trans (q_one v)

private lemma tp (v : PlacesQ) : 0 ≤ t v :=
  Real.log_nonneg (q_one v).le

private lemma teq (p : FPlace ℚ) :
    q (FPlace.equivPrime p) = (p.p : ℕ) :=
  p.q_eq.symm

private lemma fin (x : ℝ) : {v | t v ≤ x}.Finite := by
  apply ((P1.finite_place_log_le ℚ x).image FPlace.equivPrime).subset
  intro v hv
  obtain ⟨p,rfl⟩ := FPlace.equivPrime.surjective v
  exact ⟨p, by simpa [t,teq] using hv, rfl⟩

private def weight (x h : ℝ) (v : PlacesQ) : ℝ :=
  if t v - x ∈ Ico (-h) (2*h) then wgt v else 0

private lemma budget (h : ℝ) (hp : 0 < h) :
    ∀ᶠ x in atTop, ∑' v, weight x h v ≤ 4*h := by
  have L := @P1.chebotarev_log ℚ _ _ _ (IsGalois.self ℚ) univ univ_mem 1 (-h) (2*h)
    (show -h ≤ 2*h by linarith)
  have k (p : FPlace ℚ) : p.localDegree = 1 := Module.finrank_self ℚ_[p.p]
  have fr (p : FPlace ℚ) : p.frobOver ℚ = 1 := Subsingleton.elim _ _
  have H : Tendsto (fun x => ∑' v, weight x h v) atTop (𝓝 (2*h - -h)) := by
    simp_rw [← FPlace.equivPrime.tsum_eq (weight _ h)]
    rw [show Module.finrank ℚ ℚ = 1 from Module.finrank_self ℚ] at L
    rw [Nat.cast_one, div_one] at L
    apply L.congr
    intro x
    refine tsum_congr fun p => ?_
    rw [weight, wgt, t, teq]
    split
    next h =>
      rw [indicator_of_mem]
      · simp [k]
      · exact ⟨mem_univ _, fr p, h⟩
    next h =>
      exact indicator_of_notMem (fun hk => h hk.2.2) _
  exact H.eventually (ge_mem_nhds (by linarith : 2*h - -h < 4*h))

variable {A : Points ℚ}

private lemma cb (ha : A.IsAV) (v : PlacesQ) :
    ‖c A v‖ ≤ (↑(2*A.dim) : ℝ) / q v := by
  rw [c, tones, norm_div, norm_pow, Complex.norm_natCast]
  have hv := qp v
  rw [div_le_iff₀ (by positivity)]
  apply ((ha.wellTuned v).norm_jet 2).trans
  rw [Real.sq_sqrt hv.le]
  exact le_of_eq (by field_simp)

private lemma slow (ha : A.IsAV) : Slow (step t (c A)) := by
  let D : ℝ := ↑(2*A.dim)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨8*D, by positivity, fun h hh => ?_⟩
  have hp := hh.1
  filter_upwards [budget h hp, eventually_ge_atTop (2*h)] with x hx hx2
  intro y hy
  have hx0 : 0 ≤ x := by linarith
  let s := (fin (x + 2*h)).toFinset
  rw [tsum_eq_sum (s := s)] at hx
  swap
  · intro v hv
    rw [weight, _root_.ite_eq_right]
    rintro ⟨_,h'⟩
    apply hv
    exact (fin _).mem_toFinset.mpr (show t v ≤ x + 2*h by linarith)
  rw [step_finite (fin (x + 2*h)) (by grind : y ≤ _),
    step_finite (fin (x + 2*h)) (by linarith : x ≤ _), ← Finset.sum_sub_distrib]
  rw [show 8*D*h = 2*D*(4*h) by ring]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) hx0).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [weight]
  by_cases hw : t v - x ∈ Ico (-h) (2*h)
  · rw [_root_.ite_eq_left hw, wgt]
    calc
      _ ≤ (2*t v) * ‖c A v‖ := by
        have : x ≤ 2*t v := by linarith [hw.1]
        exact mul_le_mul this (by split_ifs <;> simp) (norm_nonneg _) (hx0.trans this)
      _ ≤ 2*t v * (D / q v) :=
        mul_le_mul_of_nonneg_left (cb ha v) (by linarith [tp v])
      _ = _ := by ring
  · have e : t v ≤ y ↔ t v ≤ x := by rw [mem_Ico] at hw; grind
    rw [_root_.ite_eq_right hw, if_congr e rfl rfl, sub_self, norm_zero, mul_zero, mul_zero]

private lemma square_sum (A : Points ℚ) {y : ℝ} (hy : 0 ≤ y) :
    (∑ᶠ v : PlacesQ,
      if Real.exp (y/2) < (q v : ℝ) ∧ (q v : ℝ) ≤ Real.exp y
        then tones A.euler v 2 / (q v : ℂ)^2 else 0) =
      step t (c A) y - step t (c A) (y/2) := by
  simp_rw [← Real.log_le_iff_le_exp (qp _), ← Real.lt_log_iff_exp_lt (qp _)]
  change (∑ᶠ v, if y/2 < t v ∧ t v ≤ y then c A v else 0) = _
  have le : y/2 ≤ y := by linarith
  rw [step_finite (fin y) le_rfl, step_finite (fin y) le, ← Finset.sum_sub_distrib,
    finsum_eq_sum_of_support_subset (s := (fin y).toFinset)]
  · apply Finset.sum_congr rfl
    intro v _
    grind
  · intro v hv
    have h : t v ≤ y := by
      by_contra hn
      exact hv (_root_.ite_eq_right (fun e => hn e.2))
    simpa using h

theorem sharp_impl (ha : A.IsAV)
    (h : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧
      ∀ z : ℂ, 0 < z.re →
        HasSum (fun v => Complex.exp (-z * Real.log (q v)) *
          tones A.euler v 2 / (q v : ℂ)^2) (F z + A.tau * Complex.log z)) :
    Tendsto (fun y : ℝ =>
      let x := ∑ᶠ v : FinitePrime ℚ,
        if (q v : ℝ) ≤ Real.exp y then Real.log (A.normalized v 1) else 0
      (y:ℂ) * ((x:ℂ) - stream q (tones A.euler) y - (A.tau:ℂ) / 2 * Real.log 2))
      atTop (𝓝 0) := by
  have : Countable PlacesQ := Countable.of_equiv _ FPlace.equivPrime
  have hlog : LogEdge t (c A) A.tau := by
    simpa only [LogEdge, c, t, mul_div_assoc] using h
  obtain ⟨η,hη,C,hC⟩ := ha.stream_approx
  have lim : Tendsto (fun y : ℝ => y * (C * Real.exp (-η*y))) atTop (𝓝 0) := by
    have l : Tendsto (fun y : ℝ => η*y) atTop atTop :=
      tendsto_id.const_mul_atTop hη
    have d := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp l).const_mul (C/η)
    rw [mul_zero] at d
    apply d.congr
    intro y
    rw [Function.comp_apply, pow_one, neg_mul]
    field_simp
  have tri {f g : ℝ → ℂ} (hg : Tendsto g atTop (𝓝 0))
      (hd : Tendsto (fun y => f y - g y) atTop (𝓝 0)) :
      Tendsto f atTop (𝓝 0) := by simpa using hd.add hg
  apply tri (hlog.sharp tp fin (slow ha))
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop 1] with y hy
  have hy0 : 0 ≤ y := by linarith
  have est := hC y hy
  dsimp only at est ⊢
  rw [square_sum A hy0] at est
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy0, delta,
    _root_.ite_eq_left hy0, sub_sub_sub_cancel_right, ← neg_sub (step _ _ y),
    neg_div, sub_neg_eq_add]
  exact mul_le_mul_of_nonneg_left est hy0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge
