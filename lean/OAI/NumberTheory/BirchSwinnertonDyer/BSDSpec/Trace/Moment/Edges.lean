module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Sparse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrameQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Rebate

/-!
# The two window estimates
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment

open Abelian Sonar MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
open Scan Sums Set Real

variable {η Z : ℝ} {d : ℕ}

lemma saving_cost (K : Type) [Field K] [NumberField K] {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) :
    saving (cost K d m) = 1 / (cost K d m + 1) := by
  unfold saving U P maxBeta
  rw [min_eq_right (by linarith [cost_lower K hd hm])]
  ring

/-! ### Mixed (first powers) -/

private lemma window_raw (X Y : FinitePrime K → ℂ) (M : ℂ)
    (r : Rate (aggregate q (fun v => X v * conj (Y v) / q v)) 0 0 M Z)
    (hη : 0 < η) (he : η < saving Z) :
    ∃ C > (0:ℝ), ∀ a : ℝ, 1 ≤ a → ∀ f : ℝ → ℂ, (∀ᶠ t in atTop, f t = 0) →
      ∀ V, VariationBound f (Ici a) V →
        ‖(∑ᶠ v ∈ {v | a ≤ log (q v)},
            (log (q v) : ℂ)^2 / (q v : ℂ)^2 * X v * conj (Y v) * f (log (q v)))
          - M * (∫ t in Ici a, (t : ℂ) * f t)‖ ≤ C * exp (-η*a) * V := by
  obtain ⟨C,d,e⟩ := weight_log.weighted (goodQ_q K) r hη he
  refine ⟨C,d,fun a ha f hf V hv => ?_⟩
  have h := e a (logRoof.trans ha) f hf V hv
  rw [disc] at h
  refine le_trans (le_of_eq (congrArg (‖·‖) (congrArg₂ (· - ·) ?_
    (congrArg (M * ·) ?_)))) h
  · refine finsum_mem_congr rfl (fun v _ => ?_)
    rw [Real.exp_neg, Real.exp_log (q_pos (goodQ_q K) v)]
    push_cast
    ring
  · refine setIntegral_congr_fun measurableSet_Ici (fun t _ => ?_)
    rw [Real.exp_neg]
    have nt : (exp t : ℂ) ≠ 0 := by exact_mod_cast (exp_pos t).ne'
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp

variable {ι κ : Type}

private lemma rate_sum (b : ι → FinitePrime K → ℂ) (m : ι → ℂ)
    (r : ∀ i, Rate (aggregate q (b i)) 0 0 (m i) Z)
    (hz : 0 ≤ Z) (s : Finset ι) :
    Rate (aggregate q (fun v => ∑ i ∈ s, b i v)) 0 0 (∑ i ∈ s, m i) Z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Rate.zero_aggregate le_rfl le_rfl hz (.of_forall fun _ => rfl)
  | @insert i s h ih =>
    simp only [Finset.sum_insert h]
    exact (goodQ_q K).rate_add (r i) ih (.of_forall fun _ => rfl)

theorem hom_window [Fintype ι] [Fintype κ] (A : ι → Points K) (B : κ → Points K)
    (u : ι → ℂ) (w : κ → ℂ)
    (hA : ∀ i, (A i).IsAV) (hB : ∀ j, (B j).IsAV)
    (hd : 0 < d) (da : ∀ i, (A i).dim ≤ d) (db : ∀ j, (B j).dim ≤ d)
    (X Y : FinitePrime K → ℂ)
    (hX : ∀ᶠ v in cofinite, X v = ∑ i, u i * tones (A i).euler v 1)
    (hY : ∀ᶠ v in cofinite, Y v = ∑ j, w j * tones (B j).euler v 1)
    (hη : 0 < η) (he : η < 1 / (cost K d 1 + 1)) :
    ∃ C > (0:ℝ), ∀ a : ℝ, 1 ≤ a → ∀ f : ℝ → ℂ, (∀ᶠ t in atTop, f t = 0) →
      ∀ V, VariationBound f (Ici a) V →
        ‖(∑ᶠ v ∈ {v | a ≤ log (q v)},
            (log (q v) : ℂ)^2 / (q v : ℂ)^2 * X v * conj (Y v) * f (log (q v)))
          - (∑ i, ∑ j, u i * conj (w j) * ((A i).homDim (B j) : ℂ)) *
              (∫ t in Ici a, (t : ℂ) * f t)‖ ≤ C * exp (-η*a) * V := by
  rw [← saving_cost K hd Nat.one_pos] at he
  apply window_raw _ _ _ _ hη he
  let b i j v := u i * conj (w j) * mixed (A i) (B j) v
  have hz : 0 ≤ cost K d 1 := by linarith [cost_lower K hd Nat.one_pos]
  refine (rate_sum (fun i v => ∑ j, b i j v)
    (fun i => ∑ j, u i * conj (w j) * ((A i).homDim (B j) : ℂ))
    (fun i => rate_sum (b i) (fun j => _) (fun j => ?_) hz _) hz _).congr_aggregate ?_
  · exact (mixed_rate _ _ (hA i) (hB j) d hd (da i) (db j)).smul_aggregate _
      (.of_forall fun _ => rfl)
  · filter_upwards [hX,hY] with v hx hy
    rw [hx, hy, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [map_mul, (hB j).conj_tones]
    unfold b mixed
    ring

theorem diagonal_proof (A B : Points K) (e : A.Coeff) (f : B.Coeff) (D E : EulerProduct K)
    (hA : A.IsAV) (hB : B.IsAV) (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hD : IsProj A e D) (hE : IsProj B f E) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ a : ℝ, 1 ≤ a → ∀ w : ℝ → ℂ,
      HasCompactSupport w → Function.support w ⊆ Set.Ici a →
      ∀ V : ℝ, VariationBound w Set.univ V →
        ‖(∑ᶠ v : FinitePrime K, atom q (tones D) (v,0) * conj (atom q (tones E) (v,0))
              * w (Real.log (q v)))
          - (A.corner B e f : ℂ) * (∫ t : ℝ, (t : ℂ) * w t)‖ ≤ C * Real.exp (-η * a) * V := by
  obtain ⟨Z,r⟩ := projected_rate A B e f D E hA hB he hf hD hE
  obtain ⟨η,hη,h⟩ := exists_between (saving_pos r.Z_nonneg)
  obtain ⟨C,d,bd⟩ := window_raw (fun v => tones D v 1) (fun v => tones E v 1) _ r hη h
  refine ⟨η,hη,C,d,fun a ha w hc hs V hv => ?_⟩
  have off (t) (ht : t ∉ Ici a) : w t = 0 := by_contra fun hn => ht (hs hn)
  have cutoff : ∀ᶠ t in atTop, w t = 0 := by
    obtain ⟨b,hb⟩ := hc.bddAbove
    filter_upwards [eventually_gt_atTop b] with t ht
    exact by_contra fun hn => ht.not_ge (hb (subset_tsupport _ hn))
  have hw := bd a ha w cutoff V (hv.mono_set (subset_univ _))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by rw [off t ht, mul_zero])] at hw
  rw [← finsum_mem_univ]
  refine le_trans (le_of_eq (congrArg (fun x : ℂ => ‖x - _‖)
    (finsum_move (subset_univ _) ?_ ?_))) hw
  · intro v _ hv
    rw [off _ hv, mul_zero]
  · intro v _
    simp only [atom, Sonar.size, zero_add, pow_one, map_div₀, map_natCast, map_mul, map_neg,
      Complex.conj_ofReal]
    ring

/-! ### Squares -/

private lemma squares_raw (A : Points K) (r : Rate (aggregate q (twice A)) 0 0 (-(A.tau : ℂ)) Z)
    (hη : 0 < η) (h : η < saving Z)
    (a : FinitePrime K → ℂ) (ha : ∀ᶠ v in cofinite, a v = tones A.euler v 2) :
    ∃ C > (0 : ℝ), ∀ x y : ℝ, 2 ≤ y → y ≤ x →
      ‖(∑ᶠ v : FinitePrime K,
          if y < (q v : ℝ) ∧ (q v : ℝ) ≤ x then a v / (q v : ℂ)^2 else 0)
        + (A.tau : ℂ) * log (log x / log y)‖ ≤ C * y ^ (-η) := by
  have r' : Rate (aggregate q (fun v => a v / (q v : ℂ))) 0 0 (-(A.tau : ℂ)) Z :=
    r.congr_aggregate (ha.mono fun v hv => by rw [hv, twice])
  obtain ⟨C,d,bd⟩ := rebate (goodQ_q K) r' hη h
  refine ⟨C,d,fun x y hy hxy => ?_⟩
  have py : 0 < y := by linarith
  have px : 0 < x := py.trans_le hxy
  have l := log_le_log (by norm_num) hy
  have ly := log_le_log py hxy
  have hw := bd _ l _ ly
  rw [neg_mul, sub_neg_eq_add] at hw
  rw [Real.rpow_def_of_pos py, mul_comm (log y), ← finsum_mem_univ]
  have mem (v : FinitePrime K) : log (q v) ∈ Ioc (log y) (log x) ↔
      y < (q v : ℝ) ∧ (q v : ℝ) ≤ x := by
    have pv := q_pos (goodQ_q K) v
    rw [mem_Ioc, log_lt_log_iff py pv, log_le_log_iff pv px]
  refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z + _‖)
    (finsum_move (subset_univ _) ?_ ?_))) hw
  · intro v _ hv
    rw [_root_.ite_eq_right (fun h => hv ((mem v).mpr h))]
  · intro v hv
    rw [_root_.ite_eq_left ((mem v).mp hv), sq, div_div]

theorem squares_factors (A : Points K) (hA : A.IsAV)
    [Fintype ι] (X : ι → Points K) (hX : ∀ i, (X i).IsAV)
    (hi : A.Isogenous (Points.pi X))
    (hd : 0 < d) (hx : ∀ i, (X i).dim ≤ d)
    (hη : 0 < η) (h : η < 1 / (cost K d 1 + 1))
    (a : FinitePrime K → ℂ) (ha : ∀ᶠ v in cofinite, a v = tones A.euler v 2) :
    ∃ C > (0 : ℝ), ∀ x y : ℝ, 2 ≤ y → y ≤ x →
      ‖(∑ᶠ v : FinitePrime K,
          if y < (q v : ℝ) ∧ (q v : ℝ) ≤ x then a v / (q v : ℂ)^2 else 0)
        + (A.tau : ℂ) * log (log x / log y)‖ ≤ C * y ^ (-η) := by
  rw [← saving_cost K hd Nat.one_pos] at h
  exact squares_raw A (twice_rate_pi A hA X hX hi d hd hx) hη h a ha

theorem squares_proof (A : Points K) (hA : A.IsAV) :
    ∃ η > (0:ℝ), ∃ C > (0 : ℝ), ∀ x y : ℝ, 2 ≤ y → y ≤ x →
      ‖(∑ᶠ v : FinitePrime K,
          if y < (q v : ℝ) ∧ (q v : ℝ) ≤ x then tones A.euler v 2 / (q v : ℂ)^2 else 0)
        + (A.tau : ℂ) * log (log x / log y)‖ ≤ C * y ^ (-η) := by
  have r := twice_rate A hA (A.dim + 1) (by omega) (by omega)
  obtain ⟨η,hη,h⟩ := exists_between (saving_pos r.Z_nonneg)
  exact ⟨η,hη,squares_raw A r hη h (fun v => tones A.euler v 2) (.of_forall fun _ => rfl)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment
