module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Nu
import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy

open Flat Frequency MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology

/-!
Gaussian rigidity. In a Euclidean flat, `rent` has two asymptotics:
* log D × width + O(1), by Vandermonde
* log D × gwidth + O(1), by the one-row integral.
-/

variable {E K : Type} [Field K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma hsum D : (harmonic D : ℝ) = ∑ n ∈ Finset.range D, coeff 1 n := by
  simp [harmonic,coeff]

def piece (D n : ℕ) (r : ℝ) := max (coeff 1 n * r - (D:ℝ)⁻¹) 0

lemma piece_le {r : ℝ} (hr : 0 ≤ r) (D n : ℕ) : piece D n r ≤ coeff 1 n * r :=
  max_le (sub_le_self _ (by positivity)) (mul_nonneg (coeff_pos one_pos n).le hr)

lemma low {r : ℝ} (hr : 0 ≤ r) {D : ℕ} (hd : 0 < D) {N} (h : D ≤ N) :
    Real.log D * r - 1 ≤ ∑ n ∈ Finset.range N, piece D n r := calc
  _ ≤ ↑(harmonic D) * r - 1 := by
    gcongr
    exact (Real.log_le_log (by positivity) (by push_cast; linarith)).trans
      (log_add_one_le_harmonic D)
  _ = ∑ n ∈ Finset.range D, (coeff 1 n * r - (D:ℝ)⁻¹) := by
    simp [hsum,Finset.sum_mul, Finset.sum_sub_distrib, hd.ne']
  _ ≤ ∑ n ∈ Finset.range D, piece D n r := Finset.sum_le_sum (fun _ _ => le_max_left ..)
  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ => le_max_right ..)

lemma high {r : ℝ} (hr : 0 ≤ r) {D : ℕ} (hd : 0 < D) (N : ℕ) :
    ∑ n ∈ Finset.range N, piece D n r ≤ Real.log D * r + r^2 := by
  induction N with
  | zero =>
    have := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hd)
    rw [Finset.range_zero,Finset.sum_empty]
    positivity
  | succ n ih =>
    by_cases g : coeff 1 n * r ≤ (D:ℝ)⁻¹
    · rwa [Finset.sum_range_succ,piece,max_eq_right (sub_nonpos.mpr g),add_zero]
    push Not at g
    unfold coeff at g
    field_simp at g
    have h : (harmonic (n+1) : ℝ) ≤ Real.log D + r := by
      have lr := Real.log_le_sub_one_of_pos (show 0 < (↑(n+1):ℝ) / D by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at lr
      have e : (↑(n+1):ℝ) / D ≤ r := by field_simp; push_cast; linarith
      linarith [harmonic_le_one_add_log (n+1)]
    have f := mul_le_mul_of_nonneg_right h hr
    rw [hsum,Finset.sum_mul,add_mul,←sq] at f
    exact le_trans (Finset.sum_le_sum (fun i _ => piece_le hr D i)) f

lemma packet_sum {F : E → ℝ} (cF : Continuous F) (nF : ∀ q, 0 ≤ F q)
    (hF : ∀ (c : ℝ) q, 0 ≤ c → F (c • q) = c * F q)
    {D : ℕ} (hd : 0 < D) {G : E → ℝ}
    (e : ∀ q, G q = max (F q - (D:ℝ)⁻¹) 0) (iG : Integrable G (nu 1)) :
    (∫ q, G q ∂nu 1) - Real.log D * zed ℝ * (∫ q, F q ∂stdGaussian E) ∈
      Set.Icc (-2) (2 * ∫ q, F q ^ 2 ∂packet) := by
  cases subsingleton_or_nontrivial E
  · have : F = 0 := by
      ext q
      have t := hF 0 q le_rfl
      rwa [Subsingleton.elim ((0:ℝ) • q) q,zero_mul] at t
    simp [nu_zero,this]
  have i2 : Integrable (fun q => F q ^ 2) packet := by
    obtain ⟨C,h⟩ := bound_hom cF hF
    refine (packet_sq.const_mul (C^2)).mono' (by fun_prop) (Eventually.of_forall fun q => ?_)
    simpa [mul_pow] using sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (h q)) |>.mpr (h q)
  have iF : Integrable F packet := by
    refine ((integrable_const (1:ℝ)).add i2).mono' cF.aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    simp [abs_of_nonneg (nF q)]
    nlinarith [sq_nonneg (F q-1)]
  have ip n : Integrable (fun q => piece D n (F q)) packet :=
    ((iF.const_mul _).sub (integrable_const _)).sup (integrable_const _)
  have t := (hasSum_nu one_pos iG (by rw [funext e]; fun_prop)).tendsto_sum_nat
  refine isClosed_Icc.mem_of_tendsto (t.sub_const _) ?_
  filter_upwards [eventually_ge_atTop D] with N hN
  have g n q : G (coeff 1 n • q) = piece D n (F q) := by
    rw [e,hF _ _ (coeff_pos one_pos n).le]; rfl
  simp only [div_one,g,←Finset.mul_sum,←integral_finsetSum _ (fun n _ => ip n)]
  have si := integrable_finsetSum (Finset.range N) (fun n _ => ip n)
  have l := integral_mono ((iF.const_mul _).sub (integrable_const (1:ℝ))) si
    (fun q => low (nF q) hd hN)
  have u := integral_mono si ((iF.const_mul _).add i2)
    (fun q => high (nF q) hd N)
  rw [integral_sub' (iF.const_mul _) (integrable_const _)] at l
  rw [integral_add' (iF.const_mul _) i2] at u
  simp [integral_const_mul,packet_hom cF hF] at l u
  constructor <;> linarith

lemma viaLog {x y : ℝ} (A B : ℝ)
    (h : ∀ D : ℕ, 0 < D → Real.log D * (x-y) ∈ Set.Icc A B) : x = y := by
  have t := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  by_contra! ne
  rcases sub_ne_zero.mpr ne |>.lt_or_gt with g|g
  · obtain ⟨D,d,k⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (t.eventually (eventually_gt_atTop (A/(x-y))))).exists
    exact (h D d).1.not_gt ((div_lt_iff_of_neg g).mp k)
  · obtain ⟨D,d,k⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (t.eventually (eventually_gt_atTop (B/(x-y))))).exists
    exact (h D d).2.not_gt ((div_lt_iff₀ g).mp k)

lemma width_eq_impl (p : TF E K) (hp : p.Realizes) (hl : p.Large) (s : Finset E) :
    p.width s = gwidth s := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [gwidth]
  obtain ⟨x,hx⟩ := id hs
  let F q := s.sup' hs (⟪·,q⟫) - ⟪x,q⟫
  have nF q : 0 ≤ F q := sub_nonneg.mpr (Finset.le_sup' (⟪·,q⟫) hx)
  have cF : Continuous F := by unfold F; fun_prop
  have hF (a : ℝ) q (ha : 0 ≤ a) : F (a • q) = a * F q := by
    simp [F,inner_smul_right,mul_sub,Finset.mul₀_sup' ha]
  rw [show gwidth s = zed ℝ * ∫ q, F q ∂stdGaussian E by
    unfold F
    rw [gwidth_eq]
    rw [_root_.dite_eq_left hs,zed_real,integral_sub (int_support hs) (int_lin x),lin_mean,sub_zero]]
  apply viaLog (-2 - p.width s * Real.log (1+p.width s))
    (2 * (∫ q, F q ^ 2 ∂packet) + s.card)
  intro D hd
  let c : Clause E := ⟨(x,0),ends s D⟩
  have hc : c.Proper := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    exact Or.inl (neg_lt_zero.mpr (by positivity))
  have e q : c.gap q = max (F q - (D:ℝ)⁻¹) 0 := by
    rw [Clause.gap]
    obtain ⟨y,hy,ey⟩ := Finset.exists_mem_eq_sup' hs (⟪·,q⟫)
    simp only [F,ey]
    apply le_antisymm
    · rw [sub_le_iff_le_add,Clause.profile_le]
      simp [c,Clause.pairs,ends,Pair.eval]
      intro a ha
      rw [←sub_le_iff_le_add,←sub_le_iff_le_add]
      exact le_max_of_le_left (by linarith [Finset.le_sup' (⟪·,q⟫) ha])
    · apply max_le
      · rw [le_sub_iff_add_le,Clause.le_profile]
        refine ⟨(y,-(D:ℝ)⁻¹), by simp [c,Clause.pairs,ends,hy],?_⟩
        simp [Pair.eval,c]
        linarith
      · exact c.gap_nonneg q
  obtain ⟨l,u⟩ := packet_sum cF nF hF hd e (hc.integrable_gap 1)
  have r : rent p x s D = _ := hc.formula hp one_pos
  have a := upper hl hx hd
  have b := lower hl hx hd
  rw [r,EReal.coe_le_coe_iff] at a b
  constructor <;> linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Copy
