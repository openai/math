module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Arena
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.PolyBound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Tate

/-!
# Disk analytic functions and coefficients

The disk is the closed unit disk, and the analytic functions are the uniform closure
of the polynomials, i.e. the one-variable Tate algebra.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open AlgebraicGeometry.Langlands

open Filter Topology

open Polynomial

abbrev DiskPt (K : Type*) [Norm K] := {x : K // ‖x‖ ≤ 1}

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K]

def diskEval (x : DiskPt K) : TateAlg Unit K →ₐ[K] K :=
  TateAlg.eval K (fun _ => x.val) (fun _ => .of_norm_le_one x.property)

lemma norm_diskEval (x : DiskPt K) (F : TateAlg Unit K) : ‖diskEval x F‖ ≤ ‖F‖ :=
  TateAlg.norm_eval_le _ _ _ (fun _ => x.property) _

lemma dist_diskEval (x : DiskPt K) (F G : TateAlg Unit K) :
    dist (diskEval x F) (diskEval x G) ≤ dist F G := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_diskEval ..

lemma diskEval_poly (x : DiskPt K) (P : K[X]) :
    diskEval x (TateAlg.ofPolynomial P) = P.eval x.val := by
  have eq : (diskEval x).comp TateAlg.ofPolynomial = aeval x.val := by
    ext
    simp [diskEval]
  simpa using DFunLike.congr_fun eq P

variable [IsAlgClosed K]

lemma exists_norm_diskEval (F : TateAlg Unit K) : ∃ x, ‖F‖ ≤ ‖diskEval x F‖ := by
  obtain rfl | h := eq_or_ne F 0
  · exact ⟨⟨0, by simp⟩, by simp⟩
  obtain ⟨P, hp⟩ := TateAlg.denseRange_ofPolynomial.exists_dist_lt F (norm_pos_iff.mpr h)
  obtain ⟨a, ha, he⟩ := exists_poly_norming P
  let x : DiskPt K := ⟨a, ha.le⟩
  have he' : ‖F‖ ≤ ‖diskEval x (TateAlg.ofPolynomial P)‖ := by
    have h' := IsUltrametricDist.norm_add_le_max
      (F - TateAlg.ofPolynomial P) (TateAlg.ofPolynomial P)
    rw [sub_add_cancel, ← dist_eq_norm] at h'
    rw [diskEval_poly]
    exact ((le_max_iff.mp h').resolve_left hp.not_ge).trans he
  refine ⟨x, ?_⟩
  have heq := Ultra.norm_eq (((dist_diskEval x ..).trans_lt hp).trans_le he')
  exact he'.trans_eq heq.symm

lemma norm_le_of_diskEval {c : ℝ} {F : TateAlg Unit K}
    (h : ∀ x, ‖diskEval x F‖ ≤ c) : ‖F‖ ≤ c :=
  (exists_norm_diskEval F).elim (fun x hx => hx.trans (h x))

lemma dist_le_of_diskEval {c : ℝ} {F G : TateAlg Unit K}
    (h : ∀ x, dist (diskEval x F) (diskEval x G) ≤ c) : dist F G ≤ c := by
  rw [dist_eq_norm]
  exact norm_le_of_diskEval (fun x => by rw [map_sub, ← dist_eq_norm]; exact h x)

lemma unit_diskEval (F : TateAlg Unit K) (h : ∀ x, diskEval x F ≠ 0) : IsUnit F := by
  by_contra hn
  obtain ⟨x, hx, he⟩ := tate_exists_zero (Ideal.span {F})
    (mt Ideal.span_singleton_eq_top.mp hn)
  let y : DiskPt K := ⟨x (), hx ()⟩
  have eq : diskEval y = TateAlg.eval K x (fun i => .of_norm_le_one (hx i)) := by
    rfl
  exact h y (by rw [eq]; exact he F (Ideal.subset_span (by simp)))

lemma closed_diskEval {f : DiskPt K → K}
    (h : ∀ ε : ℝ, 0 < ε → ∃ F, ∀ x, dist (f x) (diskEval x F) ≤ ε) :
    ∃ F, ∀ x, diskEval x F = f x := by
  obtain ⟨e, e_m, e_pos, e_lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose F hF using fun n => h (e n) (e_pos n)
  have hc : CauchySeq F := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (e_lim.eventually (gt_mem_nhds hε)).exists
    exact ⟨N, fun n hn => lt_of_le_of_lt (dist_le_of_diskEval
      (fun x => Ultra.trans (((dist_comm ..).trans_le (hF n x)).trans (e_m.antitone hn))
        (hF N x))) hN⟩
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨G, fun x => ?_⟩
  have ht : Tendsto (fun n => dist (f x) (diskEval x (F n))) atTop
      (𝓝 (dist (f x) (diskEval x G))) :=
    tendsto_const_nhds.dist (((TateAlg.continuous_eval ..).tendsto G).comp hG)
  have := le_of_tendsto_of_tendsto' ht e_lim (fun n => hF n x)
  exact (dist_eq_zero.mp (le_antisymm this dist_nonneg)).symm

variable (K) in
def diskArena : Arena K (DiskPt K) where
  Reg f := ∃ F, ∀ x, diskEval x F = f x
  const a := ⟨algebraMap _ _ a, fun x => (diskEval x).commutes a⟩
  add := by
    rintro f g ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨F + G, fun x => by rw [map_add, hF, hG]⟩
  mul := by
    rintro f g ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨F * G, fun x => by rw [map_mul, hF, hG]⟩
  inv := by
    rintro f c ⟨F, hF⟩ hc hb
    obtain ⟨u, rfl⟩ := unit_diskEval F (fun x => by rw [hF]; exact norm_pos_iff.mp (hc.trans_le (hb x)))
    refine ⟨↑u⁻¹, fun x => eq_inv_of_mul_eq_one_right ?_⟩
    rw [← hF, ← map_mul]
    simp
  approx h := closed_diskEval (fun ε hε => by
    obtain ⟨g, ⟨G, hG⟩, hg⟩ := h ε hε
    exact ⟨G, fun x => (hG x).symm ▸ hg x⟩)
  bdd := by
    rintro f ⟨F, hF⟩
    exact ⟨‖F‖, fun x => by rw [← hF]; exact norm_diskEval ..⟩

variable {f g : DiskPt K → K}

lemma disk_reg_iff :
    (diskArena K).Reg f ↔ ∃ F, ∀ x, diskEval x F = f x := Iff.rfl

lemma disk_reg_poly (P : K[X]) : (diskArena K).Reg (fun x => P.eval x.val) :=
  ⟨_, fun _ => diskEval_poly _ P⟩

lemma disk_reg_val : (diskArena K).Reg (fun x => x.val) := by
  simpa using disk_reg_poly (K := K) X

def diskSeries (f : DiskPt K → K) : TateAlg Unit K :=
  Classical.epsilon fun F => ∀ x, diskEval x F = f x

lemma diskSeries_spec (hf : (diskArena K).Reg f) : ∀ x, diskEval x (diskSeries f) = f x :=
  Classical.epsilon_spec hf

lemma diskSeries_eq {F} (h : ∀ x, diskEval x F = f x) : diskSeries f = F := by
  rw [← dist_le_zero]
  exact dist_le_of_diskEval (fun x => by
    rw [diskSeries_spec ⟨_, h⟩, h, dist_self])

def diskCoeff (f : DiskPt K → K) (n : ℕ) : K :=
  TateAlg.coeffOne n (diskSeries f)

lemma diskCoeff_bound (hf : (diskArena K).Reg f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (n : ℕ) :
    ‖diskCoeff f n‖ ≤ C :=
  (TateAlg.norm_coeffOne_le ..).trans
    (norm_le_of_diskEval (fun x => by rw [diskSeries_spec hf]; apply hb))

lemma diskCoeff_poly (P : K[X]) (n : ℕ) :
    diskCoeff (fun x => P.eval x.val) n = P.coeff n := by
  rw [diskCoeff, diskSeries_eq (fun x => diskEval_poly x P), TateAlg.coeffOne_ofPolynomial]

lemma diskCoeff_const (a : K) (n : ℕ) :
    diskCoeff (fun _ => a) n = if n = 0 then a else 0 := by
  simpa [coeff_C] using diskCoeff_poly (C a) n

lemma diskCoeff_val (n : ℕ) :
    diskCoeff (fun x : DiskPt K => x.val) n = if n = 1 then 1 else 0 := by
  simpa [coeff_X, eq_comm] using diskCoeff_poly (X : K[X]) n

lemma diskCoeff_add (hf : (diskArena K).Reg f) (hg : (diskArena K).Reg g) (n : ℕ) :
    diskCoeff (fun x => f x + g x) n = diskCoeff f n + diskCoeff g n := by
  unfold diskCoeff
  rw [← map_add, diskSeries_eq (F := diskSeries f + diskSeries g)]
  intro x
  rw [map_add, diskSeries_spec hf, diskSeries_spec hg]

lemma diskCoeff_mul (hf : (diskArena K).Reg f) (hg : (diskArena K).Reg g) (n : ℕ) :
    diskCoeff (fun x => f x * g x) n =
      ∑ p ∈ Finset.antidiagonal n, diskCoeff f p.1 * diskCoeff g p.2 := by
  unfold diskCoeff
  rw [diskSeries_eq (F := diskSeries f * diskSeries g), TateAlg.coeffOne_mul]
  intro x
  rw [map_mul, diskSeries_spec hf, diskSeries_spec hg]

lemma disk_approx (hf : (diskArena K).Reg f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : K[X], ∀ x, dist (f x) (P.eval x.val) ≤ ε := by
  obtain ⟨P, hP⟩ := TateAlg.denseRange_ofPolynomial.exists_dist_lt (diskSeries f) hε
  exact ⟨P, fun x => by
    rw [← diskSeries_spec hf, ← diskEval_poly]
    exact (dist_diskEval ..).trans hP.le⟩

lemma diskCoeff_tail (hf : (diskArena K).Reg f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (x : DiskPt K) (n : ℕ) :
    dist (f x) (∑ i ∈ Finset.range n, diskCoeff f i * x.val ^ i) ≤ C * ‖x.val‖ ^ n := by
  have hC : ‖diskSeries f‖ ≤ C :=
    norm_le_of_diskEval (fun x => by rw [diskSeries_spec hf]; apply hb)
  rw [← diskSeries_spec hf]
  unfold diskCoeff
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  generalize diskSeries f = F
  refine TateAlg.denseRange_ofPolynomial.induction_on F ?_ ?_
  · apply isClosed_le
    · apply Continuous.dist
      · exact TateAlg.continuous_eval ..
      · exact continuous_finsetSum _ fun i _ => (TateAlg.continuous_coeffOne i).mul_const _
    · exact continuous_norm.mul_const _
  intro P
  rw [diskEval_poly, eval_eq_sum_range' (show P.natDegree < n + (P.natDegree + 1) by omega),
    Finset.sum_range_add, dist_eq_norm]
  simp only [TateAlg.coeffOne_ofPolynomial, add_sub_cancel_left]
  apply Ultra.sum (by positivity)
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_mul (by simpa using TateAlg.norm_coeffOne_le (TateAlg.ofPolynomial P) (n + i))
    (pow_le_pow_of_le_one (norm_nonneg _) x.property (Nat.le_add_right ..))
    (by positivity) (norm_nonneg _)

lemma diskCoeff_estimate (hf : (diskArena K).Reg f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (n : ℕ) (x : DiskPt K) (hx : x.val ≠ 0) :
    dist (diskCoeff f n)
      ((f x - ∑ i ∈ Finset.range n, diskCoeff f i * x.val ^ i) * (x.val ^ n)⁻¹) ≤ C * ‖x.val‖ := by
  rw [dist_comm, dist_eq_norm, ← div_eq_mul_inv, div_sub' (pow_ne_zero n hx),
    norm_div, norm_pow,
    mul_comm _ (diskCoeff f n)]
  rw [div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) n)]
  simpa [dist_eq_norm, Finset.sum_range_succ, sub_add_eq_sub_sub, pow_succ', ← mul_assoc] using diskCoeff_tail hf hb x (n+1)

lemma Arena.reg_diskCoeff {Ω : Type*} (A : Arena K Ω) {f : Ω → DiskPt K → K}
    (ha : ∀ t, (diskArena K).Reg (f t)) (hc : ∀ x, A.Reg (fun t => f t x))
    {C : ℝ} (hb : ∀ t x, ‖f t x‖ ≤ C)
    (n : ℕ) : A.Reg (fun t => diskCoeff (f t) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    refine A.approx (fun ε hε => ?_)
    obtain ⟨a, ha0, ha'⟩ := NormedField.exists_norm_lt K
      (lt_min zero_lt_one (div_pos hε (show 0 < |C| + 1 by positivity)))
    let x : DiskPt K := ⟨a, (lt_min_iff.mp ha').1.le⟩
    refine ⟨_, ?_, fun t =>
      (diskCoeff_estimate (ha t) (hb t) n x (norm_pos_iff.mp ha0)).trans ?_⟩
    · exact A.mul (A.sub (hc x) (A.sum (fun i hi =>
        A.mul (ih i (Finset.mem_range.mp hi)) (A.const _)))) (A.const _)
    · have h := (lt_div_iff₀' (by positivity : 0 < |C| + 1)).mp (lt_min_iff.mp ha').2
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) ha0.le) h.le

lemma diskCoeff_mem (hf : (diskArena K).Reg f) {E : Subfield K}
    (hc : IsClosed (E : Set K)) {π : K} (hπ : π ∈ E) (hn : π ≠ 0) (hlt : ‖π‖ < 1)
    (he : ∀ x : DiskPt K, x.val ∈ E → f x ∈ E)
    (n : ℕ) : diskCoeff f n ∈ E := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply hc.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨C, hb⟩ := (diskArena K).bdd hf
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).const_mul C
    rw [mul_zero] at ht
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    let x : DiskPt K := ⟨π ^ m, by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hlt.le⟩
    have hx : x.val ∈ E := E.pow_mem hπ _
    have h : C * ‖x.val‖ < ε := by simpa [x] using hm
    refine ⟨_, ?_, (diskCoeff_estimate hf hb n x (pow_ne_zero m hn)).trans_lt h⟩
    exact E.mul_mem
      (E.sub_mem (he x hx) (sum_mem (fun i hi =>
        E.mul_mem (ih i (Finset.mem_range.mp hi)) (E.pow_mem hx _))))
      (E.inv_mem (E.pow_mem hx _))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
