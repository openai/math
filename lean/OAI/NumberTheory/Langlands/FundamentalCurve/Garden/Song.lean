module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Unison
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # Singing implies concentration -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Garden

open ArithmeticIntersections Arith ED
open scoped Ac

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable [Division] {d : Type} [Fintype d]

local notation "e" => Pi.basisFun ℂ d
variable [Division.Laws] [PencilExtension.{0}]

open WindUp

section

variable {R : Arith} [R.Compatible] {s : Scalar R} {A : Diagram d R.B}

omit [Division.Laws] in
private theorem measure_line (h : Solo s A) (W : Width d) (hw : ∀ i j, (W.mat i j).im = 0) :
    bdeg (A W) = bdeg (A 0) + traceWidth (inside A) W := by
  classical
  have m : W.mat = ∑ i, ∑ j, W.mat j i • dir (e i) (e j) := by
    ext a b
    simp [Matrix.sum_apply, dir_apply, Pi.basisFun_apply, Pi.single_apply]
  have f := h.horizontal.family h.valid
  have g := (f.isDegree.eval (Set.mem_univ W)).symm.trans (f.degree_affine W.mat)
  rw [m] at g
  simp_rw [map_sum,map_smul,f.isDegree.toRect.diff,h.horizontal.dxy_eq h.valid,
    h.rank,Complex.ofReal_one,one_mul,smul_eq_mul] at g
  have k := congrArg Complex.re g
  simp only [Complex.add_re,Complex.ofReal_re,Complex.re_sum,Complex.mul_re,hw,
    zero_mul,sub_zero] at k
  exact k.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm ..))

private theorem slack_sq (hs : s.Valid) (ha : s.Horizontal A) (x) :
    (gram A x x).re - ‖s.vec A x‖ ^ 2 = slack s A x ^ 2 :=
  (Real.sq_sqrt (sub_nonneg.mpr (ha.norm_sq_le hs x))).symm

private theorem equal_marks (hs : s.Valid) (ha : s.Horizontal A) (hd : Definite s A)
    (x y : d → ℂ) :
    DefiniteMark s A x ∧ gram A x y = ⟪s.vec A y, s.vec A x⟫_ℂ := by
  have z (i) : slack s A (e i) = 0 := by rw [slack, (hd i : _ = _), sub_self, Real.sqrt_zero]
  have zz : slack s A x = 0 := le_antisymm
    (by simpa only [z,mul_zero,Finset.sum_const_zero] using (slack_bounds hs ha x x).1)
    (Real.sqrt_nonneg _)
  constructor
  · exact sub_eq_zero.mp ((slack_sq hs ha x).trans (by simp [zz]))
  · simpa [zz,sub_eq_zero] using (slack_bounds hs ha y x).2

end

section

variable {I : Type} {l : Filter I}
variable {R : I → Arith} [∀ i, Compatible (R i)]
variable {s : ∀ i, Scalar (R i)} {A : ∀ i, Diagram d (R i).B} {B : Matrix d d ℝ}

private theorem slack_and_bound (h : Singing l s A B) (x : d → ℂ) :
    (∃ K : ℝ, ∀ᶠ n in l, (gram (A n) x x).re ≤ K) ∧
      Tendsto (fun n => (gram (A n) x x).re - ‖(s n).vec (A n) x‖ ^ 2) l (𝓝 0) := by
  let v n := (s n).vec (A n)
  have z (i) : Tendsto (fun n => slack (s n) (A n) (e i)) l (𝓝 0) := by
    simpa [slack,inside] using ((h.matrix i i).sub (h.diagonal i)).sqrt
  have zz : Tendsto (fun n => slack (s n) (A n) x ^ 2) l (𝓝 0) := by
    rw [← zero_pow (by decide : 2 ≠ 0)]
    refine Tendsto.pow (squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n =>
      (slack_bounds (h.solo n).valid (h.solo n).horizontal x x).1) ?_) _
    simpa using tendsto_finsetSum Finset.univ fun i _ => (z i).const_mul ‖x i‖
  have nrm (i) : Tendsto (fun n => ‖v n (e i)‖) l (𝓝 (√(B i i))) := by
    simpa using (h.diagonal i).sqrt
  have norm_le n : ‖v n x‖ ≤ ∑ i, ‖x i‖ * ‖v n (e i)‖ := by
    conv_lhs => rw [← (e).sum_repr x,map_sum]
    exact (norm_sum_le ..).trans_eq (by simp [norm_smul])
  have eq n := slack_sq (h.solo n).valid (h.solo n).horizontal x
  refine ⟨?_,zz.congr (fun n => (eq n).symm)⟩
  obtain ⟨K,k⟩ := (zz.add ((tendsto_finsetSum Finset.univ fun i _ =>
    (nrm i).const_mul ‖x i‖).pow 2)).isBoundedUnder_le
  exact ⟨K, (eventually_map.mp k).mono fun n hn =>
    (sub_eq_iff_eq_add.mp (eq n)).trans_le
      ((add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) (norm_le n) _)).trans hn)⟩

variable [DeviationAPI] [Concentration]

private theorem song (h : Singing l s A B) (W : Width d)
    (hw : ∀ i j, (W.mat i j).im = 0) :
    Tendsto (fun n => deviation (A n) W (traceWidth B W)) l (𝓝 0) := by
  let Z (W : Width d) (n) : (R n).Bundle := A n W
  have rank W n : (Z W n).rank = 1 :=
    ((h.solo n).horizontal.rank (h.solo n).valid W).trans (h.solo n).rank
  have centered W n : 1 * spread (A n W) = (Z W n).dAbs (Z W n).avg := by
    change 1 * ((Z W n).dAbs (Z W n).avg / (Z W n).rank) = _
    rw [one_mul,rank,div_one]
  have dev W n x : deviation (A n) W x = (Z W n).dAbs x :=
    (Bundle.dAbs_integral ..).symm
  have slopes := h.slopes
  simp_rw [dev] at slopes ⊢
  have base : Tendsto (fun n => (Z 0 n).deg) l (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa using (Z 0 n).abs_le_dAbs 0) slopes
  have central : Tendsto (fun n => (Z W n).dAbs (Z W n).avg) l (𝓝 0) := by
    simp_rw [← centered]
    apply Concentration.tendsto_spread s A (fun _ => 1)
    · exact .of_forall fun n => ⟨(h.solo n).valid,(h.solo n).horizontal,zero_le_one⟩
    · simp_rw [centered]
      apply squeeze_zero (fun _ => Bundle.dAbs_nonneg ..) (fun n => (Z 0 n).dAbs_avg_le 0)
      simpa using slopes.const_mul 2
    · intro x
      simpa using slack_and_bound h (GaussRat.toComplex ∘ x)
  have mean : Tendsto (fun n => (Z W n).avg) l (𝓝 (traceWidth B W)) := by
    have eq (n) : (Z W n).avg = (Z 0 n).deg + traceWidth (inside (A n)) W := by
      rw [Bundle.avg, rank, div_one]
      exact measure_line (h.solo n) W hw
    simp_rw [eq]
    rw [← zero_add (traceWidth B W)]
    exact base.add (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h.matrix i j).mul_const _)
  let c := traceWidth B W
  have bd n : (Z W n).dAbs c ≤ |c - (Z W n).avg| + (Z W n).dAbs (Z W n).avg := by
    rw [← sub_le_iff_le_add]
    apply (le_abs_self _).trans
    simpa [rank] using (Z W n).dAbs_lipschitz c (Z W n).avg
  apply squeeze_zero (fun _ => Bundle.dAbs_nonneg ..) bd
  simpa [c] using (mean.const_sub c).abs.add central

end

variable [DeviationAPI]

omit [Division] [Division.Laws] [PencilExtension.{0}] in
lemma dAbs_zero_iff_dirac {R : Arith} [R.Coherent] (A : R.Bundle) (hr : A.rank = 1) (x : ℝ) :
    A.dAbs x = 0 ↔ A.slope = Measure.dirac x := by
  rw [Bundle.dAbs_integral]
  refine ⟨fun h => ?_, fun h => by rw [h]; simp⟩
  have hi : Integrable (fun t => t) A.slope := A.degree.hn_l1
  have k := (integral_eq_zero_iff_of_nonneg (fun t => abs_nonneg (t - x))
    ((hi.sub (integrable_const x)).abs)).mp h
  have m : id =ᵐ[A.slope] fun _ => x :=
    k.mono fun _ e' => sub_eq_zero.mp (abs_eq_zero.mp e')
  have r : A.slope Set.univ = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp ((A.hn.law_real_univ.trans (Sb.rk_top _)).trans hr)
  rw [← Measure.map_id (μ := A.slope), Measure.map_congr m, Measure.map_const, r, one_smul]

theorem in_unison [Concentration] : Unison d where
  song := song
  definite := equal_marks
  steady {R} _ {s A} h hd hn W hw := by
    have sings : Singing (atTop (α := ℕ)) (fun _ => s) (fun _ => A) (inside A) := by
      refine ⟨fun _ => h,?_,fun _ _ => tendsto_const_nhds,?_⟩
      · have z : deviation A 0 0 = 0 := by
          erw [deviation, ← Bundle.dAbs_integral]
          exact (Bundle.neutral_iff_dAbs _).mp hn
        simp_rw [z]; exact tendsto_const_nhds
      · intro i
        have eq : inside A i i = _ := hd i
        rw [eq]
        exact tendsto_const_nhds
    have z := tendsto_nhds_unique tendsto_const_nhds (song sings W hw)
    erw [deviation, ← Bundle.dAbs_integral] at z
    exact (dAbs_zero_iff_dirac _ ((h.horizontal.rank h.valid W).trans h.rank) _).mp z

end OAI.NumberTheory.Langlands.FundamentalCurve.Garden
