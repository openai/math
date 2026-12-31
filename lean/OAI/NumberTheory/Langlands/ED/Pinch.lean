module

public import OAI.NumberTheory.Langlands.ED.Score
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ED.ConcentrationProof
import OAI.NumberTheory.Langlands.ED.Average
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.HopWidth
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationPeakBasic

/-!
# Propagation of peaks

Suppose the value at an arbitrary chosen base has concentration,
and the internal and external squared norms converge together.
Then concentration propagates to all widths with center increment
given by the limiting score.
-/

public section

namespace OAI.NumberTheory.Langlands.ED

open FundamentalCurve

open ArithmeticIntersections Arith Filter Topology

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {d : Type} [Fintype d]
variable {R : Arith}
variable [R.Compatible]

variable [DeviationAPI] {s : Scalar R}
variable {I : Type} {l : Filter I} (A : I → Diagram d R.B)

theorem peaks_all (hs : s.Valid) (h : ∀ i, s.Horizontal (A i)) (rank : ∀ i W, brank (A i W) = 1)
    {r} (hr : IsScore r) {c : ℝ} {U : Width d}
    (base : Peaks (R := R) l (fun i => A i U) (fun _ => r U - c))
    (gr : ∀ x : d → GaussRat, let y := GaussRat.toComplex ∘ x
      Tendsto (fun i => (gram (A i) y y).re) l (𝓝 (r (Width.sq x))))
    (ve : ∀ x : d → GaussRat, let y := GaussRat.toComplex ∘ x
      Tendsto (fun i => ‖s.vec (A i) y‖^2) l (𝓝 (r (Width.sq x))))
    (W : Width d) :
    Peaks (R := R) l (fun i => A i W) (fun _ => r W - c) := by
  have av : Tendsto (fun i => Bundle.avg (A i W)) l (𝓝 (r W - c)) := by
    obtain ⟨V,rfl⟩ : ∃ V, W = U + V := ⟨W - U, (add_sub_cancel ..).symm⟩
    induction V using Renewal.hop_induction with
    | zero => rw [add_zero]; exact base.avg
    | step V x k ih =>
      rw [← add_assoc]
      simp_rw [fun i => (h i).avg_add_twice hs]
      rw [hr.add, hr.smul, twice, hr.smul, add_sub_right_comm]
      simpa only [Rat.smul_def, Rat.cast_ofNat] using
        ih.add (((gr x).const_mul 2).const_mul (k : ℝ))
  have hav : Peaks (R := R) l (fun i => A i W) (fun i => Bundle.avg (A i W)) := by
    constructor
    · change Tendsto (fun i => brank (A i W)) _ _
      simp only [rank]; exact tendsto_const_nhds
    have tend := tendsto_spread_from (V := U) (l := l) (fun _ => s) A (fun _ => 1)
      (.of_forall fun i => ⟨hs,h i,zero_le_one⟩)
    simp only [one_mul, spread, rank, div_one] at tend
    apply tend base.at_avg.dAbs _ W
    intro x
    refine ⟨?_, ?_⟩
    · obtain ⟨b,hb⟩ := exists_gt (r (Width.sq x))
      exact ⟨b,(gr x).eventually (ge_mem_nhds hb)⟩
    · simpa only [sub_self] using (gr x).sub (ve x)
  apply hav.change
  simpa using av.sub_const (r W - c)

end OAI.NumberTheory.Langlands.ED
