module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Ordinary
import OAI.NumberTheory.Langlands.Jensen.TameCriteria
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Literal generators as integrated tests

Uniform tameness and membership in the integrated Jensen test set.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Arith Filter

variable [LMS.RevalueAPI.{0}] [PaintAPI]

section
variable {p : ℕ} [Fact p.Prime] {R : Arith} {v : R.Place} [R.Complete]
  {d : ReelCase p v} {S : StudyOf p} {U : Region p}

theorem ReelCase.Valid.uniformTameOn (hd : d.Valid) {r} (hr : Request.Good r S U)
    (pos : 0 < (d.base r).rank) (o : IsOpen U) :
    Jensen.UniformTameOn U (d.trace r pos) := by
  apply Jensen.UniformTameOn.of_bounded
  · intro z hz δ hδ
    filter_upwards [hr.equicontinuous o hz _ (half_pos hδ)] with y hy
    intro e
    rw [dist_comm]
    exact ((hy hd).eval pos e).trans_lt (half_lt_self hδ)
  · intro x hx
    refine ⟨r.fee, ?_⟩
    filter_upwards [(BLine.tendsto_pt_cn x).eventually (o.eventually_mem hx)] with z hz
    exact fun e => hd.trace_bound hr pos e hz
end

namespace Archive.Valid

variable [LMS.CompletionTheory.{0}] [LMS.HaveSections.{0,0}]
  {B : Base} [B.R.Complete] {A : Archive B}
  {p : Nat.Primes} {S : StudyOf p} {U : Region p}

theorem stroke_mem_ordinary (ha : A.Valid) {r} (hr : Request.Good r S U)
    (pos : 0 < ((A p).base r).rank) (o : IsOpen U) :
    (fun z => ((A p).stroke r z).pt) ∈ Marking.ordinary A.marking p S U ((A p).row r pos) := by
  simp only [Marking.ordinary, Set.mem_ofPred_eq, Place.Lat.rep_pt]
  exact ⟨(ha p).uniformTameOn hr pos o,
    fun _ => Or.inl ⟨_, .of_request hr pos, rfl⟩⟩

theorem gens_le_ordinary (ha : A.Valid) (o : IsOpen U) :
    (A p).gens S U (B.prime p).system (fun _ x => x.pt) ≤ Marking.ordinary A.marking p S U := by
  rintro _ _ ⟨_, h, rfl⟩
  cases h with
  | of_request hr pos => exact ha.stroke_mem_ordinary hr pos o

end Archive.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
