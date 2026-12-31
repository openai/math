module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Comparison
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Average

/-! # The blade principle via fine chambers -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open Arith Persistence Mixed

section
variable {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p}
  [Digit.API]

private lemma common {rs : Set (Runner a)} (h : rs.Finite) :
    ∃ ε > 0, ∀ r ∈ rs, r.Still ε := by
  induction rs,h using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert r _ _ _ ih =>
    obtain ⟨d,hd,hr⟩ := r.radius
    obtain ⟨e,he,ih⟩ := ih
    refine ⟨min d e,lt_min hd he,?_⟩
    rintro _ (rfl | h) z hz w hw hx
    · exact hr z hz w hw (lt_min_iff.mp hx).1
    · exact ih _ h z hz w hw (lt_min_iff.mp hx).2

end

public lemma fineBladeOf (groups : ∀ R : Arith, GroupingKit R)
    [HaveSolarGrouping] [EvalRank] [Digit.API]
    [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}] [RampAPI] :
    FineBladePrinciple := by
  constructor
  · exact fun h => common h
  intro _ B _ _ T s d P p _ hs hd hP j a rs D k v hv
  let := groups B.R
  let := HaveSolarGrouping.groups B.R
  have w := RampAPI.works hs hd (j.mono le_sup_left)
  refine ⟨?_, ?_, good_ordinary hv, w.joint_ordinary j D hv, w.joint_rep_ordinary j D hv⟩
  · intro r hr
    obtain ⟨_,t,b⟩ := k r hr
    exact r.measurement_ordinary hP (j.mono le_sup_right) s (w.trunk_domain D) t b v
  · exact fun _ hl hu hx => w.ramp_ordinary hl D hv hu hx P.marking

open BLine

variable {p : Nat.Primes} [IsAlgClosed (C p)] {a : Params p}
variable [HaveSun] {B : Base} [Full B.R] {T : PlaceTower} {P : Portable B T}

/-- Physical path measurements on the terminal sites are independent
of the precise classical representative used. Covers each whole hole
disk since its radius is strictly below `D.r`; outer: whole domain. -/
public lemma Runner.sample_measure [Digit.API] [EvalRank]
    (r : Runner a) {ε} (he : r.Still ε) (hp : P.Correct)
    (D : Chamber a) {v} (hv : v ∈ D.box.bd) (small : D.r v < ε)
    {z} (hz : z ∈ a.disk) (near : v ≠ D.box.outer.g → dist z (D.sample v) < D.r v)
    (w : B.R.Place) :
    r.measurement P w (r.u z (extend D.H v)) =
      r.measurement P w (r.u (D.sample v) (extend D.H v)) := by
  have hd : D.sample v ∈ a.disk := (D.sample_norm hv).le
  have ht : extend D.H v ∈ Set.Icc 0 r.top := ⟨D.bd_nonneg v hv, (D.bd_peak v hv).trans r.tall⟩
  rw [r.leg_measure hp w hz ht, r.leg_measure hp w hd ht]
  exact (r.leg P).sample_measure hp he D hv small near w _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
