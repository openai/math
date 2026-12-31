module

public import OAI.NumberTheory.Langlands.Ballot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.SectorAPI

/-! Ballot from scalarity and paste. -/

namespace OAI.NumberTheory.Langlands.Base
open ArithmeticIntersections Arith Place LMS MeasureTheory

variable [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}] [LMS.HaveSections.{0,0}]
variable {R : Arith} [Complete R] {v : R.Place}
  (h : ∀ e : v.Eval, e.system.UnitScalar) (p : v.sections.Paste)

section
omit [CompletionTheory] [HaveSections] [R.Complete]
private theorem value_pt (e : v.Eval) (x : v.Lat R.unit) :
    e.value x = rk (e.pt (A := 1) x) := by
  simp [e.rank_pt]

include h

private theorem pt_sec (e : v.Eval) (x : v.Lat R.unit) :
    e.pt (A := 1) x = BT.shift 0 (e.value x) := by
  rw [value_pt]
  exact h e _

end
include h p

private theorem ae_lift {f : v.Eval → ℝ} (hm : AEMeasurable f v.law)
    (hb : ∃ C, ∀ᵐ e ∂v.law, |f e| ≤ C) :
    ∃ x : v.Lat R.unit, ∀ᵐ e ∂v.law, e.value x = f e := by
  obtain ⟨c,hc⟩ := hb
  have hf : MemLp f 2 v.law := MemLp.of_bound hm.aestronglyMeasurable c hc
  obtain ⟨z,hz⟩ := p.scalars h _ hf
  obtain ⟨x,rfl⟩ := (exists_pt_iff z).mpr (hz.scalarBound ⟨c,hc⟩)
  refine ⟨x, ?_⟩
  filter_upwards [hz] with e he
  rw [Lat.rep_pt] at he
  rw [value_pt, he]
  simp [rk_shift]

private theorem ballot : v.Ballot where
  ae_lift := ae_lift h p
  lift {f} hf := by
    obtain ⟨C,hC⟩ := (isCompact_range hf.abs).bddAbove
    obtain ⟨x,hx⟩ := ae_lift h p hf.aemeasurable ⟨C, .of_forall fun _ => hC ⟨_,rfl⟩⟩
    exact ⟨x, congrFun (Measure.eq_of_ae_eq hx (Eval.continuous_value _) hf)⟩
  le {x y} hxy := by
    apply (Lat.pt_le (A := 1)).mp
    rw [v.sections.le_iff_rep]
    refine .of_forall fun e => ?_
    rw [Lat.rep_pt, Lat.rep_pt, pt_sec h, pt_sec h]
    exact shift_mono_right _ (hxy _)
  sup x y e := by
    rw [value_pt, Eval.pt_sup, pt_sec h, pt_sec h, ← (shift_mono_right _).map_sup]
    simp [rk_shift]
  inf x y e := by
    rw [value_pt, Eval.pt_inf, pt_sec h, pt_sec h, ← (shift_mono_right _).map_inf]
    simp [rk_shift]

omit h p in
public theorem ballotAPI [QevalAPI] : BallotAPI where
  ballot {B} _ v := by
    obtain ⟨_,he⟩ := B.exists_ec
    refine ballot QevalAPI.unit (QevalAPI.paste he ?_ v)
    let f := Infinite.natEmbedding Nat.Primes
    exact ⟨fun i => B.prime (f i), fun _ _ n => B.coprime_prime (f.injective.ne n)⟩

end OAI.NumberTheory.Langlands.Base
