module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Ramp.Compile
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Live
import OAI.NumberTheory.Langlands.LawObservations

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m}
  [Abel M] [Measured M]

section
variable {I B E : Ac.{0}} [Tensor I] [Abel I] [Measured I] [Tensor B] [Abel B] [Measured B]
  [Tensor E] [Abel E] [Measured E] {i : TFun N I} {b : TFun N B} {e : TFun N E}

abbrev Stage.profile (p : Stage i m b) :=
  observe p.low.emb.toAF p.act.emb.toAF

theorem Stage.profile_post (p : Stage i m b) (v : WireSquare b e) :
    (p.post v).profile = p.profile :=
  observe_post _ _ (j := v.emb) v.scales

theorem Stage.profile_eq {s t : Stage i m b}
    (a : ∃ j, s.act.Agrees t.act j) (b : ∃ j, s.low.Agrees t.low j) :
    s.profile = t.profile :=
  observe_iso b.choose.toAI a.choose.toAI

theorem Stage.aligned {s : Stage c.wire m b}
    (v : WireSquare b c.wireGen) {sc}
    (a : ∃ j, (s.act.seq v).Agrees (c.top sc).act j)
    (b : ∃ j, (s.low.seq v).Agrees (c.top sc).low j) :
    c.Aligned s :=
  show s.profile = (c.top sc).profile from
    (s.profile_post v).symm.trans (profile_eq a b)


theorem Corner.Aligned.change {p : Stage c.wire m b} (h : c.Aligned p) (x : WireSquare i c.wire) :
    (p.change x).profile = observe c.emb.toAF (x.emb.toAF.seq R.nGen) := by
  rw [← observe_pullCoeff, ← h, observe_pullCoeff]; rfl

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  [TensorMeasured I] [TensorMeasured M] [TensorMeasured B] [TensorMeasured K]
  [TensorMeasured E] {k : TFun N K}

theorem Aligned.profile {s : Stage i m b} {t : Stage i m k}
    {v : WireSquare b e} {w : WireSquare k e} (h : Aligned s t v w)
    (a : i.SubquotDense) (m : m.SubquotDense) :
    s.profile = t.profile := by
  rw [← s.profile_post v, ← t.profile_post w]
  apply Stage.profile_eq
  · apply WireSquare.exists_ti a
    simp only [WireSquare.seq_cut]; exact h.act
  · apply WireSquare.exists_ti m
    simp only [WireSquare.seq_cut]; exact h.low

end

variable [Abel N] [Measured N]

omit [Abel M] [Measured M] in
theorem Corner.rat_scales (h : c.wire.Scales 1) : c.rat.Scales 1 := by
  apply AF.Scales.of_seq_one _ R.rat_scales
  exact h.seq_one ((neutral_scales R).of_iso R.nGenericIso.symm)

variable [TensorMeasured N] [TensorMeasured M]
  [InkAPI] [Calc] [EnvelopeAPI] [Serre.Available.{0}] [ModelAPI]
  [PortCriterion] [RankGenerationAPI] [CaptureAPI]
  [LengthComplete R.N] [AllLengths R.N]
variable {L : Ac.{0}} [Tensor L] [Abel L] [Measured L] {l : TFun N L} [TensorMeasured L]

theorem glow
    (att : Attains R.N) (join : JoinPrinciple R.N)
    (sc : c.wire.Scales 1)
    (S : Scanner R) (s : (Map.id R).Spec) (spec : ReflectsHere s)
    (strong : Transverse.Strong (len N)) (dm : m.SubquotDense)
    (hl : Slot l) (r : Ramp c l) (full : r.low.cut.range.attain = ⊤) :
    c.Live := by
  intro B _ _ _ _ b sc' p v ha hb co
  have al : c.Aligned p := Stage.aligned v ha hb
  intro I K E _ _ _ _ _ _ _ _ _ _ _ _ i k e hi hk x ext t v w h
  refine ⟨_,_,_,_,_,_,r.low,hl,full,?_⟩
  have := hk.all
  intro _ _ _ _ probes
  exact solver (g := r.mid x) co join
    ((sc.seq_one p.act.scales).of_iso p.act.iso.toAI) (Corner.rat_scales sc) strong
    (r.movement x sc s att spec p al)
    (r.simulation x sc s S ext t ((al.change x).symm.trans (h.profile hi.dense dm))) probes
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
