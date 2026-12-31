module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Glow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Glass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Locus
public import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.RatSub

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M : Ac.{0}} [Tensor N] [Tensor M]
  {m : TFun N M} {c : Corner R m}
  [Abel M] [Measured M]
  [TensorMeasured M] [Abel N] [Measured N]
  {S : Arith} [S.NeutralTensor] {d : Map R S} (h : d.Strong)

theorem OldSat.locus [HasWireRealizations.{0}] [HasWireExtensions.{0}]
    (old : OldSat c) (sc : c.emb.Scales 1) :
    ∃ (L : Ac.{0}) (_ : Tensor L) (_ : Abel L) (_ : Measured L) (_ : TensorMeasured L)
      (l : TFun N L), Nonempty (Locus (c.top sc).low c.glass l) := by
  apply RC.locus
  intro X p ε pos
  obtain ⟨q,dq,r,_⟩ := old.dense p ε pos
  obtain ⟨x,hx⟩ := ((c.bund X).rational_iff_ratSub _).mp r
  rw [← Sb.dist_eq] at dq
  refine ⟨q,⟨x,?_⟩,dq⟩
  erw [WireSquare.cut_apply,WireSquare.cut_apply,c.glass_iso]
  exact (Mor.aid_push _).trans hx


section

variable {L : Ac.{0}} [Tensor L] [Abel L] [Measured L] {l : TFun N L} [TensorMeasured L]
    {sc : c.emb.Scales 1} (z : Locus (c.top sc).low c.glass l)
    {X Y : N}

omit [Abel N] [Measured N] in
theorem Locus.glass_cast (f : Mor (l X) (l Y)) :
    R.ratClass.gen.map (z.rat.arm.cast f) = c.gen (z.horiz.arm.cast f) := by
  have e : (z.rat.seq c.glass).cut = (z.horiz.seq (c.top sc).low).cut := by
    rw [WireSquare.seq_cut,WireSquare.seq_cut,z.commute]
  have g := WireSquare.arm_eq z.dense e f
  rw [WireSquare.arm_seq,WireSquare.arm_seq] at g
  change aid _ ≫ₐ R.ratClass.gen.map (z.rat.arm.cast f) ≫ₐ aid _ = c.gen _ at g
  simpa using g

omit [Abel N] [Measured N] in
theorem Locus.rational (f : Mor (l X) (l Y)) : c.Rational (z.horiz.arm.cast f) := by
  rw [Corner.Rational, ← z.glass_cast]
  exact Bundle.rat_arrow _

include z in
theorem Locus.slot (ut : UniversalTransverse (len N)) (s : m.Scales 1) :
    Slot l := by
  have sc' := (s.of_iso z.horiz.iso.toAI.symm).of_seq_one z.horiz.scales
  exact ⟨z.dense,sc',ut.compresses sc'.len_eq⟩

end

variable [TensorMeasured N]
  [InkAPI] [Calc] [EnvelopeAPI] [Serre.Available.{0}] [ModelAPI]
  [PortCriterion] [RankGenerationAPI] [CaptureAPI]
  [HasWireRealizations.{0}] [HasWireExtensions.{0}]
  [LengthComplete S.N] [AllLengths S.N]

theorem OldSat.glow
    (old : OldSat c)
    (sm : Slot m) (ut : UniversalTransverse (len N)) (strong : Transverse.Strong (len N))
    (sc : c.emb.Scales 1) (sw : c.wire.Scales 1)
    (att : Attains S.N) (join : JoinPrinciple S.N)
    (scan : Scanner S) (s : (Map.id S).Spec) (spec : ReflectsHere s)
    (fuel : ∀ {U V : N} (g : Mor (m U) (m V)), c.Rational g → 0 < len N V →
      ∀ δ, 0 < δ → ∃ k : Kit (c.advance h) g, k.Burns δ) :
    (c.advance h).Live := by
  obtain ⟨_,_,_,_,_,l,⟨z⟩⟩ := old.locus sc
  let r : Ramp (c.advance h) l := {
    low := z.horiz
    rat := z.rat.arm.seq (c.shine h)
    code := fun f => by rw [Arm.seq_cast]; exact c.shine_code h (z.glass_cast f)
    fuel := fun _ => fuel _ (z.rational _) }
  intro _ _ _ _ _ _ sc'
  exact RC.glow att join (sw.seq_one (Corner.advance_neutral h)) scan s spec strong
    sm.dense (z.slot ut sm.scales) r z.full sc'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
