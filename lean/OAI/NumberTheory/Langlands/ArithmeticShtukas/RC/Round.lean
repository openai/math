module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.GlassRamp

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

structure Round (R : Arith) [R.NeutralTensor] : Prop where
  lengths : AllLengths R.N
  complete : LengthComplete R.N
  vista : Vista R
  join : JoinPrinciple R.N
  spec : ∃ s : (Map.id R).Spec, ReflectsHere s
  fresh : ∀ T : R.C, IsTorsion T → IsZeroA (T ⊗ₒ T) → (Map.id R).IsFresh T
  cofinal : R.nGenT.ArrowCofinal
  external : R.nGenT.External

theorem Slot.pack (s : Slot m) (ci : CountableInterFilter (batteryFilter (len N))) :
    Pack M where
  inter := s.inter ci
  factor h := by
    have := s.compress.neBot
    obtain ⟨b,a,c⟩ := ((batteryFilter.mass _).and (s.eventually_covers h)).exists
    exact ⟨m b,(s.scales.len_eq b).trans a,c⟩

variable [TensorMeasured N]
  [InkAPI] [Calc] [EnvelopeAPI] [Serre.Available.{0}] [ModelAPI]
  [PortCriterion] [RankGenerationAPI] [CaptureAPI]
  [HasWireRealizations.{0}] [HasWireExtensions.{0}]

theorem OldSat.live (o : OldSat c)
    (sm : Slot m) (ut : UniversalTransverse (len N)) (strong : Transverse.Strong (len N))
    (ci : CountableInterFilter (batteryFilter (len N)))
    (sc : c.emb.Scales 1) (sw : c.wire.Scales 1) (eqv : c.wire.IsEquiv)
    (r : Round R) (s : Round S) (pr : Primitive d) : (c.advance h).Live := by
  have := r.complete
  have := s.complete
  have := s.lengths
  obtain ⟨scan⟩ := s.vista.scanner
  obtain ⟨sp,b⟩ := s.spec
  apply OldSat.glow h o sm ut strong sc sw s.vista.attains s.join scan sp b
  intro U V g rat v δ hδ
  obtain ⟨k,ready⟩ := o.kit (sm.pack ci) v rat hδ
  have burn := ready.burns r.vista eqv r.external sc
  exact ⟨k.advance h,burn.advance h sc s.vista pr s.fresh⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
