module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedReturn
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SepAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedNeutrals
import OAI.NumberTheory.Langlands.SeparationScale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral

/-!
# Stability and supply of richness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R S : Arith}

private theorem yields [NeutralEchoAPI] {D : ℝ → ℕ} (h : R.Supports D)
    (t : R.DiagRet) : R.Supports D ∧ DiagRet R ∧ Rich R := by
  have := h.full
  exact ⟨h,t,h.rich (NeutralEchoAPI.of_ret _)⟩

private theorem yieldsBased (r : ∀ (R : Arith) [R.Full] [R.Trimmed], R.Radix → R.based.Radix)
    [NeutralTensor R] {D : ℝ → ℕ} (h : R.Supports D) : R.based.Supports D := by
  have := h.full
  have := h.trim
  have := h.lengths
  refine ⟨inferInstance, inferInstance, h.radix.map (r R), ⟨fun t ht => ?_⟩,
    separatesAbove_iff.mpr ?_⟩
  · obtain ⟨X,hX⟩ := AllLengths.exists_len (C := R.N) t ht
    exact ⟨R.baseNeutrals X,hX⟩
  · intro ε he n hn
    exact (separatesAbove_iff.mp h.sep ε he n hn).map R.baseNeutrals_scales

variable [SeparationTransport] [DiagonalSquareAPI] [LimitsAPI] [DiagonalAPI]
  [Transverse.BaseStrongAPI] [NeutralEchoAPI] [ECRetAPI] [LimitRetAPI]

theorem richAPI
    (base : ∀ (B : Base) [B.Valid], Nonempty B.R.Radix)
    (along : ∀ {R S : Arith} [R.Full] [R.Trimmed] [S.Full] [S.Trimmed] {m : Map R S},
      m.Strong → R.Radix → S.Radix)
    (scale : ∀ (R : Arith) [R.Full] [R.Trimmed] c, R.Radix → (R.scale c).Radix)
    (enter : ∀ (R : Arith) [R.Full] [R.Trimmed], R.Radix → R.based.Radix)
    (star : ∀ {I : Type} {U : UFrame I} [U.CI] {R : I → Arith} [∀ i, Full (R i)]
      [∀ i, Trimmed (R i)] {T : Arith} [T.Full] [T.Trimmed],
      Passage U R T → (∀ i, (R i).Radix) → T.Radix) :
    RichAPI where
  good {B D} h := by
    have := h.valid
    obtain ⟨_,ec⟩ := B.exists_ec
    exact yields ⟨inferInstance, inferInstance, base B,
      ⟨(Transverse.BaseStrongAPI.strong B).all_sizes⟩, h.separatesAbove⟩ ec.diagRet
  along {R S} _ _ _ _ h s := by
    have := h.full
    have := h.trim
    have := h.lengths
    refine ⟨inferInstance, inferInstance, h.radix.map (along s), ⟨fun t ht => ?_⟩, h.sep.along s⟩
    obtain ⟨X,hX⟩ := AllLengths.exists_len (C := R.N) t ht
    exact ⟨_,(s.len_neutral X).trans hX⟩
  scale {R D} h c := by
    have := h.full
    have := h.trim
    have := h.lengths
    refine ⟨inferInstance, inferInstance, h.radix.map (scale R c), ⟨fun t ht => ?_⟩,
      h.sep.scale c⟩
    obtain ⟨X,hX⟩ := AllLengths.exists_len (C := R.N) t ht
    exact ⟨⟨_, (Bundle.scale_neutral c (R.ofN X)).mpr X.2⟩,hX⟩
  based h := yieldsBased enter h
  lim := by
    intro I U _ R D h T L _ _ s l
    have := fun i => (h i).full
    have := fun i => (h i).trim
    have := fun i => (h i).lengths
    refine yields ⟨inferInstance, inferInstance, ⟨star l.pass (fun i => (h i).radix.some)⟩,
      ⟨fun t ht => ?_⟩, l.pass.separatesAbove (fun i => (h i).sep)⟩ (LimitRetAPI.diagRet l)
    choose X hX using fun i => AllLengths.exists_len (C := (R i).N) t ht
    let x : NSeq U R := ⟨X, t, .of_forall fun i => (hX i).le⟩
    exact ⟨_, tendsto_nhds_unique (l.pass.tendsto_len_neutral x)
      (tendsto_const_nhds.congr fun i => (hX i).symm)⟩
  ready R _ := by
    obtain ⟨_,h⟩ := Rich.supports (R := R)
    exact { toRich := (yieldsBased enter h).rich based_diagNRet, rat := Basy.rat }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
