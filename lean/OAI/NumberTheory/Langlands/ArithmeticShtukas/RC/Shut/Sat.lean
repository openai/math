module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Seat.Separation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut.Seat.Pattern
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Meeting.MeetingCollision
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalInsertion
public import OAI.NumberTheory.Langlands.FundamentalCurve.FreshCollision
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.HorizontalCornerAPI.HorizontalCorner
import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.TransverseWire

/-! # Horizontal comparison on a lock, via old geometry

Sat proof adapted from `GeometrySat`. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut

open ArithmeticIntersections Arith FundamentalCurve Filter

open Cardinal

public theorem hc
    [HorizontalCornerAPI]
    [Base.HaveHome] [Arith.DiagonalAPI] [HaveSC]
    [InsertionAPI] [DiagonalInsertionAPI] [ActiveAPI] [HaveDiagActual] [HasWireRealizations.{0}]
    [HasWireExtensions.{0}] [Transverse.BaseStrongAPI]
    [TowerCompletionAPI] [KernelAPI] [RectanglesAPI] [HaveTapeSource] [LevelCoverAPI]
    (preserves : ∀ (B : Base) [B.Valid] (r : B.Home UFrame.omega) (j : Map B.R B.R),
      Diagonal r.p j → B.Preserves B j)
    (ambient : ∀ (B : Base) [B.Valid], B.R.Ambient)
    (slopeTensor : ∀ R, SlopeTensor R)
    {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] {k : T.Lock}
    (seed : ∀ [SecondCountableTopology T.K] {J : Type} [Finite J] {i y : J}
      {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good], i ≠ y →
        ∃ (X : B.R.N) (p : T.unary.pred X), k.unarySub.mem p ∧
          (B.R.ofN X).Rational p.val ∧ rk p < T.unary.mass X ∧ e.m.IsFresh (e.collision i p p))
    (m : k.unary.Model) : m.wire.HC := by
  obtain ⟨s⟩ := Seat.nonempty m
  have hm := s.wire_scales
  apply HorizontalCornerAPI.hc m.dense hm (c := s.corner) rfl s.scales
  refine ⟨?_, ?_⟩
  swap
  · have := ambient B
    intro X p
    exact s.separation p

  -- Insert the axes at a home passage.
  obtain ⟨Λ,ec⟩ := B.exists_ec
  obtain ⟨r,hr⟩ := B.exists_dense_home UFrame.omega
    (by simpa using aleph0_lt_continuum.le)
  obtain ⟨j,⟨δ⟩⟩ := Arith.DiagonalAPI.diag r.p
  obtain ⟨z,hz,pureZ⟩ := T.exists_early_pure false
    (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop)
  obtain ⟨f,reads,valid,_⟩ := InsertionAPI.insert hz δ (preserves B r j δ)
  let e := f.realization.active false
  have : e.Valid := valid _ rfl
  obtain ⟨d,hd⟩ := DiagonalInsertionAPI.enrich (e := e) (d := δ) hz pureZ reads

  -- The identity address gives the needed slope pattern.
  have hi : true ≠ false := by decide
  obtain ⟨U,h1,o,-,hU⟩ := Profile.Cell.exists_mem (z := (1 : TimeGroup T.K)) univ_mem
  obtain ⟨ζ,hζ⟩ := ((d.lines true hi).address U hU).exists_eq (z := 1) (by simpa [o.interior_eq] using h1)
  obtain ⟨D,h⟩ := s.pattern (d.evalLaws ζ) hζ (seed d hi)

  -- EC for the return. Apply collision criterion.
  obtain ⟨L⟩ := ec.returns j δ.strong ec.trimmed ec.size
  have : CountableInterFilter L.l :=
    CardinalInterFilter.toCountableInterFilter _ (aleph0_lt_continuum.trans ec.large.cof_gt)
  have := slopeTensor e.R
  intro X Y hy
  exact D.collides hm
    ((Transverse.BaseStrongAPI.strong B).universal.compresses (by simpa using hm.len_eq))
    h L hy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Shut
