module

public import OAI.NumberTheory.Langlands.LieInstance
public import OAI.Analysis.Langlands.Age.Recording
public import OAI.Analysis.Langlands.Age.Low
public import OAI.Analysis.Langlands.Age.Valid
import OAI.Analysis.Langlands.Age.Score.Distant
import OAI.Analysis.Langlands.Age.Affine
import OAI.Analysis.Langlands.Age.Playback
import OAI.Analysis.Langlands.Age.Recovery

/-!
# Fixed-level spectral package ⇒ all fixed-level age laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

structure Lawful (μ : UDual G → Measure ℝ) (Ω : Measure (TimeGroup G)) : Prop where
  jump : HasJumpFormula (fun F => spectralEnergy μ (fun z => F z)) Ω
  tail : LogTail Ω
  inv : Ω.map (·⁻¹) = Ω
  marginal : (Ω.map fun z => z.1.toAdd).restrict (Ioi 0) = betaMeasure univ
  point : PointMass μ
  sparse : Sparse (mass μ)

variable {μ : UDual G → Measure ℝ} {Ω : Measure (TimeGroup G)}


theorem Lawful.exists_score (h : Lawful μ Ω) : ∃ M : Score G, M.Hears μ ∧ M.Valid := by
  have : Ω.IsInvInvariant := ⟨h.inv⟩
  have m := mild_of_jump μ h.tail h.jump
  obtain ⟨M, e, d⟩ := m.exists_score h.point
  have a := e.atoms h.point
  refine ⟨M, e, Score.Sound.valid ?_ rich⟩
  exact {
    dense := d
    congr_ae := e.congr_ae
    Q_check := e.Q_check
    Q_left := e.Q_left
    Q_right := e.Q_right
    continuous_left := e.continuous_left m
    continuous_right := e.continuous_right m
    converges_of_H := fun _ _ ho hp => e.converges_of_H m ⟨ho, hp⟩
    converges_trunc := fun f => e.converges m (fades_trunc f)
    recurrent := a.recurrent
    Kernel_unique := kernel_unique
    convolution := fun _ _ => Score.convolution m e a
    barrier := a.barrier h.sparse
    majorant_H := a.majorant_H h.sparse
    majorant_V := a.majorant_V h.sparse e.Q_check
    affine := a.affine h.sparse (fun _ _ => e.converges m)
    distant := Score.JumpPair.distant (e.jumpPair h.jump) h.marginal
    annihilates := a.annihilates h.sparse }

end OAI.Analysis.Langlands.Age
