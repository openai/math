module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen.Horizon

public import OAI.NumberTheory.Langlands.MixedMaxAPI
public import OAI.NumberTheory.Langlands.LMS.SyncAPI
public import OAI.NumberTheory.Langlands.LMS.TitsAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Factory
public import OAI.NumberTheory.Langlands.Achievement
public import OAI.NumberTheory.Langlands.OC.Input
public import OAI.NumberTheory.Langlands.Separation.Meso

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssemblyMain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.DuoSync
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen.FlowWiden
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Restrict
import OAI.NumberTheory.Langlands.LMS.LimitExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.AssemblyBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.FlagsEmbedding

/-!
# Arithmetic realization after widening

A variant of `Sep.assembly`, also giving a measured place with a
large prescribed local system (a two-step limit).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen

open _root_.Filter LMS OC Separation
attribute [local instance] Measured.rows

variable [CompletionTheory.{0}] [TitsTheory.{0}] [HaveSync.{0}]
  [HaveMixedMax.{0, 0}] [HullTheory.{0}] [Linearize.LinearizeAPI]

private theorem wide {C : Ac.{0}} [Tensor C] [Rows C] [Fits C] [Rows.Mixable C]
    [QLinear C] [IsLeftCancelMul (Rows.Grade C)] {S : Step → LMS C} {w : ℝ}
    (F : Flow S w) :
    ∃ (R : Arith) (_ : R.Full), R.Trimmed ∧
      ∃ I : F.Image (record R.G).toReadout, Nonempty (Horizon S I.v) := by
  let u := Ultrafilter.of (atTop (α := ℕ))
  have := cancel C
  let : LimitTheory.{0} := limitTheory
  choose T h using fun j => LimitTheory.exists_limit u (fun n => stage n S j)
  let L (j) := (h j).some
  obtain ⟨D, r, e⟩ := duo_result (flow L F)
  obtain ⟨R, full, trim, I, loc⟩ := r.realize
  rw [e] at loc
  exact ⟨_, full, trim, I.restrict (diag C) (emb L) (fun hx => flow_cap L F hx), ⟨{
    C := W C
    e := ev C
    lift := lift C
    T := T
    u := u
    large := Ultrafilter.of_le _
    lim := L
    duo := D
    f := I.T
    neutral := I.neutral
    loc := loc.some
  }⟩⟩

public theorem assembly
    [DecorKit] {F : LField} (s : Scale) (hs : Function.Injective s.K)
    {B : Type} {a : Assay F B} [IsLeftCancelMul (Rows.Grade a.C)]
    {S : LMS a.fabric.C} {X : Floor a S} {v}
    (p : Factory (s.U.map fun i => ⟨s.K i, s.K_pos i⟩) v X) :
    ∃ (R : Arith) (_ : LengthComplete R.N),
      R.Full ∧ R.Trimmed ∧ Nonempty (Input s F R) ∧
      (∃ w : R.Place, 0 < w.weight ∧ Nonempty (Horizon X.system w)) ∧
      ∀ {L m : ℕ} {γ H c ε : ℝ} {g : Finset (Gate L m)},
        Achievement S γ H c ε g →
        ∃ E : R.N, ∃ G : WordScore L m E, 0 < len R.N E ∧ MesoFlag γ H c ε g G := by
  have := a.fabric.gradeCancel
  have := (decor S).gradeCancel
  obtain ⟨R, full, trim, I, h⟩ := wide p.flow
  refine ⟨R, inferInstance, full, trim, p.input I hs,
    ⟨I.v, I.weight.symm ▸ p.flow.pos, h⟩, ?_⟩
  intro _ _ _ _ _ _ _ ach
  exact (record R.N).meso <| I.success (flagsEmbedding _ R.scales_nGen) ach

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Widen
