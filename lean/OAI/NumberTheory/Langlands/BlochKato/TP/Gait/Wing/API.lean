module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Criterion
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Runway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Boarded

/-! Wing API. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open scoped Echo.High

open Echo Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
structure API : Prop where
  paid {I : Batch} {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}
      {d : Desk K} {x y : ℕ} {l : ℕ → Label K} {k} :
    d.Valid → x ≠ y → Drive l k → P.Use F → d.Paid F x y l k
  cold {I : Batch} {R : Type} [Ring R] {P : Panel K} {F : Fabric R (HD I K)}
      {d : Desk K} {x y : ℕ} {l : ℕ → Label K} {k} :
    d.Valid → x ≠ y → Drive l k → P.Use F → P.b = d.b →
    (F.slot {seam x y (path I l)} (d.bill I x k)).Van 0
  match_iff {I : Batch} {R : Type} [Ring R] {F : Fabric R (HD I K)} {J : Type} [Fintype J]
      {t : Trip K I} (run : t.Run)
      {P : Panel K} {L : Dust F} (h : L.Boarded P.Use) (e : P.b = t.d.b)
      (M : CX.Roll L.X J) :
    t.Criterion h.toOK M
  dial_ok {x y : ℕ} {l : ℕ → Label K} {k} (I : Batch) :
    x ≠ y → Drive l k → (dial x y l k I).OK
  track_ok {I : Batch} {d : Desk K} {x y} {l} {k} {A : Aura K} {J : Type} {r : Radar K J} :
    d.Valid → x ≠ y → Drive l k → A.b = d.b → r.S = d.S →
    RowQP ((dial x y l k I).span r) → (track d r x y l k I).OK r A

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
