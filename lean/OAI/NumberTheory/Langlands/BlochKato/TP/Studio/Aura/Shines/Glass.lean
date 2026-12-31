module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tracing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Flip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.LightCast

/-!
# Window on a high rectangular table
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.Shines

open Analysis.Langlands

variable {A : Aura K} {R : Rates K} (h : A.Shines R)
include h

variable {I : ℕ → Type}

variable {d : HD I K} {f : ∀ n, I n → Paint K} (q : QBatch I) (t : A.Tableau d f)

include q t in
lemma sheet : Sheet A.P A.b f :=
  t.sheet (h.clear q)

lemma plate_change :
    (h.lit q t.high).light.Change
      ((h.gauge_plate (h.sheet q t)).ball A.T) (h.readTable q t.draw) where
  mem r x := by
    let := h.rig.grid
    exact (h.lit q t.high).light_mem.trans (h.readTable_b q t x (h.clear q) r)
  hz a x :=
    h.readTable_hz q t x a ((h.lit q t.high).light_hz a x)

/-- Plate window in the world. -/
def table : Scale.Window ((h.gauge_plate (h.sheet q t)).ball A.T) ((A.dust I).X.W d) :=
  (h.plate_change q t).through (h.lit q t.high).lightWin

lemma table_rep {e x y} :
    (h.table q t).Rep e (h.readTable q t.draw x) y ↔ (h.lit q t.high).lightWin.Rep e x y :=
  (h.plate_change q t).through_rep _

lemma etch_change :
    (h.lit q t.high).light.Change
      ((h.gauge_etch (h.sheet q t)).ball A.T) (h.readEtch q t) :=
  (h.plate_change q t).trans (h.same_etch t (h.sheet q t)).symm

/-- Etching window in the world. -/
def rubbing : Scale.Window ((h.gauge_etch (h.sheet q t)).ball A.T) ((A.dust I).X.W d) :=
  (h.etch_change q t).through (h.lit q t.high).lightWin

lemma rubbing_rep {e x y} :
    (h.rubbing q t).Rep e (h.readEtch q t x) y ↔ (h.lit q t.high).lightWin.Rep e x y :=
  (h.etch_change q t).through_rep _

include q t in
lemma plumb_dust (hl : Limited (uf.cls (sheetMass A.P A.b f))) :
    Plumb (A.dust I).hz ((A.ink.F I).W d)
      (fun r => (A.ink.F I).W d ⊓ ((A.dust I).b r).space) :=
  letI := h.rig.grid
  h.plumb_fold t (h.clear q) hl

end Aura.Shines

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
