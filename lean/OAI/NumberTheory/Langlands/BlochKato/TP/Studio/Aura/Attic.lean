module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Bindery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rigging
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Voyage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Dust.Lit.Light
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Wave
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Forge
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.VeilRows
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spectrum
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Woven

/-!
# Assembling the Aura dock

Isolate the inputs on frame regularity and usability as `Attic`.
Here we forge the braces from these hypotheses and prove the
feedback laws.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {A : Aura K} {R : Rates K}

structure Attic (A : Aura K) (R : Rates K) : Prop extends A.StageLights R where
  rig : Rigging
  voyage : Pixel.VoyageAPI K
  ready : A.S.Ready
  panel_ok : A.quay.OK
  clear (I : Batch) : A.ink.Clear I
  air (I : Batch) (U : ℕ → Coef) : (A.raw U).Air I
  boarded (I : Batch) : (A.salt I).Boarded A.quay.Use
  lit (I : Batch) {d} : (A.P.hbar I A.b).High d → (A.salt I).Lit d
  shade_use (p : ℕ) [Fact p.Prime] (I : Batch) : A.quay.Use ((A.shade p).F I)

namespace Attic

variable (h : A.Attic R) (p : ℕ) [Fact p.Prime]
include h

theorem alloy : A.Alloy := by
  let := h.rig.grid
  exact alloy_of h.ink_ok h.clear (fun I => (h.boarded I).toOK)
    h.veilRect h.veilHeave

theorem shade_ok : (A.shade p).OK := h.raw_ok (ounce_light p)

theorem pierces : A.ink.Pierces (A.shade p) (A.reduct p) (level p) :=
  A.pierces p h.fixture.decorated.vertical

theorem braces : A.Braces where
  toAlloy := h.alloy
  shade_ok q := h.shade_ok q
  shadow q _ I := by
    let := h.rig.grid
    let := h.rig.raw
    refine Raw.Clear.build_shadow (v := A.reduct q) (h.boarded I).toOK
      (h.clear I) (Fact.out (p := q.Prime)).one_lt (h.pierces q) ?_
    exact h.ink_ok.surj (h.shade_ok q) (h.air I _) (h.air I _) I.alloySize
      (A.ink.jib (A.shade q) I (A.reduct q))
      (fun _ he => (h.pierces q).map he.1)

theorem returns {x} (u : A.Feedback p x) : u.OK → u.Returns := by
  let := h.rig.grid
  exact h.braces.returns_of h.clear h.veilRect

end Attic
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
