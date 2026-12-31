module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Orchestra.Stand
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Emit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Tactus.Service

/-!
# Actuating the raw cascade
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Gait.Desk
open Studio Scale Concerto
open scoped TargetRingTC

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {J : Type} [Fintype J]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E) (U : Zoom T.target)
  (W : D.Swivel dye) (R : Rates K) (r : Echo.Radar K J)
  {I : Batch} (M : CX.Roll ((W.aura (T.zoom U)).dust I).X J)

abbrev cascade : Cascade (d.concerto B T r) U I :=
  (d.orchestra B T r).pedal d M (d.emit B T U W R I)

open Amp _root_.Filter in
lemma stepDown {x j k} (le : j ≤ᶠ[uf.f] k) (v : d.Rack B T U I J x k) :
    (d.concerto B T r).stepDown x j k v = d.rackDown B T U I J x j k v := by
  apply U.ext
  have h : ∀ᶠ ω in U.env, j (U.idx ω) ≤ k (U.idx ω) := by
    change ∀ᶠ n in U.env.map U.idx, j n ≤ k n
    rwa [U.projection]
  filter_upwards [h, (d.concerto B T r).rep_stepDown v j,
    rep_row U (fun n => LinearMap.piMap fun _ : J =>
      d.snipper (B.cut T) x (j n) (k n)) v] with ω l a b
  exact funext (fun i => (a l i).trans (b i).symm)
