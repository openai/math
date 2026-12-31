module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Codec
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Assay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Digit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.RowMap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Glassware

/-!
# Emitting vertex readings

`emit`: take the amplified digits componentwise on a batch and
apply the Desk port codec. Interface to recovery. Intended on the room ice: a large
scale bound on the vector of vertex inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  (W : D.Swivel dye) (R : Rates K) (I : Batch)
  (J : Type) [Fintype J]

/-- The input space at each page. -/
abbrev Loft (x k : ℕ) := J → B.Plot T (d.page x k)

abbrev loft (x k : ℕ) : ACloud T.target (d.Loft B T J x k) :=
  ACloud.pi fun _ => B.cloud T _

/-- Amplification input. For each n take an I(n)-indexed batch of
J-vectors of analytic vertex inputs; Rack is the zoom of this. -/
abbrev Rack (x : ℕ) (k : ℕ → ℕ) :=
  Chorus U I fun n => d.Loft B T J x (k n)

abbrev rack (x : ℕ) (k : ℕ → ℕ) :=
  tray I fun n => d.loft B T J x (k n)

/-- Lowering a whole batch from `k` to `m`. -/
abbrev rackDown (x : ℕ) (m k : ℕ → ℕ) :
    d.Rack B T U I J x k →ₗ[U.target.R] d.Rack B T U I J x m :=
  row U I fun n => LinearMap.piMap fun _ : J => d.snipper (B.cut T) x (m n) (k n)

/-- Raising spectators. -/
abbrev rackTo (e : Desk K) (x : ℕ) (k : ℕ → ℕ) :
    d.Rack B T U I J x k →ₗ[U.target.R] e.Rack B T U I J x k :=
  row U I fun n => LinearMap.piMap fun _ : J =>
    B.rise T (d.page x (k n)) (e.page x (k n))

variable {J}

/-- Raw vertex element (J-vector in H¹ at a port bill) of an
amplification input. For each j, take that component of the input
(still in batch form), pass to digits (at page price), then code. -/
def emit (x : ℕ) (k : ℕ → ℕ) (v : d.Rack B T U I J x k) :
    d.Mark ((W.aura (T.zoom U)).dust I).X J x k :=
  fun j =>
    d.codec _ x (d.stripe I k)
      (B.digit T U W R I (fun n => d.page x (k n)) (d.Page I x k)
        (U.decant I J _ v j))

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
