module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Emit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Harness.Cushion
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Blend
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets

/-!
# Desk page seats realizing digits

At any seat with a good cushion, ticketing it gives representatives
of prescribed pulse tuples in the pulse/port correspondence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Scale Studio _root_.Filter Amp
open scoped TargetRingTC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye) (T : TanShift D.E)
  (U : Zoom T.target)
  (W : D.Swivel dye) (R : Rates K) (I : Batch)
  {J : Type} [Fintype J]
  (x : ℕ) (k : ℕ → ℕ)

local notation "A" => Cadre.Swivel.aura W (TanShift.zoom T U)
local notation "addr" => (fun n => page d x (k n))

abbrev Logs (u : d.Rack B T U I J x k) :
    J → ((A).dust I).X.W (d.Page I x k) :=
  fun j => B.digit T U W R I addr _ (U.decant I J _ u j)

abbrev Padded (w : HZ) (u : d.Rack B T U I J x k) (v : J → Braid.seats T U I addr) : Prop :=
  Harness.Cushion T U I (fun n => B.bass (addr n)) w u v

variable {d B T U W R I x k}

lemma logs_pairs (g : d.Framed ((A).dust I).X) (sk : swift k)
    (u : d.Rack B T U I J x k) (j : J) :
    Wing.Pairs _ _ (d.start I x) _
      (d.emit B T U W R I x k u j)
      (d.Logs B T U W R I x k u j) :=
  g.pairs (neat_stripe _ _ sk) _

lemma logs_rep {h : (A).Shines R} (p : B.Performing T U W R h)
    (t : Braid.Backdrop T U W I addr (d.Page I x k))
    {w : HZ} (hw : Den w) {u : d.Rack B T U I J x k} (hu : u ∈ U.ice (d.rack B T I J x k) room)
    {v} (pad : d.Padded B T U I x k w u v) (j : J) :
    (h.rubbing I.troupeBatch t).Rep w (Braid.ticket T U I addr (v j))
      (d.Logs B T U W R I x k u j) := by
  have e := (U.decant_ice I J (fun n => B.cloud T (addr n)) room u).mpr hu j
  exact (p t).rep hw e (pad j)

lemma exists_padded {h : (A).Shines R} (p : B.Performing T U W R h)
    (t : Braid.Backdrop T U W I addr (d.Page I x k))
    {w : HZ} (hw : Den w) (u : d.Rack B T U I J x k) :
    ∃ v, d.Padded B T U I x k w u v := by
  choose v e using fun j : J => (p t).round (U.hz _ (w * drone) (U.decant I J _ u j))
  exact ⟨v, fun j => U.ice_mono _ hw.one_le (e j)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
