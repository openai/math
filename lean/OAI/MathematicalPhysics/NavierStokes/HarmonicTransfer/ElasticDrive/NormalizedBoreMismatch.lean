module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frozen.Normalizer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IZ


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ElasticDrive
open Analysis.AsymptoticField Frozen Packet
open scoped FastPack

variable [Scale]

/-- Mismatch on K, after undoing reduction and applying impedance. -/
def State.psi [Vacuum] (s : State) : Skt := impOp (rawK s.mismatch)

lemma State.kp_psi [Vacuum] (s : State) : kp s.psi = s.psi := impOp_kp _

namespace BoreBounds

/-- Extra narrow estimates. -/
structure Low (μ : Bool) (s : State) : Prop where
  f_near (l : Label) (hl : l.low) (x) (hx : x ∈ slab.dom)
      (ha : x.2 ∈ active μ) (hz : ‖x.2‖ ≤ Real.exp 0.2) :
    ‖s.iF l x‖ ≤ Real.exp (-1.1)
  f_far (l : Label) (hl : l.low) (x) (hx : x ∈ slab.dom) (ha : x.2 ∈ active μ) :
    ‖s.iF l x‖ ≤ Real.exp (-1.1) / zRate .narrow x.2

/-- Inner wall estimates at K given a mismatch bound. -/
structure High [Vacuum] (s : State) (M : ℝ) : Prop where
  yK (l : Label) (hl : l.isK) :
    ‖(|fixed (Label.a l)| * K) • s.iY l - s.Pk l‖ ≤ M
  vxK (l : Label) (hl : l.isK) :
    ‖ExteriorPotential.flatVel .inner s.iF .z l - s.Pk l‖ ≤ M
  vaK (l : Label) (hl : l.isK) :
    ‖ExteriorPotential.flatVel .inner s.iF .a l‖ ≤ ‖A‖ * Real.exp (-0.13)

end BoreBounds

open BoreBounds
variable [Elastic] [DirectMap] [Vacuum]

class BoreAfter : Prop where
  rig (μ w) : RigOn State.psi {s | s.Core μ w}
  good {μ w} {s : State} (hs : s.Core μ w) : Good w s.psi
  approx {μ w} {s : State} (hs : s.Core μ w) :
    WOver (s.psi - (impOp s.Pk + K • Packet.kp s.N)) tWeight Set.univ
      (.const (‖A‖ * Real.exp (-0.2875)))
  norm {μ w} {s : State} (hs : s.Core μ w) :
    ‖s.mismatch‖ = ‖s.psi‖
  pitch_zero {μ w} {s : State} (hs : s.Core μ w) (j : BL) :
    (∑' q, s.psi (j, q)) = 0 → (∑' q, rawK s.mismatch (j, q)) = 0
  kin {μ w} {s : State} (hs : s.Core μ w) :
    WOver (red s.iF - (dt s.iY + U • dz s.iY)) tWeight (Column (active μ))
      (.const (Real.exp (-20)))
  y_low {μ w} {s : State} (hs : s.Core μ w) (l : Label) (hl : l.low) :
    ‖(s.iY - (ExteriorPotential.half : Skt)) l‖ ≤ Real.exp (-0.56)
  f_low {μ w} {s : State} (hs : s.Core μ w) (l : Label) (hl : l.low) :
    ‖s.iF l‖ ≤ Real.exp (-0.56)
  kin_high {μ w} {s : State} (hs : s.Core μ w) (l : Label) (hl : ¬l.low) :
    ‖(red s.iF - (dt s.iY + U • dz s.iY)) l‖ ≤ Real.exp (-20)
  low {μ} {s : State} (hs : s.Core μ .narrow) :
    Low μ s
  high {μ w} {s : State} (hs : s.Core μ w)
    {M : ℝ} (h : ‖s.mismatch‖ ≤ M) (hM : ‖A‖ * Real.exp (-0.1) ≤ M) :
    High s M

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
