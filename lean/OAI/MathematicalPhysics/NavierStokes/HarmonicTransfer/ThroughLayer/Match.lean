module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.FocusingSolution
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Short


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField FocusingFixedPoint
open scoped FastPack

variable [Scale] [Capacity]

class Notch where
  boost : Note → Bulk
  β : Note → FocusingFixedPoint.Seed
  yD : Note → Sea
  H : Note → Side → Sea
  W : Note → Side → Sea

namespace Notch

variable [Notch]

abbrev wind (n : Note) (back front : FocusingFixedPoint.Anchor) : FocusingFixedPoint.Wind :=
  (back, front, boost n, β n)

structure Plain (f : Sea) (m : ℝ) : Prop where
  real : star f = f
  pays {x} : x ∈ FocusingFixedPoint.win.slab.dom → Packet.Pays (FocusingFixedPoint.chart.box x) f m

variable [Params] [Layout] [LayoutBounds] [FocusingFixedPoint.Nominal] [Birth]

structure Fits (n : Note) : Prop where
  real_boost : star (boost n) = boost n
  real_β : star (β n) = β n
  boost_low (b i j) : Label.low j → boost n b i j = 0
  boost_pad (b i) : AxisymmetricTransport.padded b i → boost n b i = 0
  continuity (b i) :
    Packet.dt (boost n b i) + Packet.dz (boost n b i * nominal.u b i) = 0
  boost_sync (b i) :
    Packet.Sync Set.univ (boost n b i)
      (if b = .core ∧ i = .rc then born n.gr else 0)
  fee (back front b i) {x} :
    x ∈ FocusingFixedPoint.win.slab.qSlab.dom → (wind n back front).Fee b i x
  yD_plain : Plain (yD n) (cost (-0.3))
  H_plain (s) : Plain (H n s) (cost (-1.8))
  W_plain (s) : Plain (W n s) (cost (-1.8))

/-- Regular dependence (preserving analytic discs) and the pointwise budgets.
The boost specifically matches `born` in its lane; for all corrections
we have budgets on the whole Pre tile. -/
class Law : Prop where
  rig_boost : RigOn boost noteSet
  rig_β : RigOn β noteSet
  rig_yD : RigOn yD noteSet
  rig_H : RigOn H noteSet
  rig_W : RigOn W noteSet
  fits {n} : n ∈ noteSet → Fits n

export Law (rig_boost rig_β rig_yD rig_H rig_W fits)

omit [Params] in
theorem Fits.good {n : Note} (h : Fits n) {back front : FocusingFixedPoint.Anchor}
    (hb : back.Good) (hf : front.Good) (hs : back.base.Sync FocusingFixedPoint.seam front.base)
    (hw : ∀ b i, Packet.Sync FocusingFixedPoint.seam (back.weight b i) (front.weight b i)) :
    (wind n back front).Good :=
  ⟨hb, hf, h.real_boost, h.real_β, hs, hw, h.boost_low, h.boost_pad,
    h.continuity, h.fee back front⟩

end Notch
end HarmonicTransfer.ThroughLayer

/-!
## Seed data identity

Values to use in the Old state of the Pre solver match the Long solution,
at points of the core on the seam. Here `x : Face` is always on the
`EmissionCurve` side (we pull even far out, using periodicity). We evaluate Cylinder
packets at the corresponding point boosted in z. Angular coordinate and
physical time unchanged.
-/

namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField Segment
open scoped FastPack FastEnds

variable [Scale] [EmissionCurve]

namespace Notch

abbrev cyl (x : Face) : 𝓡 × 𝓡 :=
  (x.1.1, EmissionCurve.z x.1.2 + U * x.1.1)

variable [Capacity] [Seed] [FocusingFixedPoint.Nominal] [Notch]

structure Surface (n : Note) (x : Face) : Prop where
  y : Packet.eval (cyl x) x.2 (FocusingFixedPoint.nominal.oY + yD n) =
    (EmissionCurve.r x.1.2 + (seed n).story.outer.h x) ^ 2 / 2
  φ (s) : Packet.eval (cyl x) x.2 (H n s) =
    ((seed n).air s).φ (x, 1 - EmissionCurve.r x.1.2)
  r (s) : Packet.eval (cyl x) x.2 (W n s) =
    ((seed n).air s).v.r (x, 1 - EmissionCurve.r x.1.2)

abbrev starter (n : Note) : FocusingFixedPoint.Seed :=
  (wind n 0 0).old.seed

abbrev read (n : Note) (x : Face) (b : Block) (i : Strip)
    (y q : 𝓡) (k : FocusingFixedPoint.SeedVar) : 𝓒 :=
  Packet.eval ((cyl x, y), q) x.2 (starter n k b i)

structure Flows (n : Note) (x : Face) (b : Block) (i : Strip) (y q : 𝓡) : Prop where
  m : read n x b i y q .m =
    (EmissionCurve.g x.1.2 : 𝓒)⁻¹ * (seed n).story.film.m b i ((x, y), q)
  u : read n x b i y q .u =
    EmissionCurve.g x.1.2 * (seed n).story.film.u b i ((x, y), q) + U
  l : read n x b i y q .l =
    (EmissionCurve.r x.1.2 + (seed n).story.film.h b i ((x, y), q)) ^ 2 *
      (seed n).story.film.v b i ((x, y), q)
  wx : read n x b i y q .wx =
    EmissionCurve.g x.1.2 * (seed n).story.thread.wx b i ((x, y), q)
  wa : read n x b i y q .wa = (seed n).story.thread.wa b i ((x, y), q)

structure Match (n : Note) (x : Face) : Prop extends Surface n x where
  flows (b i) {y q} : y ∈ yBand.dom → q ∈ qBand.dom → Flows n x b i y q

variable [Params]

class Concord : Prop where
  agree : ∀ {n}, n ∈ noteSet → ∀ {x : Face}, x.1.1 ∈ FocusingFixedPoint.win.tile.dom →
    Keep x.1.1 → Core x.1.2 → Match n x

export Concord (agree)

end Notch

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
