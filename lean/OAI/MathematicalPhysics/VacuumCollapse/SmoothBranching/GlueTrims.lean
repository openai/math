module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldPanelFoldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Defs

/-!
# Coordinating the trims between regions of the exterior

The exterior has a temporary side to trim to just beyond the separating
surface, or in the creased case to give the artificial stop. This is
matched both with the expanding chamber trim and with the far region.
See Iq2 and Am1.

In the closed case we'll launch from a radial graph and construct an
optical function nearby through the exterior. Here are:

* Basic setup for trimming by a fold label adapted to such a graph.
* Hypotheses on the reference middle box for this construction (an
  optical function, in the relevant range, has already been placed as
  a coordinate).
* The compatibility requirements on the actual trim parameters. And,
  for the optical situation, the new label function on the middle box,
  itself optical in some range.

`Trims`, `TrimsOK`, `TrimsFit` are for both cases; `OptTrims` and
`DeckOpt` for closed case, `DeckStop` for creased.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace World.Panel

/-- A trim covers the front, with room.
(The ordering of radii is phrased as in `Closed.WideTrimsOK`.) -/
def Trim.Covers (s : Trim) (G : RadGraph) : Prop :=
  ∀ t ≤ (0 : ℝ), ∀ x, rad x = 1 → G.r (t, x) ∈ Ioo (radiusAt 1) (s.r (t, x))

lemma Trim.Covers.subset {s : Trim} {G : RadGraph} (h : s.Covers G)
    {p : V 4} (hp : p ∈ eCoords) (hG : G.gap p ≤ 0) :
    p ∈ s.phys :=
  ⟨hp, sub_neg.mpr ((sub_nonpos.mp hG).trans_lt (h _ hp.1 _ (rad_angle _)).2)⟩

/-- Radius profile on a cut equals a level, in inverted fold labels. -/
def IsLevel (r : V 3 → ℝ) (A : V 3 → ℝ) (t : ℝ) : Prop :=
  ∀ θ, rad θ = 1 → A (invert (r θ • θ)) = t

/-- A label suitable for launching the neighboring fronts. It is radially
decreasing in outward fold coordinates (`z`), including its negative
region (inward of the front in chamber coordinates). This is a convention
also used for labels running to infinity, cf. `Middle.Radial`. The
label is defined on all space even in a problem with wall. -/
structure FrontLabel (G : RadGraph) (A : V 3 → ℝ) (hi : ℝ) : Prop where
  pos : 0 < hi
  radial : Middle.Radial 1 A hi
  zero : IsLevel (fun θ => G.r (0, θ)) A 0
  bound : Trim.full.Covers G
  cont : ContinuousOn G.r (Iic 0 ×ˢ {x | rad x = 1})

/-- Simple choice, useful e.g. with a wall. -/
def wallLabel (G : RadGraph) (z : V 3) : ℝ :=
  min (1 / 100) (rim ^ 2 / G.r (0, angle z) - rad z)

class FrontLabelAPI : Prop where
  labels_eq {A : V 3 → ℝ} {hi t : ℝ} {k : ℕ∞ω} {s : Trim}
      (hs : s.Good) (hA : Middle.Radial k A hi) (ht : t ≤ hi)
      (he : IsLevel (fun θ => s.r (0, θ)) A t) :
    labels s.ann = {z | A z ≤ t} ∧ labels s.phys = {z | A z < t}

  trim {G : RadGraph} {A : V 3 → ℝ} {hi : ℝ}
      (h : FrontLabel G A hi)
      {wide : Trim} (hw : wide.Good) (hw' : wide.Covers G) :
    ∀ᶠ t in 𝓝[>] 0, ∃ s : Trim, s.Good ∧ s.Covers G ∧ s.ann ⊆ wide.ann ∧
      labels s.ann = {z | A z ≤ t} ∧ labels s.phys = {z | A z < t}

  wall {G : RadGraph} (hc : G.Reg 1 (Iic 0)) (hb : Trim.full.Covers G) :
    FrontLabel G (wallLabel G) (1/200)

namespace Trim.Good
export FrontLabelAPI (labels_eq)
end Trim.Good

namespace FrontLabel
export FrontLabelAPI (trim)
end FrontLabel

end World.Panel

open World World.Panel

namespace Middle

/-- Alignment for closed case. The separating surface has label
`A = 0` here and this particular label matches through the gate.
`A` extended by constancy in the time coordinate (i.e., taken
as a function of the spatial coordinates alone) is already optical
around this level. -/
structure Base.Opt (B : Base) (r : V 3 → ℝ) : Prop where
  lo_neg : B.lo < 0
  last_pos : 0 < B.last
  zero : IsLevel r B.A 0
  optical : ∀ p : V 4, p 0 ∈ Icc 0 1 → B.A (sp p) = 0 →
    ∀ᶠ q in 𝓝 p, Bichar.Optical B.gm (B.A ∘ sp) q

class DeckOpt [ECore] [Deck] : Prop where
  opt : Deck.ref.Opt (fun θ => ECore.Γ.r (0, θ))

/-- Alignment for creased case. -/
class DeckStop [Deck] : Prop where
  at_stop : IsLevel (fun _ => World.stop) Deck.ref.A Deck.ref.last

end Middle

namespace Glue

open Middle

/-- Compatible cuts, where at the middle side a causal nondecrease test
is available. The trim parameter `last` may be smaller than that of
the reference. -/
structure CutOK (B : Base) (gm : V 4 → Mat 4 4) (Z : V 3 → V 3)
    (trim : Trim) (side : V 4 → ℝ) (last : ℝ) : Prop where
  good : trim.Good
  low : last < B.low
  cont : Continuous side
  sub : ∀ p : V 4, p 0 ∈ Icc 0 1 → side p ≤ last → B.A (sp p) < B.mid
  out : ∀ p : V 4, p 0 ∈ Icc 0 1 → side p = last →
    ∀ᶠ q in 𝓝 p, (Lor.ofSlice gm).WTimeAt side q
  gate_le : ∀ z, side (tx 1 z) ≤ last ↔ B.A z < B.mid ∧ L (Z z) ≤ last
  gate_lt : ∀ z, side (tx 1 z) < last ↔ B.A z < B.mid ∧ L (Z z) < last
  bottom_le : ∀ z, side (tx 0 z) ≤ last ↔ z ∈ labels trim.ann
  bottom_lt : ∀ z, side (tx 0 z) < last ↔ z ∈ labels trim.phys

/-- Additional alignment for the closed-face strip.
`δ` specifies some (small) range of interest, with gate equality there
and all earlier labels staying earlier. `compact` keeps the active
range in a compact shell in the middle piece. -/
structure OptCut (G : RadGraph) (gm : V 4 → Mat 4 4) (Z : V 3 → V 3)
    (trim : Trim) (side : V 4 → ℝ) (last δ : ℝ) : Prop where
  covers : trim.Covers G
  pos : 0 < δ
  small : δ < last
  front : FrontLabel G (side ∘ tx 0) last
  gate : ∀ z, side (tx 1 z) ≤ last →
    side (tx 1 z) = L (Z z) ∨ (side (tx 1 z) < -δ ∧ L (Z z) < -δ)
  compact : IsCompact {p | p 0 ∈ Icc 0 1 ∧ |side p| ≤ δ}
  cd : ∀ p : V 4, p 0 ∈ Icc 0 1 → |side p| ≤ δ → ContDiffAt ℝ 2 side p
  optical : ∀ p : V 4, p 0 ∈ Icc 0 1 → |side p| ≤ δ →
    ∀ᶠ q in 𝓝 p, Bichar.Optical gm side q

class Trims where
  trim : ℕ → Trim
  side : ℕ → V 4 → ℝ
  last : ℕ → ℝ

class TrimsOK [Deck] [Mids] [Labels] [Trims] : Prop where
  cuts : ∀ᶠ n in atTop, CutOK Deck.ref (Mids.gm n) (Labels.Z n)
    (Trims.trim n) (Trims.side n) (Trims.last n)

class TrimsFit [WideTrims] [Trims] : Prop where
  sub : ∀ᶠ n in atTop, (Trims.trim n).ann ⊆ (WideTrims.wide n).ann

class OptTrims [Closed.Passage] [Mids] [Labels] [Trims] : Prop where
  opt : ∀ᶠ n in atTop, ∃ δ,
    OptCut (Closed.Passage.h n).toRadGraph (Mids.gm n) (Labels.Z n)
      (Trims.trim n) (Trims.side n) (Trims.last n) δ

class RefOptAPI : Prop where
  /-- The reference itself can be trimmed for closed-case optical alignment. -/
  trim {B : Base} {k : ℕ} (hk : 2 ≤ k) {G : RadGraph}
      (hB : B.Ok 1 k) (h : B.Opt (fun θ => G.r (0, θ)))
      (hG : G.Reg 1 (Iic 0)) {wide : Trim} (hw : wide.Good) (hw' : wide.Covers G) :
    ∀ᶠ t in 𝓝[>] 0, ∃ s : Trim, s.ann ⊆ wide.ann ∧
      CutOK B B.gm B.Z s (B.A ∘ sp) t ∧
      ∃ δ, OptCut G B.gm B.Z s (B.A ∘ sp) t δ

@[instance_reducible]
def fixedTrims [Deck] : Trims where
  trim _ := Trim.full
  side _ := Deck.ref.A ∘ sp
  last _ := Deck.ref.last

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Glue.fixedTrims

end Glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
