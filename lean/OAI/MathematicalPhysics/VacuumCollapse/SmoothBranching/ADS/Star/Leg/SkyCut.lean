module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Row
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Host.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalObserverAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Sky

/-!
# Recognizing the AF seed's last cut

ADk3; final-cut convention in ADl. For the asymptotically flat comparison
in the singular experiment, we need more than data and a conformal solution
on some box. We identify that solution, through the horizon cut, in the
completion of an **extension** of an actual MG development. We record that
there's a future singularity, and that the cut really gives the last cut in
this completion (with ordinary Scri below).

Two descriptions of Scri are in play:

* `Sky.End` attests the *global* statements about the last cut; this
  description carries no chosen static calibration.
* `Box` is the local, statically calibrated solution. It is this calibration
  (angles included) which is used on the RHS of the limit formulas.

An injective chart identifies ordinary Scri and the cut. In particular we
are **not** identifying spherical labels, optical times or a choice of Bondi
frame of a `Sky` with the ones in a `Box`. The cut set is identified. The
continuation used for reading through the cut is in the box itself, not via a
claim of uniqueness across different extensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

/-- The horizon portion of the box. -/
def exitFace (l : Leg) : Set (V 4) :=
  {p ∈ l.box.K | l.box.w p = l.box.a}

/-- Pre part of the box through the horizon, with earlier static region. -/
def sun (l : Leg) : Set (V 4) :=
  {p ∈ l.box.K | l.box.a ≤ l.box.w p} ∪ Attach.Host.wedge 1 l.box.R

/-- Last-cut witness data. `g` uses station units; divide lengths by
`mass` for the unit-mass statement of development of the seed. -/
structure Witness where
  N : Mfd 4
  g : Lor N
  h : Lor N
  mass : ℝ
  M : Set N
  P : Set N
  B : Set N
  D : Set N
  σ : V 3 → N
  sky : Sky N
  φ : V 4 → N

namespace Witness

def normalized (w : Witness) : Lor w.N :=
  w.g.scale (w.mass⁻¹ ^ 2)

/-- The static calibration applies *to* the completed development in this
sense: the box with static wedge maps into the completion with exact
metric correspondence, anchored to the marking along the horizontal
static end. `sky` supplies the last-cut facts and `φ` takes the horizon cut
to exactly that cut.

The witness's singularity and Scri criteria use `g`, with lengths measured
in the same units in all of them. The `MG` criterion is imposed in seed
units (same spacetime). The conformal-factor equality and cone equality
encode pullback with this scaling. -/
structure Valid (w : Witness) (l : Leg) : Prop where
  pos : 0 < w.mass
  mg : w.normalized.MG w.M w.σ
  data : w.normalized.data w.σ = l.seed.d
  vacuum : w.g.Vacuum 2 w.P
  scri : w.sky.End w.g w.h w.M w.B w.P w.D
  canonical : Cau.Plus.Canonical w.g w.h w.M w.B w.sky
  affine : Cau.Plus.AffineTest w.g w.M w.B w.sky
  exhausts : w.g.Exhausts w.M w.P w.D
  visible : ∀ x ∈ w.M, w.h.Visible w.M w.B x
  singular : ∃ a γ,
    w.g.IsEmitter w.M true false a γ ∧
    (∀ᶠ t in 𝓝[<] (0 : ℝ), (γ t).base ∈ w.g.chronFuture w.M (range w.σ)) ∧
    w.sky.Arrivals w.g w.h w.M w.B a γ
  shelf : Attach.Host.Shelf 2 1 l.box.R l.box.c
  maps : MapsTo w.φ l.sun w.D
  inj : InjOn w.φ l.sun
  cd : ∀ p ∈ l.sun, CdAt (flat 4) w.N 2 w.φ p
  jac_ne : ∀ p ∈ l.sun, (jac (flat 4) w.N w.φ p).det ≠ 0
  pull : ∀ p ∈ l.sun, ∃ r : ℝ, 0 < r ∧
    w.sky.Ω (w.φ p) = r * l.box.c.Ω p ∧
    ((w.h.pullback (flat 4) w.φ).cone p) =
      (Cone.ofSlice (l.box.c.g p)).scale ((w.mass * r) ^ 2)
  ordinary : ∀ p ∈ l.sun, w.φ p ∈ w.B ↔ p ∉ l.exitFace
  covers : w.B \ w.M ⊆ w.φ '' l.sun
  cut : w.φ '' {p ∈ l.exitFace | l.box.c.Ω p = 0} =
    range (fun θ => w.sky.e (w.sky.cut w.B θ, θ))
  anchor : ∀ x, l.box.R ≤ rad x →
    w.φ (Static.bend 1 l.box.R (Static.bottom 1 x)) = w.σ x

end Witness

/-- The singular AF solution's box gives its genuine last cut. Use for a
valid leg at sufficiently high order, with the calibration of `Box.last`. -/
def HasCut (l : Leg) : Prop := ∃ w : Witness, w.Valid l

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg
