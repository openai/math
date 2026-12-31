module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastSparkCriteria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportPortfolio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing

/-!
# Through the wardrobe

ADS rgeo strips, breact pen geometry (compare also the
year licenses of the exterior relay). Here: finishing the
**individual pen** from the layer criterion.

`Costume` for the one cell. With `Fit`, a valid gear and
a sufficiently regular nominal metric in every frame,
the stave and mast meet the lens, width and joint
covariance requirements even with the enlarged spectator
space (`sky`), including translating and rotating
observers. We get `Spark.Entry`. If available, an extra
budget for chart conditioning survives this enlargement.
`Wardrobe` is the contract for this, and also covers the
correspondence with raw construction (renders).

Here the simplifying idea for the enlarged space is that
families of patch **endpoints**, not the transfer across
frames of entire families of integrators, are what the
lens needs. We transfer the endpoints affinely. Joint
endpoint regularity then enlarges straight from geodesic
shooting regularity. Angular tests, using same-endpoint
gradients and comparisons, are compatible across frames
as well.

## Map

Our role in ADS's tiled pencils (Hypothesis Phase launches in strips).
Varying spectator, we have to run with whole pens satisfying
estimates and analytic width requirements, including joint ones,
even after changing frames. A pen already includes the two wing
choices. When tiled we use a single strip coordinate (not doing
a general number of tile dimensions). Here we get the pen out
of criteria (`Ward`) that can be verified with local tests of the
geometry, even using different sheets with phase jumps; and we
give the ingredients to enter further tests, not proving e.g.
the heading gaps or any conditions on pen pairs here. Vocabulary
of outputs: see `B.Stave.Core`, `B.Stave.Law` and
`Spark.Criteria`. Think:

* `Warm`, Sail and Mast for using tile characters.
  Up to orientation sign we're taking the offset, with translation zero. Gradient in spacetime
  of the unwrapped offset is `freq`; have coherent lifts wherever
  flagged. In the tiled case we prove the non-characteristic test for tiles,
  from the square forecast.
* On the other hand each wing itself must also include patches
  and their displacement registration, the chirp warping, etc.
  (`Lens`, working from `Shot` inputs).
* Entry already has e.g. the phase and gradient formulas at the
  tighter marker through which one will test clearance.
* `Wardrobe` contract actually gives us flag formulas and
  distinguishes how the angular tests through ink correspond
  under frame change. Also rendering for the original construction
  and an optional **sharper** chart-conditioning result (see
  `Token`).

Proof file:

* I. Single half (`Yarn`): painting, including duplicates
  (`deck`; extend the duplicate launch comparison through the
  ink margin by the geodesic correspondence). `meets` for lens,
  still in the original frame. Projection trick: already get the
  shooting *estimates* in the original frame with sky spectators
  (`flat`, `Yarn.widths`). Then `Turn`: snapshot covariance of
  tests like `meets` under change of frame and of the finished
  stave and mast in a snapshot. Shooting estimates with the frame
  change (`silk_widths`, using `Wind.rate` for the dependence
  of frames on the sky spectator). We pay for the spatial part
  of endpoints but not their absolute times.
* II. Still in one half: `win`, window quality (now with moving
  frames); shot quality; width forecasts of Entry (`escort`).
  Warm both halves for tile characters; crucially this puts
  estimates and widths through all sheets together, including
  coherence (`Hammock`). To get `freq` on flags we can calculate
  from any flag preimage by phase differentiation
  (`read_gradient`), paying nothing in period jumps. Lift also
  for probing the screening band. Finish via the lens.
  `Suit.dressed`: all together, including stave covariance
  (estimates first; this enables final covariance because we
  have usable license in both frames; the calm sky point gives
  us the license in the original frame).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc DSL Stave Silo Silo.Passport Rotate
open scoped Matrix

section
variable [Zoom]

/-! ## Moving frame

The breeze update can be made with an arbitrary affine
isometry, though our estimates are for the `Sky` family.
The guide's role after the update is only to record the
metric.
-/

def Half.breeze (i : Iso) (f : Half K) : Half K :=
  { f with
    win := { f.win with pos := i.symm.pos ∘ f.win.pos
                        origin := i.symm.pos f.win.origin }
    hit := fun z => i.symm.pos ∘ f.hit z
    guide := { f.guide with g := Breeze.base i f.guide.g } }

@[simp] theorem Half.breeze_ident (f : Half K) : f.breeze .ident = f := by
  unfold breeze
  have h : Iso.ident.symm.pos = id := by funext; simp [Iso.pos_ident]
  rw [h, Breeze.base_ident]
  rfl

namespace Costume

def sky (c : Costume K) : Costume Sky :=
  { c with nom := Passport.base c.nom, half := fun e v => (c.half e (v 2)).breeze (wind v) }

theorem sky_half_calm (c : Costume K) (e v) : c.sky.half e (calm v) = c.half e v := by
  change Half.breeze (wind (calm v)) _ = _
  rw [wind_calm, Half.breeze_ident]; rfl

theorem pull_sky_calm {V : Type} (c : Costume K) (v : V → K) :
    c.sky.pull (calm ∘ v) = c.pull v := by
  unfold pull
  have h : c.sky.nom ∘ (calm ∘ v) = c.nom ∘ v := funext fun _ => base_calm _ _
  have h' : (fun e => c.sky.half e ∘ (calm ∘ v)) = (fun e => c.half e ∘ v) :=
    funext fun _ => funext fun _ => c.sky_half_calm _ _
  rw [h,h']
  rfl

end Costume

/-! ## Through an angle test -/

namespace Half

/-- Transfer from unbreezed shots through bright ink.
Here `i` will be `wind v`. -/
structure Breezy (i : Iso) (f : Half K) (a : Coord K) : Prop where
  head : (f.breeze i).shot.head 0 a = i.mᵀ *ᵥ f.shot.head 0 a
  gradient : (f.breeze i).shot.gradient a =
    i.mᵀ *ᵥ f.shot.gradient a
  dir : (f.breeze i).shot.dir a = i.mᵀ *ᵥ f.shot.dir a
  time : (f.breeze i).shot.time a = f.shot.time a
  norm : (f.breeze i).shot.norm a = f.shot.norm a
  rate : (f.breeze i).shot.rate a = f.shot.rate a
  gain : (f.breeze i).shot.gain a = f.shot.gain a
  tilt : (f.breeze i).shot.tilt a = f.shot.tilt a
  sep : (f.breeze i).shot.separation a = f.shot.separation a

/-! ## One snapshot -/

/-- Consequences at one snapshot. In particular the warm
frequency formula applies even outside the mast marker,
on positive flag. -/
structure Cast (h : ℝ) (r : Gear) (f : Bool → Half K) : Prop where
  shot (e) : Lens.Shot.Solo h r (f e).shot
  window (e) : Hammock.WindowOK Hammock.hammock.toMechanism Hammock.renderer (f e).win
  light (e) : Hammock.Coats (f e).win (f e).light
  flag (e) : Hammock.Coats (f e).win (f e).flag
  mark (e short) : Hammock.Coats (f e).win ((f e).mark short)
  haze (e short) : Hammock.Coats (f e).win ((f e).haze short)
  warm : r.tiled → Hammock.WarmOK Hammock.hammock Hammock.renderer r
    (warm f) (fun e => (f e).flag)
  lift {x} : 0 < (stave r.tiled f).sail.flag x → ∃ e a,
    (f e).win.pos a = x ∧ (f e).win.Tagged a ∧
    (stave r.tiled f).sail.flag x ≤ 2 * (f e).flag a
  freq {e a} : 0 < (f e).flag a →
    (stave r.tiled f).sail.freq ((f e).win.pos a) =
      (Wing.sign e / (f e).tau) • (f e).shot.gradient a
  dif {e a} : Bright ((f e).ink a) →
    difZ (f e).win.pos a (0,1) = (f e).shot.head 0 a

end Half

/-! ## Full criterion and results -/

namespace Costume

/-- Nominal metric widths for payment; uses
`Passport.base` for the enlarged spectator space. -/
structure Paid (c : Costume K) : Prop where
  valid : c.gear.Valid
  healthy (v x) : Healthy (c.nom v x)
  width : UniformZ (bid c.gear) (Function.uncurry c.nom)
  sky : UniformZ (bid c.gear) (Function.uncurry (Passport.base c.nom))

structure Dressed (c : Costume K) (b : K → K4 → K) : Prop where
  entry : Spark.Entry c.sky
  warm : c.gear.tiled → Hammock.Warm.Quality c.h c.gear
    (fun v => Half.warm (fun e => c.sky.half e v))
    (fun v e => (c.sky.half e v).flag)
  snap (v) : Half.Cast c.h c.gear (fun e => c.sky.half e v)
  breezy {v : Sky} {e a} : Bright ((c.half e (v 2)).ink a) →
    (c.half e (v 2)).Breezy (wind v) a
  band : Pen.Glass.GoodBand c.gear.b c.sky.stave (Passport.band b)
  sharp : c.Sharp → ∀ e, Chart.Quality c.gear.b c.gear.η
    (fun v => ((c.sky.stave v).wing e).chart)
  stave : c.sky.stave = Passport.stave c.stave
  mast : c.sky.mast = Passport.mast c.mast
  render {v} {g : Hy (Bool → Half ℝ)} :
    (∀ e, (c.half e v).Render (g e)) →
    (c.stave v).Renders (Half.staveRaw c.gear.tiled g)

theorem Dressed.calm {c : Costume K} {b} (h : c.Dressed b) (v) :
    Half.Cast c.h c.gear (fun e => c.half e v) := by
  simpa only [sky_half_calm] using h.snap (Passport.calm v)

end Costume

end

/-- License of one pen. -/
class Wardrobe : Prop where
  dressed : ∀ [Zoom] {c : Costume K} {b}, c.Fit b → c.Paid → c.Dressed b

namespace Costume.Fit
export Wardrobe (dressed)
end Costume.Fit

/-! ## Using the criterion -/

variable [Zoom]

namespace Half

variable {i : Iso} {f g : Half K} {r : Gear} {a b : Coord K}

theorem breeze_pos : (f.breeze i).shot.chart.pos a = i.symm.pos (f.shot.chart.pos a) := rfl

theorem breeze_g (x) :
    (f.breeze i).shot.g (i.symm.pos x) = i.mᵀ * (f.shot.g x) * i.m := by
  change i.mᵀ * (f.shot.g (i.pos (i.symm.pos x))) * i.m = _
  rw [Iso.pos_pos_symm]

theorem breeze_hit (μ) : (f.breeze i).shot.hit μ a = i.symm.pos (f.shot.hit μ a) := rfl

theorem Breezy.chime (h : f.Breezy i a) (k : g.Breezy i b) :
    (f.breeze i).shot.chime (g.breeze i).shot a b = f.shot.chime g.shot a b := by
  unfold Lens.Shot.chime
  rw [h.gradient, k.dir, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, i.orth', Matrix.one_mulVec]

theorem Breezy.ring (h : f.Breezy i a) (k : g.Breezy i b) :
    (f.breeze i).shot.ring (g.breeze i).shot a b = f.shot.ring g.shot a b := by
  unfold Lens.Shot.ring
  rw [h.dir, k.dir, breeze_pos, breeze_g, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ i.m i.mᵀ, i.orth', Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    i.orth', Matrix.one_mulVec]

/-! ### Using geodesic geometry on ink -/

variable (h : f.Groom r) (ha : Bright (f.ink a))
include h ha

theorem Groom.geodToken : Geod.Token (bid r) f.shot f.guide f.fringe a :=
  ⟨⟨rfl,rfl,rfl,h.fit.hit⟩,(h.seat ha).pos,(h.seat ha).guide,(h.seat ha).fringe⟩

theorem Groom.pos : f.win.pos a = f.guide.Z a :=
  eq_of_eventuallyEq_nhdsZ (h.seat ha).pos

variable [Geod.LensTheory]

theorem Groom.head : f.shot.head 0 a = f.guide.heading a :=
  (h.geodToken ha).facts.head

theorem Groom.gradient : f.shot.gradient a = f.grad a := by
  unfold Lens.Shot.gradient
  rw [(h.geodToken ha).facts.core]
  rfl

theorem Groom.norm : f.shot.norm a = f.square a := by
  have p : f.shot.chart.pos a = f.guide.Z a := h.pos ha
  unfold Lens.Shot.norm
  rw [p, h.gradient ha]
  rfl

end Half

/-! ### Packing -/

namespace Costume.Dressed
variable {c : Costume K} {b : K → K4 → K}

/-- Fill in the conditioning token if sharp. -/
theorem token (h : c.Dressed b) (hc : c.Sharp)
    {t : Toll} (hb : t.charge = c.gear.b) (he : t.η = c.gear.η) (e) :
    Passport.Token t (Passport.ruling c.sky.stave e) := by
  unfold Passport.Token Toll.Token
  have g : c.gear.Valid := (h.entry.stave.legal 0).valid
  have b₀ := g.η_nonneg.trans g.η_le
  rw [hb, he]
  refine ⟨_, .refl _, le_rfl, b₀, g.η_nonneg, b₀, fun _ => h.sharp hc e, ?_⟩
  have w := (h.entry.stave.wing e).warp
  intro _
  exact { w with
    sec_g_inv := fun v l y z => (w.sec_g_inv v l y z).mono (neg_le_neg g.cost_le) }

/-- With this token or one made specially. -/
theorem equipped (h : c.Dressed b)
    {t : Toll} (ht : ∀ e, Passport.Token t (Passport.ruling c.sky.stave e)) :
    Equipped t c.gear (Passport.base c.nom) (Passport.stave c.stave)
      (Passport.band b) (Passport.mast c.mast) := by
  rw [← h.stave, ← h.mast]
  exact ⟨h.entry.stave, h.entry.mast, h.band, ht⟩

end Costume.Dressed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
