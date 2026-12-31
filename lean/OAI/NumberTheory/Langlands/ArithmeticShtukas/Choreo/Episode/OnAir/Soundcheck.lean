module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Pay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode.Prompt
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Rig.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Reign
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Movie
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Activate

/-!
# High stage soundcheck

At high: actual sticker activation on any take, and
tracking of engaged inlays through upgrades of take and sampling
on static ground. This gives rehearsal+dialogue. No claim about
the static payment itself or renewal yet here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}]
  {I J : Type} {V : UFrame J} {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]

open Oasis

namespace Episode

variable {D : Daylight S} {e : Episode l a V} {g : Tune l a} {j : ℚ} {u : Hut s o l}

lemma OnAir.star {R : Rig s o l} (w : e.OnAir D g) (pos : 0 < j)
    (h : Reign D R (g.dial j)) {d m} (atTake : e.Open R.hut.rush g d m) :
    ∃ r, e.Star R.hut g j m r := by
  have lic := w.licensed atTake pos
  have hot := (h.gate.opens lic).festival w.stage_pos
  have ci := (hot.crew (.inl rfl)).runs.ci
  obtain ⟨b, play⟩ := h.play lic w.stage_pos
  have earns := play.earns w.stage_unbounded
  have hi : ∀ x, (g.high j).Wide x → (g.dial j).High x :=
    fun x enough => ((Tune.high_wide_iff w.sky.pair j x).mp enough).2
  have good : Recipe.Good (m.station (stage V) g.pair.face) b.recipe (g.high j).Wide
      (fun q => Almanac.budget ((g.dial j).price e.t q)) :=
    ⟨fun t => earns.earns (hi _ t),
      fun t a t' => earns.sends (hi _ t) a (hi _ t')⟩
  refine ⟨b.recipe, hot.ready, ⟨?_, Switch.mono play.shifts hi id (fun _ _ => id)⟩, good,
    (play.engages w.stage_unbounded).mono hi⟩
  exact ⟨_, good, fun Ω => (w.sky.outlook.continuous_budget j Ω).continuousOn⟩

lemma OnAir.rehearsal {R : Rig s o l} {k : Gears} (w : e.OnAir D g) (pos : 0 < j)
    (h : Reign D R (g.dial j)) (warm : R.hut.plate.Warm ⟨S.clock.totalDim, k⟩)
    (movie : Movie s) : e.Rehearsal R.hut g j where
  star := w.star pos h
  rise {_ m _ n _ _} step x y :=
    movie.elevator.actual (K := e.band R.hut g m) (f := g.pair.face) (m := n)
      ⟨le_rfl, rfl, (step.augment (w.capped_sunrise warm) g.pair.face).enlarges⟩
      x y (.of_forall fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩)

omit [Serre.Available] [VelocityKit] in
/-- Price convergence at all supported progressions here (either chamber). -/
lemma OnAir.tendsto_price (w : e.OnAir D g)
    {q : PIT.Qty} {qs : J → PIT.Qty} (p : Approaches V g.pair.face qs q) (j : ℚ) :
    Tendsto (fun i => (g.dial j).price (e.T i) (qs i)) V.f (𝓝 ((g.dial j).price e.t q)) :=
  w.sky.tendsto_price j fun c _ =>
    Rat.continuous_coe_real.continuousAt.tendsto.comp (tendsto_pi_nhds.mp p.tendsto c)

lemma OnAir.dialogue (w : e.OnAir D g) (movie : Movie s)
    {r' : ∀ i, e.Sheet u i} (roy : ∀ᶠ i in V.f, e.Royalty u i g j (r' i))
    {r} (z : e.CanonStar u g j r) :
    e.Dialogue u g j r r' :=
  movie.slide.actual (K := e.band u g (e.headliner u))
    (diagonal V) (Both V (g.high j).Wide) (fun _ => (g.high j).Wide)
    (fun i => (g.dial j).price (e.T i))
    z.engages (fun _ _ wide p => ⟨w.tendsto_price p.approaches j, wide⟩)
    (roy.mono fun _ y => y.shows)

end Episode
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
