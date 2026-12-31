module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.ForeArray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnChef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Dawn for the burner

This file verifies the solver, geometry and calibration inputs to
`Window.dawn`, giving `Fore`: the bare-solve estimate for a stove
of cutting and optical charges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- We often have function spaces with many curried arguments.

set_option synthInstance.maxSize 2048

@[expose] public section
noncomputable section

open ZoomCalc Engine
open scoped ZoomCalc.Tablet Classical

namespace Flue
open Place Engine.Aurora Engine.Kiln Keeper

variable [Request] [Design] [Forecast] [Zoom]
variable {i : G.Issue} {z : Slip}

/-! ## The tent and the pilot -/
theorem low_depth (i : G.Issue) :
    Low i.y.nextDialPrices.W (2 * i.d.Hdiam) :=
  i.y.nextScale.Hdiam.low.of_abs_le (by
    rw [abs_mul (2 : K)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num))

theorem tent_halo {X} (h : X ∈ tent (program i)) : Campaign.halo i X := by
  refine Fuzzy.trans h (Fuzzy.of_le ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) i.y.nextScale.Hdiam_pos.le

theorem plate (hc : i.Credible) {X Y} (h : X ∈ tent (program i))
    (hp : Price (101 * (program i).d) (Y - X)) : Y ∈ tent (program i) := by
  refine Fuzzy.perturb h (low_depth i) ((Door.high_level hc.regular
    (hp.high ?_)).of_abs_le (abs_abs_sub_abs_le_abs_sub _ _))
  change Depth.W i.y.x + i.cost < 101 * G.Mic.depth i
  eprice [i.y.pos]

theorem shallow (hc : i.Credible) {p : K4} (hp : Price (2 * (program i).d) (p 2)) :
    (program i).ann.pocketChart p ∈ tent (program i) := by
  change Price (2 * G.Mic.depth i) _ at hp
  change Fuzzy |i.ann.level (i.ann.pocketChart p)| (2 * i.d.Hdiam)
  rw [Door.level_chart hc.regular (Broadcast.band hc (hp.high (by eprice [i.y.pos])))]
  have h := (hp.high (by change Depth.W i.y.x < _; eprice [i.y.pos])).abs_lt (low_depth i)
  rw [abs_of_pos (mul_pos (by norm_num) i.y.nextScale.Hdiam_pos)] at h
  exact .of_le h.le

theorem venue_axis {r} (L : Campaign.Legacy i z r) (a t) :
    Set.EqOn (r.venue (a + Pi.single 1 t)) (r.venue a) (tent (program i)) := by
  intro x hx
  ext j k : 1
  exact L.sky_cue (L.venue .bare j k) x (tent_halo hx) _ _

theorem venue_flow {r} (L : Campaign.Legacy i z r) : (program i).Flowing r.venue := by
  intro a a' φ h x _
  have eq : Campaign.Dance i a a' φ := by
    refine ⟨a - a', (sub_add_cancel ..).symm, ?_⟩
    cases h with
    | beat h e => exact .inl ⟨h, e⟩
    | rest h e => exact .inr ⟨h, e⟩
  rw [L.venue_dance eq, Rotate.Map.mat_apply]
  have em (M : KM) : M.map (Rotate.Map.scalar ⟨φ, false⟩) = M := by
    ext : 1; rw [Matrix.map_apply, Rotate.Map.scalar_apply]; rfl
  rw [em]
  exact (φ.mat_unmat _).symm

/-! ## Setting the scene -/
variable [E.Size] [Socket] {o : Office (program i)}

omit [Socket] in
theorem valid (o : Office (program i)) : (s o).Valid :=
  (age_valid (program i)).showing (by eprice [(program i).yr.pos]) _

/-- The resources we draw on in this estimate: background geometry and cue,
the solver and its stability in finer invariant subspaces, the launched seeds,
the optical law, and exchange across the pocket slide. -/
structure Scene (i : G.Issue) (z : Slip) (o : Office (program i)) : Prop where
  credible : i.Credible
  legacy : Campaign.Legacy i z o.oracle
  hot : o.Hot
  guarded : o.Guarded
  authentic : Authentic o.toJar o.vignette o.seed o.ehDock
  kettle : Kettle o (s o)
  tour : o.Tour
  thermal : Thermal o (s o) .warm .wall

namespace Scene
variable (ho : Scene i z o)
include ho

theorem shelf [ArcTheory] : Shelf o where
  pos := by eprice [(program i).yr.pos]
  twig d := (twig_range (program i) d).1
  bud d := le_trans (by eprice [(program i).yr.pos]) (bud_big (program i) d)
  small := by
    rw [ho.legacy.width]
    change _ ≤ i.y.f * i.menu.v 220
    eprice [i.y.pos]
  lit := ho.thermal.lit
  accepts := ho.hot.venue ho.legacy (valid o) Season.warm_valid .wall .bare
  flow := venue_flow ho.legacy
  wave := ho.kettle.seed.wave
  moving := ho.kettle.seed_moves
  price := ho.kettle.seed.price

theorem admission : (s o).Admission :=
  ho.authentic.admission (valid o).sound

section
variable (j : Job (program i).page → Part)

theorem tile : (screen o j).Tile (s o) .bare where
  toValid := Keeper.valid ho.admission j (Lookup.depth_pos i) _
  axis := Iff.rfl
  halo := id
  closed := .bare
  plate h hx := plate ho.credible hx h
  still _ h := h.elim
  band h a θ θ' k := ⟨Iff.rfl, fun _ _ t =>
    (Keeper.band ho.admission j t a θ θ' _ k).trans (fixed _ _ _ h _ _ _)⟩
  fixed := ⟨_, fun _ _ h _ _ _ => ⟨Iff.rfl, fun _ _ t => fixed _ _ t h _ _ _⟩⟩

theorem rail : (screen o j).Rail (s o) .wall Set.univ where
  ride h _ _ _ _ hok := by
    refine ⟨hok, fun _ => ⟨?_, ?_⟩, id⟩
    · obtain ⟨p, hp, e⟩ := h.child.active.lit
      change _ ∈ tent (program i)
      rw [←e]
      exact shallow ho.credible hp.depth
    · intro t
      refine (Keeper.speaks ho.admission j (Lookup.depth_pos i) t h.speaks).trans ?_
      exact (Keeper.speaks ho.admission j (Lookup.depth_pos i) t h.child).symm
  focus h := by cases h
  quiet h := by cases h
  global h := by cases h

theorem booth [VentTheory] : (box o j).Lit (f o) .bare :=
  VentTheory.lit ho.hot.sound
    ((ho.guarded.corner (valid o) Season.warm_valid (ho.tile j)).place
      (by intro eq; cases eq) (ho.rail j))

end

theorem shield [ArcTheory] [VentTheory] : Shield o where
  toShelf := ho.shelf
  axis := venue_axis ho.legacy
  ether _ := ho.guarded.ether
  sound := (valid o).sound
  admission := ho.admission
  coinage := ho.authentic.valid.visible.toCoinage
  speaks := ho.kettle.speaks
  shift hk hl t := (ho.authentic.debut (valid o) hk).shift _ _ t hl
  booth j := ho.booth j

/-! ### Optical test

We need analyticity of the optical sensor about nominal input, and exact
control of what happens under sliding on faces missing a launch per cohort.
For the latter, output `J` gets axial invariance from the gate and equivariance
from exchange across rotated fuels.
-/
open Heat

section
variable [Axis.Theory] [BoilerTheory]

theorem tuned {k} (hk : (h o).Paid (f o) .bare k) : Tuned (program i) (Out (f o) k).J := by
  rw [Out, Furnace.solve_finish]
  exact ho.thermal.quiver.tune ho.thermal.lit.warm (ho.thermal.lit.solve_done hk)

theorem smooth [ArcTheory] [ButterflyTheory] {p} (hp : Walk (program i) p) (v j) :
    Coal.Smooth (h o) (f o) (scale (program i)).p (x o) (eye o v p j) := by
  have hl := ho.thermal.lit
  have hx : (h o).Paid (f o) .bare (x o) :=
    ⟨ho.shelf.accepts, hl.wild_zero.wave, .zero⟩
  constructor
  · intro σ _ w hw g hg hgm
    let J t := (Out (f o) (Butterfly.affine (x o) w (g t))).J
    refine (ho.thermal.quiver.arc (a := Sky.rest v) (J := J) hp
      (fun z hz => ?_)).apply j
    exact (hl.plume_J.spark (x := (Sky.rest v, 0, z)) hz).hol hl hx hw hg hgm
  · intro y hy h
    have c := ho.thermal.quiver.lip (a := Sky.rest v) (a' := Sky.rest v)
      (ho.tuned hy) (ho.tuned hx) hp (fun z hz _ => h.J _ _ hz)
    exact (c j).mono (by
      change -(i.y.f * i.menu.v 220) ≤ 0 - Ark.cut i.y
      eprice [i.y.pos])

omit ho [E.Size] [Socket] [Axis.Theory] [BoilerTheory] in
theorem aloft {wa} {F} (h : Fletch (program i) wa F) : Aloft (program i) (restJet F) :=
  h.lift.comp ((LiftsOn.id.fst.post lift_rest).pair LiftsOn.id.snd) (fun _ => id)

omit [Axis.Theory] in
theorem lift {k} (hk : (h o).Paid (f o) .bare k) :
    Aloft (program i) (arrow (program i) (Out (f o) k).J) := by
  have ft : Fletch (program i) (s o).widths (sight (program i) (Out (f o) k).J) :=
    ho.thermal.fletch (ho.thermal.lit.ticket hk).graded.J
  exact aloft ft

end

variable [VentTheory] [Axis.Theory]

theorem pan {k} (hk : (h o).Paid (f o) .bare k) (hg : (program i).Flowing k.1)
    (hy : (program i).Moving k.2) :
    Pan (program i) (sight (program i) (Out (f o) k).J) :=
  ho.thermal.quiver.pan ((ho.tour.solve_self ho.hot.sound
    (ho.hot.place (valid o) Season.warm_valid (by intro eq; cases eq)) hk).moves hg hy).J

omit [Axis.Theory] [VentTheory] in
theorem shift {J} (hp : Pan (program i) (sight (program i) J))
    (hj : ∀ a t z, z ∈ o.oracle.Ω → z.1 ∈ tent (program i) → J (a + Pi.single 1 t) z = J a z)
    {p} (hw : Walk (program i) p) (v t) :
    arrow (program i) J v p = arrow (program i) J v (T.Glide.slide 0 t p) := by
  change sight (program i) J (Sky.rest v) p = sight (program i) J (Sky.rest v) (T.Glide.slide 0 t p)
  rw [←hp.slide hw]
  have eq : ∀ x : K, (![0, x, 0] : Air) = Pi.single 1 x := by
    intro; funext j; fin_cases j <;> simp
  rw [zero_mul, zero_mul, eq]
  symm
  refine ho.thermal.quiver.congr hw (fun z hz he => hj _ _ _ hz ?_)
  rw [he]
  exact shallow ho.credible hw.2

theorem window [ArcTheory] [BoilerTheory] [ButterflyTheory] : Window o where
  toShield := ho.shield
  smooth := ho.smooth
  lift := ho.lift
  slide hp := hp.slide 0
  cleared hp hk hg hy he v j t :=
    congrFun (ho.shift (ho.pan hk hg hy) he.J hp v t) j

end Scene

/-! ## Single-cohort calibration via Kiln; conclusion -/
theorem calibrate (day : Dawn o) (dew : Dew o) (F) (hF : Fire o F) :
    Sight o F := by
  have sun : Dawn.Solar o age (F none) :=
    ⟨age_valid (program i), rfl, hF.good none, hF.cut, ⟨_, hF.price none⟩⟩
  have star d := dew.star (age_valid (program i)) (hF.good (some d)) (hF.star d)
    (hF.hollow d) (hF.price (some d))
  exact
    { cut := day.eff sun
      night := fun d _ a hg => (star d).1 a (cartInt_enc.mpr ⟨.zero, hg, .zero⟩) (eh_enc ..)
      dark := fun v _ hp => day.arrow sun hp v
      bid := fun d v _ hp => (star d).2.1 hp v
      lift := fun d => (star d).2.2 }

variable [Charter] [Touch.Battery] [FrameTheory] [G.Head.Flute]
  [Elastic.Symbol.Boards] [Elastic.Symbol.Quill] [Elastic.Symbol.Wicket] [Elastic.Ingot]
  [Geo.Camera] [G.Bank]
variable [Calder] [World] [KettleTheory] [TourTheory] [Archery]

theorem scene (ho : Office.Honest i z o) : Scene i z o where
  credible := ho.package.guide.credible
  legacy := ho.package.guide.legacy
  hot := ho.hot
  guarded := ho.guarded
  authentic := ho.package.authentic
  kettle := KettleTheory.kettle ho (valid o) (by intro h; cases h)
  tour := ho.tour
  thermal := ho.thermal (valid o) Season.warm_valid (by decide)

end Flue

open Place Engine.Aurora Engine.Kiln

theorem makeFore [Request] [Design] [Forecast] [Block]
    [E.Size] [Socket] [Charter] [Touch.Battery] [FrameTheory] [G.Head.Flute]
    [Elastic.Symbol.Boards] [Elastic.Symbol.Quill] [Elastic.Symbol.Wicket] [Elastic.Ingot]
    [Geo.Camera] [G.Bank] [Calder] [World] [KettleTheory] [TourTheory] [Archery] [KilnLaw]
    [VentTheory] [Axis.Theory] [ArcTheory] [Wire] [BoilerTheory] [FourierTheory] [HullTheory]
    [GenericTheory] [IntegrationTheory] [ButterflyTheory] [ClockTheory] : Fore where
  dawn ho := (Flue.scene ho).window.dawn (Flue.calibrate (KilnLaw.dawn ho) (KilnLaw.dew ho))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Pre.makeFore

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
