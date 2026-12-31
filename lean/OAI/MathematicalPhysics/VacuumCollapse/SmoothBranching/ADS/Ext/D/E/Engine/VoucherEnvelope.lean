module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase.Corridor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Securities
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Spectacle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths

/-!
# Packing a calibrated office

ADS dann; F D.

Single era construction with the transition, elementary annular
and pure pulse sectors assembled on one phase grid and aperture.
In particular we use particular geometries sector-by-sector to
help assemble a joint optical beacon, not just three local solvers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section

open ZoomCalc Place Aurora G

namespace Binding
open Lookup

variable [Request] [Design] [Forecast] [Zoom] {i : Issue} {z : Slip} {r : Oracle}
  {j : Jar (roll i)}

theorem width {b : Book} (hf : 0 < b.f) {j : Jar b} {s : Show j}
    (hs : s.Valid) : 0.9 * b.band ≤ s.x := by
  obtain ⟨_, t⟩ := hs.timed
  rw [t.x]
  refine le_trans ?_ ((dayX_strict hf).monotone t.age.range.1)
  eprice []

theorem order (L : Campaign.Legacy i z r) :
    label i ≤ r.w ∧ 2.15 * Mic.depth i ≤ r.w ∧ Mic.width i ≤ r.w := by
  rw [L.width]
  refine ⟨?_, ?_, ?_⟩ <;> eprice [i.y.pos]

/-! ## Dock union -/

variable [Size] [Socket] [Head.Flute] [ArcTheory]
  {e p d : Dock (Loft (roll i))}

theorem armed (ha : (roll i).Aperture) (h : Proscenium e) : Dock.Armed i j.eChi e where
  safe := h.safe
  background hg := by
    refine ⟨⟨_, hg.width⟩, hg.symm, hg.negative, ?_⟩
    intro k _ w hw Λ hΛ
    rw [h.lambda] at hΛ
    rcases hΛ with rfl
    exact h.fits k w _ hw (hg.trust ha)
  license := by
    obtain ⟨_, _, solid⟩ := h.solid
    exact ⟨_, {
      lambda := h.lambda
      weight := h.weight
      wide := fun _ wide k _ w hw => h.wide k w _ hw wide
      solid := fun _ wide step _ => solid _ wide (fun _ _ hs hx => step hx hs)
      clear := fun k hk w hw z hz hd => by
        simpa only [Clock.mode_zero, Pi.zero_apply] using h.clear k hk w hw z hz hd.1 }⟩

theorem couple [GraftTheory] [ClockTheory]
    (hi : i.Credible) (ha : (roll i).Aperture) (h : Proscenium e)
    (hp : Weather.Ice j.a p) (a : (i.alter j.eChi).Armor i.ann) :
    ∃ d, Dock.Armed i j.eChi d ∧ d.Coupled (i.alter j.eChi).dock e p :=
  have G := Dock.Armed.transition hi j a
  have E := armed (j := j) ha h
  have P := Dock.Armed.pure (e := j.eChi) ha hp
  have C := Dock.coupled G.safe E.safe P.safe h.lambda hp.lambda
    (fun _ => Dock.sepG) h.eh_only (fun _ => Dock.sepPure hp)
  ⟨_, G.pair (E.pair P C.inner) C.outer, C⟩

/-! ## Optical calibration -/

open Microwave.Cavity G.Mic
variable {v : Vignette j}

theorem lenient [RawTheory] (L : Campaign.Legacy i z r)
    {Γ} (o : Oven i (i.alter j.eChi) j.a i.haze v.lightbox Γ r.w)
    {b} (h : Done i (i.alter j.eChi) j.a i.haze v.lightbox Γ r.w b) :
    Lenient i r b where
  per := h.lifts
  readies := by
    intro Ω w ε ha hw _ he a g hg
    obtain ⟨_, sw, mw⟩ := order L
    refine h.ready o.haze ?_ (fun _ hz _ => ha _ hz.1)
      (fun _ hz _ hy => ha _ hz (disc_anti (sw.trans hw) hy)) (mw.trans hw) hw he
    intro k X hx
    have cl : close i 10 X := hx.elim
      (fun hk => (o.fresh.focus hk).close) (Oven.close_lit o.credible)
    exact o.haze.toLight.aligned rfl cl
      ((forecasts L o.credible hg).shift (Broadcast.halo_iff.mpr cl) j.eChi)

variable [Geo.Camera] [Pen.Press] [G.Heads]

omit [Socket] in
theorem fresh (L : Campaign.Legacy i z r) (hi : i.Credible)
    (a : (i.alter j.eChi).Package i.ann) :
    (Glocal (i.alter j.eChi)).Legal i r.w := by
  refine (Glocal.legal hi rfl rfl a.issued (fun _ hx => hx.1)
    (fun _ _ _ => a.pad _)).mono ?_
  rw [L.width]
  change i.y.f * (db i.menu * c 11.9) ≤ _
  eprice [i.y.pos]

theorem oven (L : Campaign.Legacy i z r) (hi : i.Credible)
    (a : (i.alter j.eChi).Package i.ann)
    (w : Weather.Law j.a) (f : v.Focus) (hh : i.haze.Ready i)
    (h : Dock.Armed i j.eChi d) (c : d.Coupled (i.alter j.eChi).dock e p) :
    Oven i (i.alter j.eChi) j.a i.haze v.lightbox d.plan.range r.w where
  credible := hi
  haze := hh
  fresh := fresh L hi a
  compass := w.compass
  tempo := w.tempo _ f.exposure
  grid he _ := he
  vue _ _ := f.exposure.view _ _
  rotate := by
    intro φ X e haz _ _ hv _
    refine (f.rotate φ haz hv).2.trans ?_
    cases φ.star
    · rfl
    · exact Matrix.mulVec_neg _ _
  weight := h.weight.mono (order L).1
  has hk := (c.has.mpr (.inl hk)).2

/-! ## The rig -/

variable [RawTheory] [GraftTheory] [ClockTheory] [ElemTheory]

theorem equip (L : Campaign.Legacy i z r) (hi : i.Credible)
    (a : (i.alter j.eChi).Package i.ann)
    (w : Weather.Law j.a) (hp : Weather.Ice j.a p) (hh : i.haze.Ready i)
    {seed} (h : Authentic j v seed e) :
    ∃ q, Backing i z j.eChi q ∧ q.oracle = r ∧
      q.dock.Coupled (i.alter j.eChi).dock e p ∧
      Done i (i.alter j.eChi) j.a i.haze v.lightbox q.dock.plan.range r.w q.beacon := by
  obtain ⟨d, hd, c⟩ := couple hi h.lens.geometry.aperture h.proscenium hp a.toArmor
  have o := oven L hi a w h.focus hh hd c
  obtain ⟨_, hb⟩ := o.cook
  obtain ⟨_, H, rfl, rfl, rfl⟩ :=
    Backing.take hi L hd (lenient L o hb) hh.toLight.gain_pos
  exact ⟨_, H, rfl, c, hb⟩

/-! ## Joint calibration -/

open Elastic Elastic.Symbol
variable [Touch.Battery] [FrameTheory] [Boards] [Quill] [Wicket] [Ingot] [G.Bank]
  [G.Calendar] [G.Shell] [ShowtimeTheory] [AuroraTheory] [AuroraWeatherTheory]

theorem package (H : Guide i z r j) (hh : i.haze.Ready i)
    {A} (b : Broadcast i r i.haze A) :
    ∃ o, Office.Package i z o ∧ o.oracle = r := by
  have a : (i.alter j.eChi).Package i.ann := H.credible.suite.piece _ H.usage
  have w := H.dawn.law
  obtain ⟨p, hp⟩ := w.ice
  obtain ⟨v, seed, e, h⟩ := H.aurora
  obtain ⟨q, back, rfl, c, done⟩ := equip H.legacy H.credible a w hp hh h

  have se : e.Silent := fun _ _ => congrFun h.proscenium.wall _
  have sp : p.Silent := fun _ _ => congrFun hp.wall _
  have cut : q.beacon.χ = i.haze.χ := by
    obtain ⟨_, _, eq⟩ := done
    rw [eq]; rfl
  have pos : 0 < (roll i).f := by change 0 < i.y.f; eprice [i.y.pos]

  let o : Office (roll i) := {
    toJar := j
    rig := q
    vignette := v
    seed := seed
    climate := fun τ => τ.scopes i
    good := fun s τ => (s.wharf i τ).Good
    ether := A
    baton := i.baton j.eChi
    ehDock := e
    pureDock := p }
  exact ⟨o, {
    toBacking := back
    toWireless := (show Wireless i q.oracle q.beacon.χ A from cut.symm ▸ b.toWireless)
    usage := H.usage
    festival := H.credible.reel
    climate := fun _ => rfl
    good := fun _ _ => rfl
    baton := rfl
    wharf := H.wharf
    valid_wharf := fun hs => H.wharf _ hs.sound (width pos hs) _
    armor := a.toArmor
    coupled := c
    beacon_clear := done.clear _ b.cutoff b.factor (fun _ hc _ _ _ hz cl => b.arc hz cl _ hc _)
    held := fun hk hb => (c.wall a.issued se sp hk hb).1
    wall := fun hk _ hw _ hz hb => (c.wall a.issued se sp hk hb).2 _ hw _ hz
    guide := H
    authentic := h
    dawn := H.dawn
    ice := hp
    haze := hh
    broadcast := b
    done := done }, rfl⟩

end Binding

theorem setting [Request] [Design] [Forecast] [Zoom] [Touch.Battery] [ArcTheory] [Iris]
    {i z r} (H : Prerequisites i z r) : Broadcast.Setting i i.haze where
  credible := H.credible
  haze := Iris.ready H.credible
  price := H.price
  chart hu := hu.1.cart H.credible
  perturb hu := hu.perturb H.credible (by
    simp only [Slip.nextDialPrices, Dial.fees, Bool.false_eq_true, ↓reduceIte]
    eprice [i.y.pos])

open Elastic Elastic.Symbol
variable [Request] [Design] [Forecast] [Touch.Battery]
  [FrameTheory] [Head.Flute] [Boards] [Quill] [Wicket] [Ingot]
  [Size] [Socket] [Geo.Camera] [G.Bank] [Charter] [Calder]
  [RawTheory] [ArcTheory] [ElemTheory] [ClockTheory]
  [TransferTheory] [FilterTheory] [Geo.StaffTheory]
  [Pen.Press] [G.Heads] [G.Calendar] [G.Shell] [G.Iris]
  [ShowtimeTheory] [AuroraTheory] [AuroraWeatherTheory] [GraftTheory] [Nominee]

public theorem buildBinder : Binder where
  guide h := h.package.guide
  get H := by
    obtain ⟨_, guide⟩ := H.guide
    have s := setting H
    obtain ⟨_, b⟩ := s.broadcast H.legacy
    obtain ⟨_, p, e⟩ := Binding.package guide s.haze b
    exact ⟨_, Calder.seal p, e⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.buildBinder

end

/-!
## Insuring the seeds

ADS dann; F D.

We combine solvency and weather checks, admitting transition markers
and actual axial-era launches. In particular the full spectra need not
be bounded by hand a second time; in a lit Solve, even grammar checks
without phase support already give good oscillatory parts. For stamping,
the G-only spectrum and the quiet tests then locate the retained waves.
-/

open ZoomCalc Aurora Place Lookup

/-! ## Stamp algebra -/

namespace Paperwork

variable [Zoom]

section

variable {i : Type} [Finite i] {h : Hearth i} {a}
    (hh : h.space.Full a)
include hh

theorem nilwave : h.Wave 0 :=
  ⟨fun _ _ => hh.stable.zero, fun _ => Clock.mean_zero, fun _ => .zero⟩

variable {x y : Air → MP i}

theorem awave (hx : h.Wave x) (hy : h.Wave y) : h.Wave (x + y) where
  has j k := hh.stable.add (f := fun _ z => x z.1 z.2 j k) (g := fun _ z => y z.1 z.2 j k)
    (hx.has j k) (hy.has j k)
  mean t := by rw [Pi.add_apply, Clock.mean_add, hx.mean, hy.mean, add_zero]
  sliced t := by
    simpa only [zero_sub, Pi.add_apply, sub_neg_eq_add] using
      (hx.sliced t).sub (Axis.Plan.Sliced.zero.sub (hy.sliced t))

theorem swave [Axis.Theory] (hx : h.Wave x) (c : KC) : h.Wave (c • x) where
  has j k := hh.stable.smul (f := fun _ z => x z.1 z.2 j k) c (hx.has j k)
  mean t := by
    funext z
    have e := Clock.mean_map (fun _ => c • (LinearMap.id : KM →ₗ[K] KM)) (x t) z
    rw [hx.mean, Pi.zero_apply, map_zero] at e
    exact e
  sliced t := Axis.Theory.sliced_smul (hx.sliced t) c

end

open Office
open Rotate (AdditiveMatch)

variable [Request] [Design] [Forecast] [Size] [Socket]

structure Algebra {b : Book} (o : Office b) (τ : Season) : Prop where
  full : (o.idle τ).space.Full o.oracle.w
  linear : IsLinearMap KC (o.rig.dock.buzz .wall).play
  clear_zero : o.Clear 0

namespace Algebra

variable {b : Book} {o : Office b} {τ : Season} (A : Algebra o τ)
include A

variable {x y : Seed b}

theorem stamp_zero : o.Stamp τ 0 where
  wave := nilwave A.full
  spectrum _ h := (h (congrFun Clock.mode_zero _)).elim
  buzz _ := A.linear.map_zero
  clear := A.clear_zero
  spot h := (h rfl).elim

theorem mark_zero : o.Mark τ 0 :=
  ⟨A.stamp_zero, Price.zero, fun _ _ _ _ _ => star_zero _,
    fun _ _ _ _ => by simp only [Pi.zero_apply]; exact AdditiveMatch.zero⟩

theorem stamp_add (hx : o.Stamp τ x) (hy : o.Stamp τ y) : o.Stamp τ (x + y) where
  wave := awave A.full hx.wave hy.wave
  spectrum {a k} hk h := by
    by_cases e : Clock.mode (x a) k = 0
    · rw [Pi.add_apply, Clock.mode_add, Pi.add_apply, e, zero_add] at h
      exact hy.spectrum hk h
    exact hx.spectrum hk e
  buzz a := by rw [Pi.add_apply, A.linear.map_add, hx.buzz, hy.buzz]
  clear := hx.clear.add hy.clear
  spot {a θ X} h := by
    by_cases e : x a (θ, X) = 0
    · rw [Pi.add_apply, Pi.add_apply, e, zero_add] at h
      exact hy.spot h
    exact hx.spot e

theorem mark_add (hx : o.Mark τ x) (hy : o.Mark τ y) : o.Mark τ (x + y) where
  toStamp := A.stamp_add hx.toStamp hy.toStamp
  price := hx.price.add hy.price
  real := by intros; simp [hx.real, hy.real]
  moving := fun _ _ _ h => AdditiveMatch.add (hx.moving h) (hy.moving h)

theorem asset_add (hx : o.Asset τ x) (hy : o.Asset τ y) : o.Asset τ (x + y) where
  wave := awave A.full hx.wave hy.wave
  price := hx.price.add hy.price
  real := by intros; simp [hx.real, hy.real]
  moving := fun _ _ _ h => AdditiveMatch.add (hx.moving h) (hy.moving h)
  clear := hx.clear.add hy.clear

variable [Axis.Theory]

theorem stamp_smul (hx : o.Stamp τ x) (c : KC) : o.Stamp τ (c • x) where
  wave := swave A.full hx.wave c
  spectrum {a k} hk h := hx.spectrum hk (fun e => h (by
    rw [Pi.smul_apply, Clock.mode_smul, Pi.smul_apply, e, smul_zero]))
  buzz a := by rw [Pi.smul_apply, A.linear.map_smul, hx.buzz]
  clear := hx.clear.smul c
  spot {a θ X} h := hx.spot (fun e => h (by rw [Pi.smul_apply, Pi.smul_apply, e, smul_zero]))

theorem mark_neg (hx : o.Mark τ x) : o.Mark τ (-x) where
  toStamp := by simpa only [neg_one_smul] using A.stamp_smul hx.toStamp (-1)
  price := hx.price.neg
  real := by intros; simp [hx.real]
  moving := fun _ _ _ h => AdditiveMatch.neg (hx.moving h)

end Algebra

section
variable [Axis.Theory] {b : Book} {o : Office b}

theorem basic {τ} {f : Furnace _} {l y} (hl : (o.idle τ).Lit f l) (hy : (o.idle τ).Wave y) (a) :
    o.plan.Basic (y a) := by
  have h := hl.fine hy.has a
  rw [Clock.osc_of_mean_zero (hy.mean a)] at h
  exact h.fineM_basic

theorem invariant [ClockTheory] {f : Furnace _} {l y}
    (hl : (o.idle .warm).Lit f l) (hs : o.rig.dock.Safe) (hy : o.Identity y) :
    ∀ u (t : K) a θ x, y a (θ + Pi.single (G.dial b.page (.inl u)) t, x) = y a (θ, x) := by
  intro u t a θ x
  rw [← Clock.paint_mode (basic hl hy.wave a).toBand hs.calibrated.bounded]
  simp only [Clock.paint, synthZ_apply]
  apply integralZ_congr'
  intro k hk
  by_cases h : Clock.mode (y a) k = 0
  · simp only [h, Pi.zero_apply, smul_zero]
  have g := (hy.spectrum hk h).2
  have e : k (G.dial b.page (.inl u)) = 0 := by
    rw [← enc_decode k, enc_left, g,
      ← enc_left (e := 0) (η := 0), enc_zero]
    rfl
  have p : pairZ k (Pi.single (G.dial b.page (.inl u)) t) = 0 := by
    rw [pairZ_pi]
    apply Finset.sum_eq_zero
    intro i _
    rw [pairZ_k]
    by_cases s : i = G.dial b.page (.inl u)
    · rw [s, e, zero_mul]
    rw [Pi.single_eq_of_ne s, mul_zero]
  rw [waveZ, waveZ, pairZ_add_right, p, add_zero]

end

section

variable {i : G.Issue} {o : Office (roll i)} {z : Slip}
  (w : Temperate i o)

theorem asset {τ : Season} {y} (h : o.Mark τ y) : o.Asset τ y :=
  ⟨h.wave, h.price.mono (by
    change i.y.f * i.y.page.v 233.47 ≤ i.y.f * i.y.page.v 233.74
    eprice [i.y.pos]), h.moving, h.real, h.clear⟩

include w

variable {τ τ' : Season}

theorem wider (h : τ.Valid) (h' : τ'.Valid) (e : τ.Widens τ') {y}
    (hy : (o.idle τ).Wave y) : (o.idle τ').Wave y :=
  ⟨fun _ _ => w.widens h h' e _ (hy.has ..), hy.mean, hy.sliced⟩

theorem wider_stamp (h : τ.Valid) (h' : τ'.Valid) (e : τ.Widens τ') {y}
    (hy : o.Stamp τ y) : o.Stamp τ' y :=
  { hy with wave := wider w h h' e hy.wave }

theorem wider_mark (h : τ.Valid) (h' : τ'.Valid) (e : τ.Widens τ') {y}
    (hy : o.Mark τ y) : o.Mark τ' y :=
  { hy with toStamp := wider_stamp w h h' e hy.toStamp }

theorem identity (h : τ.Valid) {y} (hy : o.Identity y) : o.Asset τ y :=
  ⟨wider w (τ := .warm) trivial h (by cases τ <;> trivial) hy.wave,
    hy.price, hy.moving, hy.real, hy.clear⟩

variable (L : Register.Ledger i z o.oracle)
include L

theorem enters (h : τ.Valid) {g} :
    o.Enters τ g ↔ (o.idle τ).Accepts (o.rig.furnace .full) .full g := by
  rw [Hearth.Accepts, w.soft_idle τ h, ← L.width]
  exact ⟨fun h => ⟨⟨h.width, h.test⟩, h.ready⟩, fun h => ⟨h.2, h.1.1, h.1.2⟩⟩

theorem paid (h : τ.Valid) {g y} (hg : o.Enters τ g) (hy : o.Asset τ y) :
    (o.idle τ).Paid (o.rig.furnace .full) .full (g, y) :=
  ⟨(enters w L h).mp hg, hy.wave, hy.price.mono (le_trans (by
    change o.oracle.floor .full + o.oracle.w ≤ Register.run i + o.oracle.w
    linarith only [L.valid.floor_le .full, L.base_ok, L.valid.pos]) L.step)⟩

theorem vault [ClockTheory] [Axis.Theory]
    (safe : o.rig.dock.Safe)
    (clear : o.Clear 0)
    (strip : ∀ {τ : Season}, τ.Valid → ∀ ⦃x⦄, o.Stamp τ x →
      ∀ ⦃a θ X⦄, x a (θ, X) ≠ 0 → X ∈ i.area)
    (baton : o.Mark .warm o.baton) :
    Vault i o := by
  have a {τ : Season} (h : τ.Valid) : Algebra o τ :=
    ⟨(w.idle_lit h .full .full).full, Axis.Kernel.play_linear (safe.buzz _).linear, clear⟩
  exact {
    toTemperate := w
    enters_iff := enters w L
    stamp_zero h := (a h).stamp_zero
    stamp_add h _ _ := (a h).stamp_add
    stamp_smul h _ := (a h).stamp_smul

    stamp_mono := wider_stamp w
    strip := strip
    invariant := invariant (w.idle_lit (τ := .warm) trivial .full .full) safe
    mark_baton := baton
    mark_zero h := (a h).mark_zero
    mark_add h _ _ := (a h).mark_add
    mark_neg h _ := (a h).mark_neg
    mark_mono := wider_mark w
    identity := identity w
    asset {τ} h _ _ hy hx := (a h).asset_add
      ((a h).asset_add (identity w h hy)
        (asset (wider_mark w (τ := .warm) trivial h (by cases τ <;> trivial) baton)))
      (asset hx)
    paid := paid w L
  }
end
end Paperwork

/-! ## Admitting transition markers -/

namespace Paperwork

open Office G G.Lyre

variable [Zoom] [Request] [Design] [Forecast] [Size]
  [Socket] [Head.Flute] [Geo.Camera] [Bank]
  {i : Issue} {o : Office (roll i)} {τ : Season} {z : Slip}

abbrev bay (i : Issue) (o : Office (roll i)) (τ : Season) : Wharf i :=
  (Age.idle.showing o.toJar).wharf i τ

structure Press (i : Issue) (z : Slip) (o : Office (roll i)) : Prop extends
    WellRigged i z o, Temperate i o where
  admits (τ : Season) : τ.Valid → ∀ ⦃y⦄, (bay i o τ).Good y → (o.idle τ).space y

def Growing (i : Issue) (o : Office (roll i)) (τ : Season) (y : Seed (roll i)) : Prop :=
  ∀ j k, (bay i o τ).Good (fun z => y z.1 z.2 j k)

def Hush (i : Issue) (o : Office (roll i)) (τ : Season) (y : Seed (roll i)) : Prop :=
  (bay i o τ).yard.Quiet (fun z => y z.2.1 (z.1, z.2.2))

namespace Press

variable (p : Press i z o) {y : Seed (roll i)}
include p

theorem valid (ht : τ.Valid) : (bay i o τ).Valid := p.valid_wharf p.idle_valid ht

theorem run {k} (hk : o.plan.Has k) (he : eh k = 0) (hc : chi k = 0) :
    o.rig.dock.Runs (i.alter o.eChi).dock k :=
  p.coupled.runsG he fun g => p.sound.safe.dc (by
    have h : k = 0 := by rw [← enc_decode k, he, hc, g, enc_zero]
    rw [h] at hk
    exact hk.2)

theorem area [ClockTheory] (hy : ∀ a, o.plan.Basic (y a))
    (hs : ∀ {a k}, CartInt k → Clock.mode (y a) k ≠ 0 → eh k = 0 ∧ chi k = 0)
    {a θ X} (h : y a (θ, X) ≠ 0) : X ∈ i.area := by
  by_contra ne
  apply h
  rw [← Clock.paint_mode (hy a).toBand p.sound.safe.calibrated.bounded]
  simp only [Clock.paint, synthZ_apply]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  intro k hk
  have : Clock.mode (y a) k X = 0 := by
    by_contra hm
    obtain ⟨he, hc⟩ := hs hk (fun e => hm (congrFun e _))
    have m : k ∈ o.plan.here X := by
      by_contra m
      exact hm ((hy a).away hk m)
    have r := p.run m.1 he hc
    have l : (i.alter o.eChi).Legal k := (r.has.mp m.1).2
    exact ne (l.site (show X ∈ (i.alter o.eChi).dock.plan.face k by rw [← r.face]; exact m.2)).1.1
  rw [this, smul_zero]

variable [Axis.Theory]

theorem strip [ClockTheory] (ht : τ.Valid) (hy : o.Stamp τ y) :
    ∀ ⦃a θ X⦄, y a (θ, X) ≠ 0 → X ∈ i.area :=
  fun _ _ _ => p.area (basic (p.idle_lit ht .full .full) hy.wave) hy.spectrum

theorem stamp [ClockTheory] [GraftTheory] [ArcTheory] [Bridge] (ht : τ.Valid)
    (hy : Growing i o τ y) (hq : Hush i o τ y) : o.Stamp τ y := by
  have has : (o.idle τ).Has y := fun _ _ => p.admits τ ht (hy ..)
  have mean (a) : Clock.mean (y a) = 0 := by
    rw [← Clock.mode_DC]
    exact funext (hq.zero a)
  have bas (a) : o.plan.Basic (y a) := by
    have h := (p.idle_lit ht .full .full).fine has a
    rw [Clock.osc_of_mean_zero (mean a)] at h
    exact h.fineM_basic
  have spe {a k} (hk : CartInt k) (hm : Clock.mode (y a) k ≠ 0) :
      eh k = 0 ∧ chi k = 0 := by
    by_contra n
    apply hm
    funext x
    apply Matrix.ext
    intro j l
    rw [Clock.mode_entry]
    by_contra h
    apply n
    have u := ((p.valid ht).certified.grows (hy j l)).has k hk a x h
    exact ⟨by unfold eh; simp only [u.extras]; exact eh_zero, u.extras none⟩
  have bz {a k} (hk : CartInt k) :
      (i.alter o.eChi).kit.buzz k (Clock.mode (y a) k) = Clock.mode (y a) k :=
    hq.buzz k hk a
  have r {a k} (hk : o.plan.Has k) (hm : Clock.mode (y a) k ≠ 0) :=
    p.run hk (spe hk.1 hm).1 (spe hk.1 hm).2
  refine ⟨⟨has, mean, ?_⟩, spe, ?_, ?_, ?_⟩
  · intro a k hk w hw
    by_cases h : Clock.mode (y a) k = 0
    · rw [h]
      exact .zero
    have g := r hk h
    exact p.armor.issued.sliced (fun _ hk => bz hk.1)
      _ (g.has.mp hk) _ (g.windows ▸ hw)
  · intro a
    have g := p.sound.safe.basic_buzz .wall (bas a)
    refine Clock.ext_mode g.lifts g.periodic (bas a).lifts (bas a).periodic ?_
    intro k hk
    rw [p.sound.safe.mode_buzz .wall (bas a) hk]
    by_cases h : Clock.mode (y a) k = 0
    · rw [h, (p.sound.safe.buzz _).linear k hk |>.map_zero]
    have hl : o.plan.Has k := ⟨hk, Classical.byContradiction fun e => h ((bas a).spectrum k hk e)⟩
    rw [(r hl h).buzz]
    exact bz hk
  · intro a k hk w hw z hz hd
    by_cases h : Clock.mode (y a) k = 0
    · rw [h]
      exact p.equipped.clear _ hk _ hw _ hz hd
    have g := r hk h
    have e : w = (i.alter o.eChi).window k :=
      show w ∈ (i.alter o.eChi).dock.plan.windows k from g.windows ▸ hw
    subst w
    exact p.armor.issued.clear_here (g.has.mp hk) hz
      (hq.idle _ hk.1 a _ (taper (p.valid ht).credible hd))
  · intro a θ X h
    exact (p.area bas spe h).1.mono (mon_pos _).le (by norm_num)

end Press
end Paperwork

/-!
## Optical width

We show a width package for the optical part of the solve. Specifically,
one can ask to probe components with no clocks, e.g. the output J.

Here is the key step. For such components, there are no labels and we can
use scalar means, hence scalar weather (width of inactive test subjects).
Apply the tensor-extraction operation, take an arc through the port,
and approximate there. Carry out the arc test on atoms and use stability;
then arc-test the component itself by approximation.
-/

namespace HueLayer

variable [Zoom] {i : Type} [Finite i]
  {Ω : Avg.Port} {A : Ether} {P : Space (Site i)} {j : Air → OH}

abbrev IR (Ω : Avg.Port) (A : Ether) (P : Space (Site i)) (j : Air → OH) : Prop :=
  Tint Ω A P (fun z => j z.1 z.2.2)

abbrev uncur (j : Air → OH) := Function.uncurry j

variable [HullTheory] [IntegrationTheory]
abbrev Site' := Air × K4 × K4

def extract (f : Unit → View i → KC) (_ : Unit) (z : Site') : KC :=
  Clock.mean (fun s => f () (z.1, s)) z.2

lemma norm : Hull.IsNormal (extract (i := i)) :=
  (Hull.normal_pull id
    (u := fun _ (w : Site' × Clock i) => ((w.1.1, w.2, w.1.2) : View i))
    (fun _ => (.pair (.fst (.fst .id)) (.pair (.snd .id) (.snd (.fst .id)))))).then
    (Hull.normal_integral unitZ)

lemma along [GenericAPI.BoundTheory] (hj : IR Ω A P j)
    {q : K → Site'} (path : Arc q) (in₁ : ∀ t ∈ delta, (q t).2 ∈ Ω)
    (angle : ∀ c, A c → Arc (fun t => c (q t).1 (q t).2))
    (soft : ∀ f, P f → Arc (fun t => Clock.mean (fun s => f ((q t).1, s)) (q t).2.1)) :
    Arc (fun t => j (q t).1 (q t).2) := by
  refine arc_of_approx fun r hr p => ?_
  obtain ⟨g, hg, hp⟩ := Lucid.Shade.approx hj p
  refine ⟨_, (hg.mapElim (Hull.stable_arc () path) norm ?_).2, ?_⟩
  · rintro g ⟨c, f, hc, hf, e⟩ h
    refine ⟨norm.good h, ((angle c hc).mul (soft f hf)).congr fun t _ => ?_⟩
    rw [extract, e]
    exact (Clock.mean_map (fun _ => LinearMap.mulLeft K (c (q t).1 (q t).2))
      (fun s => f ((q t).1, s)) (q t).2.1).symm
  · intro t ht
    have s := in₁ t (ht.high hr)
    unfold extract
    rw [← Clock.mean_inert (i := i) (j (q t).1), ← Pi.sub_apply, ← Clock.mean_sub]
    exact (price_integralZ_finite (p := 0) (q := p) (by rw [unitZ_mass]; exact Price.one)
      ((LiftsOn.const (j (q t).1 (q t).2)).sub
        ((LiftsOn.pair (.const (q t).1) (.pair .id (.const (q t).2))).post (hg.lifts ())))
      (fun θ _ => hp () (x := ((q t).1, θ, (q t).2)) s)).mono (zero_add _).ge

omit [IntegrationTheory] in
lemma lift (hj : IR Ω A P j) :
    LiftsOn (uncur j) (Set.univ ×ˢ Ω) := by
  refine LiftsOn.limit fun p => ?_
  obtain ⟨g, hg, hp⟩ := Lucid.Shade.approx hj p
  exact ⟨_, (LiftsOn.pair (.fst .id) (.pair (.const (0 : Clock i)) (.snd .id))).post (hg.lifts ()),
    fun z hz => by rw [← neg_sub]; exact (hp () (x := (z.1, 0, z.2)) hz.2).neg⟩

omit [Finite i] [IntegrationTheory] [HullTheory] in
lemma bound (hj : IR Ω A P j) :
    ∃ p, Raw.PriceOn (Set.univ ×ˢ Ω) p (uncur j) := by
  obtain ⟨p, hp⟩ := Lucid.Shade.bound hj
  exact ⟨_, fun z hz => hp () (x := (z.1, 0, z.2)) hz.2⟩

open T.Glide

section Weather

variable [GenericAPI.BoundTheory]
  {b : Ann K} {cc : Set G.Wx.Scope}

def mean (f : Site i → KC) (a : Air) (x : K4) : KC := Clock.mean (fun s => f (a, s)) x

def Warm (b : Ann K) (cc : Set G.Wx.Scope) (P : Space (Site i)) (w : ℝ) : Prop :=
  ∀ f, P f → G.Wx.Test b cc (mean f) ∧ UniformZ w (Function.uncurry (mean f))

variable {w : ℝ}

lemma hol (warm : Warm b cc P w)
    (wide : Avg.Wide w Ω)
    (angle : ∀ c, A c → ∀ z : Site', z.2 ∈ Ω → Hol (uncur c) (disc w z))
    (hj : IR Ω A P j) :
    ∀ z : Site', z.2 ∈ Ω → Hol (uncur j) (disc w z) := by
  intro z hz q hq hd
  apply along hj hq _ (fun c hc => angle c hc z hz hq hd)
  · intro f hf
    change Arc (fun t => Function.uncurry (mean f) ((q t).1, (q t).2.1))
    exact (warm f hf).2.hol (z.1, z.2.1) (hq.fst.pair hq.snd.fst) (fun _ ht =>
      (hd ht).fst.pair (hd ht).snd.fst)
  · intro t ht
    exact wide _ hz (hd ht).snd

lemma axis [ArcTheory] (warm : Warm b cc P w) (hj : IR Ω A P j)
    {u p : K4} (hz : (b.pocketChart u, p) ∈ Ω)
    {s : G.Wx.Scope} (hs : s ∈ cc) (ax : s.axial) (hu : u ∈ s.zone)
    (angle : ∀ c, A c → ∀ a a', c a (b.pocketChart u, p) = c a' (b.pocketChart u, p))
    (t v z z' : K) :
    j ![t, z, v] (b.pocketChart u, p) = j ![t, z', v] (b.pocketChart u, p) := by
  have h : G.Wx.Test b {s} (fun a _ => j a (b.pocketChart u, p)) := by
    rintro _ rfl a x hx
    exact along hj (hx.fair.arc.pair (.const _)) (fun _ _ => hz)
      (fun c hc => (Arc.const _).congr fun _ _ => angle c hc 0 _)
      (fun f hf => (warm f hf).1 hs (hx.fair.probe_const hu))
  obtain ⟨_, hb⟩ := bound hj
  exact h.axis rfl ax hu t v (fun v' => hb (x := (![t, v', v], _)) ⟨trivial, hz⟩) z z'

end Weather

omit [HullTheory] [IntegrationTheory] in
lemma warm {b : Ann K} {cc : Set G.Wx.Scope} {r : Rig i} {l : Load} {w : ℝ}
    (room : r.Room l A P)
    (soft : ∀ f, P (fun z => f z.1 z.2.2) →
      G.Wx.Test b cc f ∧ UniformZ w (Function.uncurry f)) :
    Warm b cc P w :=
  fun f hf => soft (mean f) (room.mean hf)

end HueLayer

namespace HueLayer

open G Engine.Office G.Office

variable [Request] [Design] [Forecast] [Zoom] [Size]
  [Socket] [Head.Flute] [Geo.Camera] [Bank]
  {i : Issue} {z : Slip} {o : Office (roll i)}
  (p : WellRigged i z o) {s : Show o.toJar} {τ : Season}

variable [Fares] [G.Calendar]
include p

theorem plan (hs : s.Valid) (ht : τ.Valid) {t} (hm : t ∈ o.scopes s τ) :
    Wx.Plan i.y i.ann t := by
  have f := p.festival.stage.outfit.fly
  have d := (p.valid_wharf hs ht).day
  unfold Office.scopes at hm
  split at hm
  · rw [p.climate] at hm
    cases τ with
    | warm => exact f.climate.plan_warm hm
    | active _ => exact (f.ladder ht).plan hm
  · obtain rfl := Set.mem_singleton_iff.mp hm
    exact f.climate.day_plan d

variable [HullTheory] [IntegrationTheory] [GenericAPI.BoundTheory] [ArcTheory]

theorem outlook (hs : s.Valid) (ht : τ.Valid)
    (hw : Warm i.ann (o.scopes s τ) (o.space s τ) o.oracle.w)
    {r j} (hj : (o.house s τ).Nice (o.rig.furnace r) (fun a => inert (j a))) :
    Outlook i o s τ j := by
  change IR o.oracle.Ω o.ether (o.space s τ) j at hj
  refine ⟨lift hj, (fun a z => hol hw p.sound.valid.wide
    (fun _ hc x => p.hol hc x.1 x.2) hj (a, z)), ?_, ?_⟩
  · rintro hi rfl ⟨x, P⟩ hm hx
    change i.ann.level x ∈ Wx.field i.y at hx
    have c := (p.valid_wharf hs ht).credible
    have halo : Campaign.halo i x :=
      Fuzzy.trans_right hx (by gcongr; exact Broadcast.diam_pos.le; norm_num)
    obtain ⟨u, hu, rfl⟩ := Door.exists_pocket c.regular (halo_tube c halo)
    rw [Door.level_chart c.regular hu] at hx
    have m : Wx.warmScope i.y Set.univ (Wx.warmRate i.y (u 2)) ∈
        o.scopes s .warm := by
      rw [Office.scopes, ite_eq_left hi, p.climate]
      exact Wx.warmRate_mem ..
    exact fun t z z' v => axis hw hj hm m trivial ⟨⟨hx, trivial⟩, le_rfl⟩
      (fun _ hc => p.sky hc _ _ halo) t v z z'
  · intro s' a u P m hx hP hs'
    have g := plan p hs ht m
    have safe : Campaign.PoseSafe i.y u := ⟨g.pose hx, (hs' 0 zero_mem_delta).2.1⟩
    exact along hj (hx.fair.arc.pair (((g.visits hx.trip).arc).pair hP))
      (fun t ht => (p.scan_on (hs' t ht) _ ⟨mem_disc_self, mem_disc_self⟩).1)
      (fun _ hc => p.ether_poses hc safe hP hs' _)
      (fun f hf => (hw f hf).1 m hx)

end HueLayer

/-! ## Fitting the launches -/

namespace Fit

open Office G

variable [Zoom] [Request] [Design] [Forecast] [Size] [Socket]
  {i : Issue} {o : Office (roll i)}

omit [Socket] in
theorem idle_valid : (Age.idle.showing o.toJar).Valid :=
  (Age.idle_valid _).showing (by change 0 < i.y.f; eprice [i.y.pos]) _

theorem place (h : o.Hot) {τ : Season} (ht : τ.Valid) (l t) :
    o.rig.Place l o.ether (o.idle τ).space t :=
  h.place idle_valid ht (by intro _ e; cases e)

theorem soft_idle [RawTheory] (h : o.Hot) {τ : Season} (ht : τ.Valid) {g : Air → MF} :
    (o.idle τ).Met g ↔
      UniformZ o.wide (Function.uncurry g) ∧ Wx.Test i.ann (o.climate τ) g := by
  have k (j k) : ((o.idle τ).space (fun z => g z.1 z.2.2 j k)) ↔
      Wx.Test i.ann (o.climate τ) (fun a x => g a x j k) ∧
      UniformZ o.wide (fun z : Air × K4 => g z.1 z.2 j k) :=
    h.soft idle_valid ht (f := fun a x => g a x j k)
  rw [RawTheory.uniform_matrix]
  constructor
  · intro hg
    exact ⟨fun _ _ => ((k ..).mp (hg ..)).2, fun _ hm _ _ hp j l => ((k j l).mp (hg ..)).1 hm hp⟩
  · rintro ⟨u, w⟩ j l
    exact (k ..).mpr ⟨fun _ hm _ _ hp => w hm hp j l, u j l⟩

variable [Head.Flute] [Geo.Camera] [Bank]
  {z : Slip} (w : WellRigged i z o)
include w

theorem clear [Axis.Theory] (auth : Authentic o.toJar o.vignette o.seed o.ehDock)
    {s : Show o.toJar} {f} (hs : s.Valid) (hf : s.Contract f) : o.Clear (o.seed f) := by
  have h := auth.debut hs hf
  intro a k hk v hv x hx hd
  have b := (h.fine a).fineM_basic
  by_cases hu : o.ehDock.plan.Has k
  · have r := w.coupled.runsE (auth.proscenium.eh_only _ hu)
    exact h.clear _ _ hu _ (r.windows ▸ hv) _ hx hd.1
  rw [b.spectrum k hk.1 (fun hh => hu ⟨hk.1, hh⟩)]
  exact w.equipped.clear _ hk _ hv _ hx hd

open Paperwork

theorem press [Fares] [G.Calendar] [HullTheory] [IntegrationTheory] [GenericAPI.BoundTheory]
    [ArcTheory] [RawTheory] [VentTheory] (L : Register.Ledger i z o.oracle)
    (wd : o.wide = Campaign.width i.y) (h : o.Hot) :
    Press i z o where
  toWellRigged := w
  outlook hs ht _ _ :=
    HueLayer.outlook w hs ht (by
      rw [L.width, ← wd]
      exact HueLayer.warm (h.room hs ht (l := .full)) fun _ => (h.soft hs ht).mp)
  idle_valid := idle_valid
  idle_lit ht _ _ := w.sound.lit (place h ht ..)
  soft_idle _ ht _ := by rw [← wd]; exact soft_idle h ht
  widens := h.season_mono idle_valid
  admits τ ht _ hy := h.imports idle_valid ht rfl _ (by rw [w.good]; exact hy)

end Fit

/-! ## Chamber passage into erasure -/

namespace Fit

open Campaign Campaign.Erase Silo Ext.Stage Aurora.Stage Place

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
  [T.Glide.Early] [AlmanacTables] [Script]
  [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem dial : sequel.dial = manifest.y.nextDial := by
  let := Scenario.calendar
  have h := Calendar.sendsTo Calendar.today
  exact congrArg Dial.atPrices (Slip.dialPrices_step _ _ h.age_ne_zero h.page h.old h.x)

theorem wedge {U} (h : Wedge U) {x} (hx : x ∈ U) : annual.Developed x := by
  have lo := h.low hx
  have hi := h.high hx
  rw [dial] at lo hi
  refine ⟨lo, hi.trans_right ?_⟩
  unfold Dial.Hdiam
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ manifest.y.nextScale.W_pos.le
  have : 1 ≤ (c 42 : K) := by exact_mod_cast (show 1 ≤ c 42 from c_pos (by decide))
  linarith

variable [Cast] [Hand] [G.Head.Flute] [Corridor]
variable [Size] [Socket] [Radios] [Network] [G.Office] [Geo.Camera] [G.Bank]

theorem transit [VentTheory] [Axis.Theory] (e : Remit.Exchange manifest sequel embassy)
    (tour : embassy.Tour) : Transit where
  toExchange := e
  region h := ⟨(h.space (b := annual) rfl rfl).2, (h.space rfl rfl).1,
    fun hx => h.steps rfl rfl hx, h.solidGC _⟩
  skip h hi hs x hx :=
    have n := h.blank hi hs x hx
    ⟨fun a => n (a.mono (mon_pos _).le (by norm_num)),
     fun a => n (a.mono (mon_pos _).le (by norm_num))⟩
  shade h := ⟨h.cold, h.deep (b := annual) rfl rfl⟩
  wedge h :=
    let ⟨a,b⟩ := h.space (b := annual) rfl rfl
    ⟨b, a, fun _ => wedge h⟩
  real ht hp hg hy :=
    ((tour.solve_self e.sound (e.place ht) hp).real hg hy).y

end Fit

/-! ## Stamping the transition baton -/

open G

variable [Request] [Design] [Forecast] [Head.Flute] [Size]

namespace Paperwork
open Rotate

variable [Zoom] {i : Issue} {e : EChi}

theorem move_baton (w : i.Warranty (some e)) (hr : (roll i).Ready) :
    (roll i).Moving (i.baton e) := by
  intro a a' φ h θ θ' eq x _
  subst θ'
  obtain ⟨t, z, rfl, ht, hz⟩ := h.returns hr
  exact w.baton_shift (t := t) (z := z) ⟨ht, hz⟩ false θ x

theorem real_baton (w : i.Warranty (some e)) (a θ x j k) :
    star (i.baton e a (θ, x) j k) = i.baton e a (θ, x) j k := by
  have h : i.Returns 0 0 (a 0) (a 1) (a 0) (a 1) := by
    simp only [Issue.Returns, zero_add, sub_self, mul_zero, zero_div]
    exact ⟨.zero, .zero⟩
  have H := w.baton_shift (a := a) (a' := a) h true θ x
  rw [Iso.az_zero] at H
  change i.baton e a (θ, Map.real.iso.pos x) = Map.real.mat _ at H
  rw [Map.iso_real, Iso.pos_ident, Map.mat_real] at H
  exact congrArg (fun b : KM => b j k) H.symm

variable [Socket] [Geo.Camera] [Bank] [Quay] [Lawn] [Marker] [Bridge]
  [Axis.Theory] [ClockTheory] [GraftTheory] [ArcTheory]
  {z : Slip} {o : Office (roll i)}

theorem mark_baton (p : Press i z o) (hr : (roll i).Ready) :
    o.Mark .warm o.baton := by
  have h := p.valid (τ := .warm) trivial
  have g := h.baton_struck rfl
  have w := h.credible.warranty p.usage
  rw [p.baton]
  refine ⟨p.stamp trivial (h.certified.baton_admit rfl) g.quiet, ?_, real_baton w,
    move_baton w hr⟩
  intro a x
  exact (g.price (x.1, a, x.2)).mono (by
    change i.y.f * i.y.page.v 233.74 ≤ _
    eprice [i.y.pos])

theorem hold (p : Press i z o) (hr : (roll i).Ready)
    (L : Register.Ledger i z o.oracle)
    (ha : Authentic o.toJar o.vignette o.seed o.ehDock) :
    Office.Insured i z o where
  toWellRigged := p.toWellRigged
  toVault := vault p.toTemperate L p.sound.safe p.clear_zero
    (fun ht _ => p.strip ht) (mark_baton p hr)
  clear_seed := Fit.clear p.toWellRigged ha
  stamp ht _ := p.stamp ht

end Paperwork

/-! ## Full insurance -/

open Elastic Elastic.Symbol

variable [Touch.Battery] [FrameTheory] [Boards] [Quill] [Wicket] [Ingot]
  [Socket] [Geo.Camera] [Bank] [Charter] [Calder] [World]
  [VentTheory] [RawTheory] [Axis.Theory] [GraftTheory] [Marker]

public theorem buildChest [Fares] [G.Calendar] [HullTheory] [IntegrationTheory]
    [GenericAPI.BoundTheory] [ArcTheory] [ClockTheory] [Bridge] [Quay] [Lawn] : Chest where
  insured h :=
    let p := h.package
    let l := p.guide.ledger
    Paperwork.hold (Fit.press p.toWellRigged l p.guide.width h.hot)
      p.guide.ready l p.authentic

/-! ## Migration through the cold region -/

variable [Chest] [Shell] [G.Office] [Entry]

open G.Mic in
omit [VentTheory] [RawTheory] in
theorem remit [Zoom] {i z o} (h : Office.Honest i z o) :
    Remit.Exchange i z o := by
  have p := h.package
  have hi := p.guide.credible
  have h₀ := (hi.suite.piece none trivial).issued
  have up := hi.suite.upgrade o.eChi
  have sw := Glocal.switch (show 0 < i.y.f by eprice [i.y.pos]) h₀ up
  obtain ⟨_, bell, eq⟩ := p.done

  exact {
    toInsured := h.insured
    ledger := p.guide.ledger
    place := fun ht => Fit.place h.hot ht _ _
    toSameView := Remit.sameView (by rw [eq]; rfl) (by rw [eq]; rfl) sw bell.switch
    extension := Issue.extension p.sound.safe p.coupled.sectorG up h₀ p.armor.issued
    parade := by
      rintro a ⟨θ, x⟩ hx
      rw [p.baton]
      exact (hi.warranty p.usage).baton_cold a θ hx }

open Campaign Campaign.Erase Silo Ext.Stage Aurora.Stage

variable [Block] [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
  [Cast] [Radios] [Network] [Docket] [Corridor] [TourTheory]
  [AfterTheory] [BoilerTheory] [Avg.PassageTheory] [Lucid.ScopeTheory]

public theorem buildWard : Ward where
  dispensed := (Fit.transit (remit Docket.honest) Docket.honest.tour).dispensed

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Engine.buildChest
  SmoothBranching.ADS.Ext.D.E.Engine.buildWard

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
