module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolutionRates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Index
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.SpoolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum

/-!
# Reconstruction within the update

Paper II A14. We go from layer *state* (essentially: inner displacement,
momentum, density and thread) and vacuum field on both sides to a story.
We work with fixed tariffs on the state variables in terms of decay;
and an off-stripe improvement `ink` on density.

`Scan` specifies the hypotheses on such a reconstruction, for a whole
disc of data. From these we'll show bounds on the full story and on the
drive and jump sources; and check the requirements for the reconstruction
to be correct (`FiberEquations.Reel.Built.valid`).

No dependence here on other properties of the solver: how state
matches initial data or how the vacuum field was obtained. We don't
even require the latter to satisfy vacuum equations. This will let us
reuse the reconstruction with rougher "ghost" data to match initial
jump sources with no loss.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

-- Internal lemmas in a common ambient configuration.

@[expose] public noncomputable section
namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations
open scoped FastPack FastFlight

section

variable [Scale] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds]

abbrev Cargo := Spool Base Fleet

/-- Angular premium. -/
abbrev angle (a : TZ → ℝ) (x : TZ) := focus x * a x

/-- Rates for area displacement, momentum, thread, and density.
On displacement we additionally charge angular derivative. -/
structure Tariff where
  rise : TZ → ℝ
  speed : TZ → ℝ
  thread : TZ → ℝ
  mass : TZ → ℝ

structure Stowed (f : 𝓡 → Cargo) (p : Tariff) : Prop where
  H : Fit (fun z => (f z).H) p.rise
  angle : Fit (fun z => page.da (f z).H) (CylinderEvolution.angle p.rise)
  w : Fit (fun z => (f z).w) (layers p.speed)
  ell : Fit (fun z => (f z).ell) (layers p.speed)
  m : Fit (fun z => (f z).m) (concentrated p.mass)
  X : Fit (fun z => (f z).X) (layers p.thread)
  A : Fit (fun z => (f z).A) (layers p.thread)

/-- Budget on corrections. -/
abbrev allowance : Tariff :=
  ⟨decay 0.80, decay 1.67, decay 0.60, decay 0.60⟩

/-- Budget on absolute quantities; note the larger density. -/
abbrev absolute : Tariff := { allowance with mass := fun _ => loss }

/-- We'll bound the drive within this budget to pay for the corrections. -/
abbrev source : Tariff :=
  ⟨decay 1.84, decay 2.70, decay 1.64, decay 1.64⟩

/-- Profile for a branch of vacuum field. -/
structure AirFit (f : 𝓡 → Air Sky) (p v : TZ → ℝ) : Prop where
  φ : Fit (fun z => (f z).φ) p
  r : Fit (fun z => (f z).v.r) v
  z : Fit (fun z => (f z).v.z) v
  ang : Fit (fun z => (f z).v.a) v

structure Clear (f : 𝓡 → Air Sky) : Prop where
  size : AirFit f potential (decay 1.87)
  angle : AirFit (fun z => (f z).via column.da) (decay 1.88) (CylinderEvolution.angle (decay 1.87))

/-- Inner pressure as a function of displacement. -/
abbrev inside (v : Weather) := reel.pressure page column (v .inner)

/-- Inner volume flux. -/
abbrev intake (s : Tale) (v : Weather) :=
  reel.flux page column (v .inner) s.inner.h

/-- State drive; each component to be integrated by its own
retarded propagator. -/
abbrev drive (a : Fleet) (s : Tale) (v : Weather) : Cargo :=
  reel.drive page a s (intake s v)

/-- Reconstruction (as a function). -/
def restore (a : Fleet) (y : Cargo) (v : Weather) : Tale :=
  reel.recover page a (inside v) y

/-- Reconstruction, with estimates on the input. -/
structure Scan (a : 𝓡 → Fleet) (y : 𝓡 → Cargo) (v : 𝓡 → Weather)
    (s : 𝓡 → Tale) : Prop where
  weight : Fit a (fun _ => scalePowerNorm (-100))
  state : Stowed y absolute
  air (b) : Clear (fun z => v z b)
  built (z) : reel.Built page (a z) (inside (v z)) (y z) (s z)

theorem restore_scan {a : 𝓡 → Fleet} {y : 𝓡 → Cargo} {v : 𝓡 → Weather}
    (ha : Fit a (fun _ => scalePowerNorm (-100))) (hy : Stowed y absolute)
    (hv : ∀ b, Clear (fun z => v z b)) :
    Scan a y v (fun z => restore (a z) (y z) (v z)) :=
  ⟨ha, hy, hv, fun _ => reel.built ..⟩

end

/-!
## Reconstructing volume

Geometry of the stationary rail; solve for displacements using small roots.
Mass is concentrated, so its primitive gain lets us approximate all
the displacements by a common linearized inner displacement, to
precision `‖t‖^(-0.99)` *divided by radius*.

These are A14-type dispersive estimates at each trial in the long solver.
-/

section

attribute [local instance] Load.ring Load.normOne Load.algebraR Load.algebraC
  Load.tower Load.ultra Load.complete

variable [Scale] [EmissionCurve]

abbrev gap (x : TZ) := decay 0.99 x / rad x
abbrev short := (scalePowerNorm (-0.0007))

/-- A small displacement and an error estimate from a common reference. -/
structure Alt {E P : Type} [Load E P] (site : P → TZ) (f e : 𝓡 → E) : Prop where
  size : Fit f (fun p => decay 0.80 (site p))
  error : Fit (fun z => f z - e z) (fun p => gap (site p))

namespace Alt
variable {E P : Type} [Load E P] {site : P → TZ}
variable (hs : ∀ p, Load.test E p → limits (site p))
variable {f e : 𝓡 → E}
include hs

theorem small (hf : Alt site f e) (z) (hz : ‖z‖ < 1) : ‖f z‖ < 1 :=
  (hf.size.norm (c := short) (fun p hp => by trop [hs p hp]) hz).trans_lt (by trop [])

theorem root (hf : Alt site f e) {q c g}
    (hq : Fit q (fun p => (rad (site p))⁻¹)) (hc : Fit c (fun p => (rad (site p))⁻¹))
    (eq : ∀ z, g z = Cub.root (f z) (-q z) (-c z)) :
    Alt site g e := by
  have hu : ∀ p, Load.test E p → (rad (site p))⁻¹ ≤ 1 := fun p hp => by trop [hs p hp]
  have h := hf.small hs
  have hg := (hf.size.root (hq.neg.mono hu) (hc.neg.mono hu)
    (fun p hp => by trop [hs p hp]) h).via eq
  refine ⟨hg, ?_⟩
  refine Fit.congr (((hf.error.add (hq.neg.mul (hg.pow 2))).add
    (hc.neg.mul (hg.pow 3))).mono (fun p hp => by trop [hs p hp])) ?_
  intro z hz
  rw [eq z, sub_add_eq_add_sub, sub_add_eq_add_sub]
  rw [← Cub.root_eq (h z hz) (hq.neg.norm hu hz) (hc.neg.norm hu hz)]

theorem of_error (he : Fit e (fun p => decay 0.80 (site p)))
    (hf : Fit (fun z => f z - e z) (fun p => gap (site p))) :
    Alt site f e :=
  ⟨((hf.add he).mono (fun p hp => by trop [hs p hp])).congr (fun _ _ => sub_add_cancel ..), hf⟩

end Alt

end

variable [Scale] [Params] [FarApart] [EmissionCurve]
  [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] [Theory]

omit [EmissionCurve.Props] [PagesTheory] [Theory] in
theorem g_eq : reel.wall.g page.dx 0 =
    reel.wall.nr * page.dx reel.wall.Z - reel.wall.nz * page.dx reel.wall.R := by
  simp only [Wall.g, Wall.er, Wall.ez, zero_mul, add_zero]

section

omit [PagesTheory] [Theory]

theorem g_fit : Fit (fun _ => reel.wall.g page.dx 0) (fun _ => 1) := by
  rw [g_eq]
  exact ((nr_fit.mul dxZ_fit).sub (nz_fit.mul dxR_fit)).pad (by toll)

theorem slope_fit : Fit (fun _ => reel.wall.gSlope page.dx) (fun x => (rad x)⁻¹) :=
  ((nr_fit.mul dxnz_fit).sub (nz_fit.mul dxnr_fit)).pad (by toll)

theorem b_fit : Fit (fun _ => reel.b) (fun x => (rad x)⁻¹) :=
  (ri_fit.mul gi_fit).pad (by toll)

theorem Q_fit : Fit (fun _ => reel.Q page) (fun x => (rad x)⁻¹) :=
  (b_fit.mul ((nr_fit.mul g_fit).add (R_fit.mul slope_fit)).half).pad (by toll)

theorem C_fit : Fit (fun _ => reel.C page) (fun x => (rad x)⁻¹) :=
  (b_fit.mul (nr_fit.mul slope_fit).third).pad (by toll)

theorem Q_unit : Fit (fun _ => reel.Q page) (fun _ => 1) := Q_fit.pad (by toll)
theorem C_unit : Fit (fun _ => reel.C page) (fun _ => 1) := C_fit.pad (by toll)

end

omit [PagesTheory] in
theorem shape : reel.Shape page where
  toLevel := level
  Q := Q_unit.norm_const
  C := C_unit.norm_const
  lQ := Q_unit.lift.norm_const
  lC := C_unit.lift.norm_const

omit [Layout] [LayoutBounds] [PagesTheory] [Theory] in
theorem Fit.reaches {f : 𝓡 → Base} (h : Fit f (decay 0.80)) (z) (hz : ‖z‖ < 1) :
    ‖f z‖ < Column.reach :=
  ((h.pad (b := fun _ => short) (by toll)).norm_le hz).trans_lt (by trop [])

namespace Scan

variable {a : 𝓡 → Fleet} {y : 𝓡 → Cargo} {v : 𝓡 → Weather} {s : 𝓡 → Tale}
  (h : Scan a y v s)
include h

omit [PagesTheory] in
theorem total : Fit (fun z => page.total (y z).m) (decay 0.99) :=
  (h.state.m.total (by toll)).pad (by toll)

omit [PagesTheory] in
theorem mount : Fit (fun z => page.mount (y z).m) (layers (decay 0.99)) :=
  (h.state.m.mount (by toll)).padL (by toll)

omit [PagesTheory] [Theory] in
/-- Leading displacement from the area displacement of the inner rim. -/
theorem lead : Fit (fun z => reel.baseIn (y z)) (decay 0.80) :=
  (gi_fit.mul h.state.H).pad (by toll)

omit [Theory] in
theorem lead_angle : Fit (fun z => page.da (reel.baseIn (y z))) (angle (decay 0.80)) := by
  simp only [Reel.baseIn, page.da_mul, da_gi, zero_mul, zero_add]
  exact (gi_fit.mul h.state.angle).pad (by toll)

omit [PagesTheory] [Theory] in
theorem baseIn : Alt (fun x => x) (fun z => reel.baseIn (y z)) (fun z => reel.baseIn (y z)) where
  size := h.lead
  error := (Fit.zero.pad (by toll)).via (fun _ => sub_self _)

section

omit [PagesTheory]

theorem baseOut : Alt (fun x => x) (fun z => reel.baseOut page (y z))
    (fun z => reel.baseIn (y z)) := by
  apply Alt.of_error (fun _ => limits_ok) h.lead
  simp only [Reel.baseOut, add_sub_cancel_left]
  exact (b_fit.mul h.total).pad (by toll)

theorem baseLayer : Alt Site.pos (fun z => reel.baseLayer page (y z))
    (fun z => page.lift (reel.baseIn (y z))) := by
  apply Alt.of_error (fun _ => limits_site) h.lead.lift
  simp only [Reel.baseLayer, add_sub_cancel_left]
  exact (b_fit.lift.mul h.mount).padL (by toll)

theorem small {z} (hz : ‖z‖ < 1) : reel.Small page (y z) where
  inner := h.baseIn.small (fun _ => limits_ok) z hz
  outer := h.baseOut.small (fun _ => limits_ok) z hz
  layer := h.baseLayer.small (fun _ => limits_site) z hz

theorem rim (b) : Alt (fun x => x) (fun z => ((s z).rim b).h) (fun z => reel.baseIn (y z)) := by
  cases b
  · exact h.baseIn.root (fun _ => limits_ok) Q_fit C_fit (fun z => (h.built z).inner)
  · exact h.baseOut.root (fun _ => limits_ok) Q_fit C_fit (fun z => (h.built z).outer)

theorem surface : Alt Site.pos (fun z => (s z).film.h) (fun z => page.lift (reel.baseIn (y z))) :=
  h.baseLayer.root (fun _ => limits_site) Q_fit.lift C_fit.lift (fun z => (h.built z).h)

theorem height (b) : Fit (fun z => ((s z).rim b).h) (decay 0.80) :=
  (h.rim b).size

end

theorem height_da (b) : Fit (fun z => page.da ((s z).rim b).h) (angle (decay 0.80)) :=
  (((h.rim b).error.da.add h.lead_angle).pad (by toll)).via
    (fun _ => by rw [map_sub, sub_add_cancel])

omit [PagesTheory] in
theorem film_h : Fit (fun z => (s z).film.h) (layers (decay 0.80)) :=
  h.surface.size

theorem film_da_h : Fit (fun z => page.daL (s z).film.h) (layers (angle (decay 0.80))) :=
  ((h.surface.error.daL.add h.lead_angle.lift).padL (by toll)).via
    (fun _ => by rw [map_sub, page.daL_lift, sub_add_cancel])

theorem film_dx_h : Fit (fun z => page.dxL (s z).film.h) (layers (angle (decay 0.799))) :=
  ((h.surface.error.dxL.add h.lead.dx.lift).padL (by toll)).via
    (fun _ => by rw [map_sub, page.dxL_lift, sub_add_cancel])

end Scan

/-!
## Thread and inertial terms

Through the iteration, the normalized thread vector is close to the unit
azimuthal vector. This determines the branch of thread length and gives
the small force estimate. At that point we can already check the algebraic
correctness of the reconstruction (`Scan.effective`).

Then we estimate acceleration and pressure and the
momentum update. Even in the dispersive region, a material derivative still
gains nearly a full power of time when charged on the memory profile.
-/

/-- Correctness of the reconstruction before imposing the drive
or jump conditions. -/
structure Effective (a : Fleet) (y : Cargo) (v : Weather) (s : Tale) : Prop where
  ready : reel.Ready page a page.dom s
  branch : reel.Branch page page.dom s
  read : reel.read page s = y
  dry : s.film.w = 0
  dryThread : s.thread.wq = 0
  reach (b) : ‖(s.rim b).h‖ < Column.reach
  inner : s.inner.p = inside v s.inner.h

namespace Scan

variable {a : 𝓡 → Fleet} {y : 𝓡 → Cargo} {v : 𝓡 → Weather} {s : 𝓡 → Tale}
  (h : Scan a y v s)
include h

omit [PagesTheory] [Theory] in
theorem w (z) : (s z).film.w = 0 := (h.built z).w
omit [PagesTheory] [Theory] in
theorem wq (z) : (s z).thread.wq = 0 := (h.built z).wq

omit [PagesTheory] in
theorem u : Fit (fun z => (s z).film.u) (fun _ => loss) :=
  ((h.state.w.add free_fit).padL (by toll)).via fun z => (h.built z).u

omit [PagesTheory] in
theorem angular : Fit (fun z => (s z).film.v) (layers (fun x => decay 1.67 x / rad x ^ 2)) :=
  (((ri_fit.lift.pow 2).mul h.state.ell).padL (by toll)).via fun z => (h.built z).v

section

omit [PagesTheory] [Theory]

theorem m : Fit (fun z => (s z).film.m) (concentrated (fun _ => loss)) :=
  h.state.m.via fun z => (h.built z).m

theorem wx : Fit (fun z => (s z).thread.wx) (layers (decay 0.60)) :=
  h.state.X.via fun z => (h.built z).wx

theorem wa : Fit (fun z => (s z).thread.wa) (fun _ => 1) :=
  ((h.state.A.add Fit.one).padL (by toll)).via fun z => (h.built z).wa

end

/-! ### Displacements -/

section

omit [PagesTheory]

theorem dr : Fit (fun z => reel.dr page (s z)) (layers (decay 0.80)) :=
  (h.film_h.mul nr_fit.lift).padL (by toll)

theorem dz : Fit (fun z => reel.dz page (s z)) (layers (decay 0.80)) :=
  (h.film_h.mul nz_fit.lift).padL (by toll)

theorem r : Fit (fun z => reel.r page (s z)) (layers rad) :=
  (R_fit.lift.add h.dr).padL (by toll)

end

private theorem dx_disp {n : Base} (hn : Fit (fun _ => n) (fun _ => 1)) :
    Fit (fun z => page.dxL ((s z).film.h * page.lift n)) (layers (angle (decay 0.799))) := by
  simp only [page.dxL_mul, page.dxL_lift]
  exact ((h.film_dx_h.mul hn.lift).add (h.film_h.mul hn.dx.lift)).padL (by toll)

theorem dx_dr :
    Fit (fun z => page.dxL (reel.dr page (s z))) (layers (angle (decay 0.799))) :=
  dx_disp h nr_fit

theorem dx_dz :
    Fit (fun z => page.dxL (reel.dz page (s z))) (layers (angle (decay 0.799))) :=
  dx_disp h nz_fit

private theorem da_disp {n : Base} (hn : Fit (fun _ => n) (fun _ => 1)) (ha : page.da n = 0) :
    Fit (fun z => page.daL ((s z).film.h * page.lift n)) (layers (angle (decay 0.80))) := by
  simp only [page.daL_mul, page.daL_lift, ha, map_zero, mul_zero, add_zero]
  exact (h.film_da_h.mul hn.lift).padL (by toll)

theorem da_dr :
    Fit (fun z => page.daL (reel.dr page (s z))) (layers (angle (decay 0.80))) :=
  da_disp h nr_fit da_nr

theorem da_dz :
    Fit (fun z => page.daL (reel.dz page (s z))) (layers (angle (decay 0.80))) :=
  da_disp h nz_fit da_nz

/-! ### Thread -/

abbrev thread (u : Tale) := page.tangent reel.wall u.film.h u.thread

private theorem tangential {r : Base} (hr : Fit (fun _ => page.dx r) (fun _ => 1))
    (ha : page.da r = 0) {d} (hd : Fit d (layers (decay 0.80))) :
    Fit (fun z => page.along (s z).thread (page.lift r + d z)) (layers (decay 0.60)) := by
  simp only [Page.along, map_add, page.dxL_lift, page.daL_lift, ha, h.wq,
    map_zero, zero_add, zero_mul, add_zero]
  exact ((h.wx.mul (hr.lift.add hd.dxL)).add (h.wa.mul hd.daL)).padL (by toll)

private theorem tr : Fit (fun z => (thread (s z)).r) (layers (decay 0.60)) :=
  tangential h dxR_fit da_R h.dr

private theorem tz : Fit (fun z => (thread (s z)).z) (layers (decay 0.60)) :=
  tangential h dxZ_fit da_Z h.dz

omit [PagesTheory] in
private theorem ta : Fit (fun z => (thread (s z)).a) (layers rad) :=
  (h.r.mul h.wa).padL (by toll)

omit [PagesTheory] in
private theorem ta_error :
    Fit (fun z => (thread (s z)).a - reel.R page) (layers (fun x => rad x * decay 0.60 x)) :=
  (((h.r.mul h.state.A).add h.dr).padL (by toll)).via fun z => by
    change reel.r page (s z) * (s z).thread.wa - _ = _
    rw [(h.built z).wa, mul_add, mul_one, add_sub_assoc]
    exact congrArg (_ + ·) (add_sub_cancel_left ..)

theorem tilt : Fit (fun z => reel.tilt page (s z) - 1) (layers (decay 0.60)) :=
  let square := (h.tr.pow 2).add (h.tz.pow 2)
  let difference := (h.ta.add R_fit.lift).mul h.ta_error
  (((ri_fit.lift.pow 2).mul (square.add difference)).padL (by toll)).via fun _ =>
    Reel.tilt_sub level _

theorem tilt_lt (z) (hz : ‖z‖ < 1) : ‖reel.tilt page (s z) - 1‖ < 1 :=
  ((h.tilt.padL (b := fun _ => scalePowerNorm (-0.0005)) (by toll)).norm_le hz).trans_lt (by trop [])

theorem spin :
    Fit (fun z => Cub.sqrt (Ring.inverse (reel.tilt page (s z))) - 1) (layers (decay 0.60)) :=
  let u : ∀ p : Site, Load.test Fleet p → decay 0.60 p.pos ≤ 1 :=
    fun p hp => by trop [limits_site hp]
  (h.tilt.inverse_sub_one u h.tilt_lt).sqrt_sub_one u
    (fun z hz => (norm_inverse_sub_one_le (h.tilt_lt z hz)).trans_lt (h.tilt_lt z hz))

theorem Rk : Fit (fun z => reel.R page * (s z).thread.k - 1) (layers (decay 0.59)) :=
  (h.spin.padL (by toll)).via fun z => congrArg (· - 1) ((h.built z).Rk level)

theorem k : Fit (fun z => (s z).thread.k) (layers (fun x => (rad x)⁻¹)) :=
  let unit := h.spin.of_delta (fun p hp => by trop [limits_site hp])
  ((ri_fit.lift.mul unit).padL (by toll)).via fun z => (h.built z).k

theorem effective {z} (hz : ‖z‖ < 1) : Effective (a z) (y z) (v z) (s z) := by
  obtain ⟨ready, branch, read⟩ := (h.built z).valid shape (h.small hz) (h.tilt_lt z hz)
  exact ⟨ready, branch, read, h.w z, h.wq z, fun b => (h.height b).reaches z hz, (h.built z).pi⟩

abbrev direction (u : Tale) := page.direction reel.wall u.film.h u.thread

private theorem dir_r : Fit (fun z => (direction (s z)).r) (fun _ => 1) :=
  (h.k.mul h.tr).padL (by toll)
private theorem dir_z : Fit (fun z => (direction (s z)).z) (fun _ => 1) :=
  (h.k.mul h.tz).padL (by toll)
private theorem dir_a : Fit (fun z => (direction (s z)).a) (fun _ => 1) :=
  (h.k.mul h.ta).padL (by toll)

omit [PagesTheory] in
private theorem along {f} (hf : Fit f (fun _ => 1)) :
    Fit (fun z => page.along (s z).thread (f z)) (fun _ => 1) := by
  simp only [Page.along, h.wq, zero_mul, add_zero]
  exact ((h.wx.mul hf.dxL).add (h.wa.mul hf.daL)).padL (by toll)

theorem force_r : Fit (fun z => (reel.force page (a z) (s z)).r) (fun _ => scalePowerNorm (-100)) :=
  (h.weight.mul ((h.along h.dir_r).sub (h.dir_a.mul h.wa))).padL (by toll)
theorem force_z : Fit (fun z => (reel.force page (a z) (s z)).z) (fun _ => scalePowerNorm (-100)) :=
  (h.weight.mul (h.along h.dir_z)).padL (by toll)
theorem force_a : Fit (fun z => (reel.force page (a z) (s z)).a) (fun _ => scalePowerNorm (-100)) :=
  (h.weight.mul ((h.along h.dir_a).add (h.dir_r.mul h.wa))).padL (by toll)

/-! ### Inertia -/

theorem read : Stowed (fun z => reel.read page (s z)) absolute := by
  refine ⟨h.state.H.congr ?_, h.state.angle.congr ?_, h.state.w.congr ?_, h.state.ell.congr ?_,
    h.state.m.congr ?_, h.state.X.congr ?_, h.state.A.congr ?_⟩
  all_goals intro z hz; rw [(h.effective hz).read]

/-- The small difference between actual and prototype flow. -/
theorem conv {f g} (hf : Fit f g) :
    Fit (fun z => reel.conv page (s z) (f z)) (fun p => decay 1.66 p.pos * g p) :=
  ((h.read.w.mul hf.dxL).add (h.angular.mul hf.daL)).mono
    fun p hp => by trop [limits_site hp, hf.nonneg p hp]

/-- Importantly, each application of D improves the profile. -/
theorem material {f g} (hf : Fit f g) :
    Fit (fun z => page.D (s z).film (f z)) (fun p => slow p.pos * g p) :=
  ((hf.along.add (h.conv hf)).mono
    (fun p hp => by trop [limits_site hp, hf.nonneg p hp])).via
      fun z => Reel.D_eq (h.w z) _

theorem ar : Fit (fun z => reel.ar page (s z)) (layers (decay 2.799)) :=
  ((h.material (h.material h.dr)).sub (h.r.mul (h.angular.pow 2))).padL (by toll)

theorem az : Fit (fun z => reel.az page (s z)) (layers (decay 2.799)) :=
  (h.material (h.material h.dz)).padL (by toll)

/-- Curvature terms here need not decay like two powers of inverse time.
However, after division by radius (for the pressure primitive), or
multiplication by `focus` (for angular and meridional slope errors),
they nearly do. -/
abbrev curvature (x : TZ) := decay 1.999 x / focus x

theorem inert_r :
    Fit (fun z => (reel.inert page (a z) (s z)).r) (layers curvature) :=
  let base := (ddR_fit.lift.mul (h.u.pow 2)).add (dxR_fit.lift.mul (h.material h.read.w))
  ((base.add (h.ar.sub h.force_r)).padL (by toll)).via
    fun z => Reel.inert_r (h.w z) level

theorem inert_z :
    Fit (fun z => (reel.inert page (a z) (s z)).z) (layers curvature) :=
  let base := (ddZ_fit.lift.mul (h.u.pow 2)).add (dxZ_fit.lift.mul (h.material h.read.w))
  ((base.add (h.az.sub h.force_z)).padL (by toll)).via
    fun z => Reel.inert_z (h.w z) level

/-! ### Pressure across the layer -/

theorem jacInv : Fit (fun z => reel.jacInv page (s z).film.h) (layers (fun x => (rad x)⁻¹)) := by
  have two : Fit (fun _ => (2 : Fleet)) (fun _ => 1) :=
    (Fit.one.add' Fit.one).congr fun _ _ => one_add_one_eq_two
  have three : Fit (fun _ => (3 : Fleet)) (fun _ => 1) :=
    (two.add' Fit.one).congr fun _ _ => by norm_num
  have d : Fit (fun z => reel.delta page (s z).film.h) (fun _ => 1) :=
    (((two.mul Q_unit.lift).mul h.film_h).add
      ((three.mul C_unit.lift).mul (h.film_h.pow 2))).padL (by toll)
  refine (b_fit.lift.mul ((Fit.one.add' d).inverse ?_)).padL (by toll)
  intro z hz
  rw [add_sub_cancel_left]
  exact Reel.delta_small shape (h.effective hz).branch.layer

/-- Source for the pressure primitive. This has the same localization as
density and in addition gains nearly two powers. -/
theorem integrand :
    Fit (fun z => reel.source page (a z) (s z)) (concentrated (decay 1.998)) :=
  let normal := (nr_fit.lift.mul h.inert_r).add (nz_fit.lift.mul h.inert_z)
  ((h.m.neg.mul normal).mul h.jacInv).padL (by toll)

theorem pressure_gap : Fit (fun z => (s z).outer.p - (s z).inner.p) (decay 2.99) :=
  ((h.integrand.total (by toll)).pad (by toll)).via
    fun z => sub_eq_of_eq_add' (h.built z).po

theorem pressure_adder : Fit (fun z => page.mount (reel.source page (a z) (s z)))
    (layers (decay 2.99)) :=
  (h.integrand.mount (by toll)).padL (by toll)

end Scan

/-!
## Drive estimates

A14. Final estimates on the reconstruction.
We can afford a large inherited potential; nonetheless we gain the powers
needed on pressure gradients and on the source of dynamic potential jump.

* `Scan.press`, `Scan.rim_press`: pressure.
* `Scan.report`: disc.
* `Scan.drive_fit`: all state drives.
* `Scan.jRate`, `Scan.d₀`, `Scan.d₁`: all jump drives.
-/

namespace Fit

variable {h : 𝓡 → Base} (hh : Fit h (decay 0.80))
variable {f : 𝓡 → Sky} {a} (hf : Fit f a)

include hh hf

section

omit [Layout] [LayoutBounds] [PagesTheory] [Theory]

private theorem air_term (n : ℕ) :
    Fit (fun z => column.term (h z) n (f z)) a := by
  induction n generalizing f a with
  | zero => exact hf.tr.via (fun _ => column.term_zero ..)
  | succ n ih =>
    simp only [Tube.term_succ, Tube.intTerm_apply]
    exact ((hh.mul (ih hf.dh)).recip n).mono
      fun x hx => by trop [limits_ok hx, hf.nonneg x (id hx)]

theorem eval : Fit (fun z => column.eval (h z) (f z)) a :=
  Fit.series (air_term hh hf) (fun z hz => column.hasSum_eval (hh.reaches z hz) (f z))

theorem prim : Fit (fun z => column.prim (h z) (f z)) (fun x => decay 0.80 x * a x) :=
  Fit.series (fun n => (hh.mul (air_term hh hf n)).recip n)
    (fun z hz => column.hasSum_prim (hh.reaches z hz) (f z))

end

end Fit

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] [Theory] in
theorem da_tr (f : Sky) : page.da (column.tr f) = column.tr (column.da f) :=
  (column.tr_D (p := page) .angle f).symm

omit [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] [PagesTheory] [Theory] in
theorem dx_air (f : Base) : column.dx (column.lift f) = column.lift (page.dx f) :=
  column.D_lift (p := page) .space f

omit [EmissionCurve.Props] [Theory] in
theorem normal_flux (v : Trip Sky) :
    column.N reel.wall v =
      reel.wall.R * (page.dx reel.wall.Z * column.tr v.r - page.dx reel.wall.R * column.tr v.z) := by
  rw [column.N_eq page]
  simp only [Wall.fluxH, Wall.ez, Wall.er, Wall.r, zero_mul, add_zero]

omit [EmissionCurve.Props] [Theory] in
private theorem da_N (v : Trip Sky) :
    page.da (column.N reel.wall v) = column.N reel.wall (v.via column.da) := by
  simp only [normal_flux, page.da_mul, ← page.dx_da, da_R, da_Z, map_zero, zero_mul, zero_add,
    map_sub, da_tr]

omit [PagesTheory] [Theory] in
private theorem air_g :
    Fit (fun _ => (column.wall reel.wall).g column.dx column.H) (fun _ => 1) := by
  have r := dxR_fit.air.add (height_fit.mul dxnr_fit.air)
  have z := dxZ_fit.air.add (height_fit.mul dxnz_fit.air)
  refine (((nr_fit.air.mul z).sub (nz_fit.air.mul r)).padC (by toll)).via (fun _ => ?_)
  change _ * (column.dx (column.lift _) + _ * column.dx (column.lift _)) -
    _ * (column.dx (column.lift _) + _ * column.dx (column.lift _)) = _
  simp only [dx_air]
  rfl

namespace Scan

variable {a : 𝓡 → Fleet} {y : 𝓡 → Cargo} {v : 𝓡 → Weather} {s : 𝓡 → Tale}
  (h : Scan a y v s)
include h

/-! ## Vacuum pressure -/

section
variable (b : Side)

omit [PagesTheory] in
/-- This part of Bernoulli is especially small. -/
theorem bernoulli :
    Fit (fun z => column.b reel.wall ((s z).rim b).h (v z b).v) (decay 3.60) :=
  let hv := (h.air b).size
  let normal := (nr_fit.air.mul hv.r).add (nz_fit.air.mul hv.z)
  let displace := (h.height b).prim normal.dtC
  let r := (h.height b).eval hv.r
  let z := (h.height b).eval hv.z
  let ang := (h.height b).eval hv.ang
  let kinetic := (((r.pow 2).add (z.pow 2)).add (ang.pow 2)).half
  (displace.neg.sub kinetic).pad (by toll)

end

private abbrev sharp (x : TZ) := max (decay 2.879 x) (scalePowerNorm (-0.90) * slow x)

omit [PagesTheory] in
private theorem inner_sharp : Fit (fun z => (s z).inner.p) sharp :=
  (((h.bernoulli .inner).sub (h.air .inner).size.φ.tr.dt).pad (by toll)).via
    fun z => (h.built z).pi

theorem rim_press (b) : Fit (fun z => ((s z).rim b).p) pressure := by
  have i := h.inner_sharp.pad (b := pressure) (by toll)
  cases b
  · exact i
  · exact ((h.pressure_gap.add i).pad (by toll)).congr (fun _ _ => sub_add_cancel ..)

theorem press : Fit (fun z => (s z).film.p) (layers pressure) :=
  ((((h.rim_press .inner).lift).add h.pressure_adder).padL (by toll)).via
    fun z => (h.built z).press

private theorem dx_press : Fit (fun z => page.dxL (s z).film.p) (layers (decay 2.87)) := by
  simp only [(h.built _).press, map_add, page.dxL_lift]
  exact (h.inner_sharp.dx.lift.add h.pressure_adder.dxL).padL (by toll)

private theorem da_press : Fit (fun z => page.daL (s z).film.p) (layers (decay 2.87)) := by
  simp only [(h.built _).press, map_add, page.daL_lift,
    (h.built _).pi, inside, Reel.pressure, map_sub page.da, ← page.dt_da, da_tr]
  have i := (h.bernoulli .inner).da.sub (h.air .inner).angle.φ.tr.dt
  exact (i.lift.add h.pressure_adder.daL).padL (by toll)

theorem jRate : Fit (fun z => reel.jRate column (s z) (v z)) (decay 2.99) :=
  (((h.bernoulli .outer).sub (h.bernoulli .inner)).sub h.pressure_gap).pad (by toll)

/-! ## Vacuum currents -/

section

omit [PagesTheory]

private theorem longitudinal (b) :
    Fit (fun z => column.K reel.wall ((s z).rim b).h (v z b).v) (fun x => rad x * decay 2.67 x) :=
  let r := R_fit.air.add (height_fit.mul nr_fit.air)
  let hv := (h.air b).size
  let current := r.mul ((nr_fit.air.mul hv.z).sub (nz_fit.air.mul hv.r))
  ((h.height b).prim current).pad (by toll)

private theorem azimuthal (b) :
    Fit (fun z => column.G reel.wall ((s z).rim b).h (v z b).v) (decay 2.67) :=
  ((h.height b).prim (air_g.mul (h.air b).size.ang)).pad (by toll)

theorem d₁ : Fit (fun z => reel.d1 column (s z) (v z)) (decay 1.98) :=
  (ri_fit.mul ((h.longitudinal .outer).sub (h.longitudinal .inner))).pad (by toll)

theorem d₀ : Fit (fun z => reel.d0 page column (s z) (v z)) (decay 1.98) := by
  simp only [Reel.d0, (h.built _).m]
  exact (h.total.dt.add ((h.azimuthal .outer).sub (h.azimuthal .inner)).da).pad (by toll)

end

/-- Volume flux has the same angular gain as incoming velocity. In fact
both currents already gain it, from axial differentiation or from the
division by radius. -/
private theorem flux_pair :
    Fit (fun z => intake (s z) (v z)) (fun x => rad x * decay 1.84 x) ∧
    Fit (fun z => page.da (intake (s z) (v z))) (fun x => rad x * angle (decay 1.84) x) := by
  have hx := (h.longitudinal .inner).dx
  have ha := (h.azimuthal .inner).da
  constructor
  · simp only [intake, Reel.flux, normal_flux]
    have hv := (h.air .inner).size
    have N := R_fit.mul ((dxZ_fit.mul hv.r.tr).sub (dxR_fit.mul hv.z.tr))
    exact ((N.sub hx).sub ha).pad (by toll)
  · simp only [intake, Reel.flux, map_sub, da_N]
    simp only [normal_flux]
    have hv := (h.air .inner).angle
    have N := R_fit.mul ((dxZ_fit.mul hv.r.tr).sub (dxR_fit.mul hv.z.tr))
    exact ((N.sub hx.da).sub ha.da).pad (by toll)

/-! ## Momentum and remaining drives -/

/-- Meridian force. Here we have used arclength cancellation as in
`Reel.drive_w`: possibly large curvature terms now come multiplied
by the *displacement* derivatives. -/
theorem kick : Fit (fun z => reel.kick page (a z) (s z)) (layers (decay 2.70)) := by
  have meridian := (h.dx_press.add (dxR_fit.lift.mul (h.ar.sub h.force_r))).add
    (dxZ_fit.lift.mul (h.az.sub h.force_z))
  have momentum := (meridian.add (h.dx_dr.mul h.inert_r)).add (h.dx_dz.mul h.inert_z)
  obtain ⟨r, hr, e⟩ := invsq_rep
  simp only [Reel.kick, e]
  exact (momentum.csmul r).neg.padL (fun p hp => by trop [hp, hr])

/-- Angular momentum. -/
theorem turn : Fit (fun z => reel.turn page (a z) (s z)) (layers (decay 2.70)) :=
  let momentum := (h.da_press.add (h.da_dr.mul h.inert_r)).add (h.da_dz.mul h.inert_z)
  let centrifugal := h.material (((h.r.add R_fit.lift).mul h.dr).mul h.angular)
  ((momentum.neg.sub centrifugal).add (h.r.mul h.force_a)).padL (by toll)

/-- The drive bound. We have a strict gain over all the desired
correction estimates, even allowing a power of time for retarded
integration. -/
theorem drive_fit : Stowed (fun z => drive (a z) (s z) (v z)) source where
  H := (ri_fit.mul h.flux_pair.1).pad (by toll)
  angle := by
    simp only [drive, Reel.drive_H, page.da_mul, da_ri, zero_mul, zero_add]
    exact (ri_fit.mul h.flux_pair.2).pad (by toll)
  w := ((h.kick.sub (h.conv h.read.w)).padL (by toll)).via
    fun z => Reel.drive_w (h.w z) level
  ell := ((h.turn.sub (h.conv h.read.ell)).padL (by toll)).via
    fun z => Reel.drive_ell (h.w z) level
  m := (((h.m.mul h.read.w).dxL.add (h.m.mul h.angular).daL).neg.padL (by toll)).via
    fun z => Reel.drive_m (h.w z) level
  X :=
    let along := (h.wx.mul h.read.w.dxL).add (h.wa.mul h.read.w.daL)
    ((along.sub (h.conv h.read.X)).padL (by toll)).via
      fun z => Reel.drive_X (h.w z) level (h.wq z)
  A :=
    let along := (h.wx.mul h.angular.dxL).add (h.wa.mul h.angular.daL)
    ((along.sub (h.conv h.read.A)).padL (by toll)).via
      fun z => Reel.drive_A (h.w z) (h.wq z)

/-- The whole reconstructed story varies in a disc. -/
theorem report : Disc s := by
  rw [Story.disc_iff, Story.CellVar.all, Story.BaseVar.all]
  exact ⟨⟨⟨⟨h.u.disc, h.angular.disc, (Fit.zero.via h.w).disc⟩,
     h.m.disc, h.film_h.disc, h.press.disc⟩,
    ⟨h.wx.disc, h.wa.disc⟩, (Fit.zero.via h.wq).disc, h.k.disc⟩,
   ⟨(h.height .inner).disc, (h.rim_press .inner).disc⟩,
   (h.height .outer).disc, (h.rim_press .outer).disc⟩

end Scan

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
