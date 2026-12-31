module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.UpdateEquations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.PrimitiveFormOfEquations

/-! # Algebra of the sheet motion -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField FiberEquations

/-!
## Calculations on a sheet

Some algebra for verifying the impulse update system. We use the static
and axisymmetric reference rail (`Right`) lifted to several algebras.
Worksheet here independent of the specific layer or heights.
-/

section

variable [Scale]

namespace Sheet

variable {A : Space} (s : Sheet A)

/-- Some consequences of a valid reference rail. -/
structure Right : Prop where
  radial : s.ri * s.w.R = 1
  length : s.ei * (s.ex * s.ex + s.ez * s.ez) = 1
  dx_mul : ∀ f g, s.dx (f * g) = s.dx f * g + f * s.dx g
  da_mul : ∀ f g, s.da (f * g) = s.da f * g + f * s.da g
  dt_mul : ∀ f g, s.dt (f * g) = s.dt f * g + f * s.dt g
  dt_dx : ∀ f, s.dt (s.dx f) = s.dx (s.dt f)
  da_R : s.da s.w.R = 0
  da_Z : s.da s.w.Z = 0
  da_nr : s.da s.w.nr = 0
  da_nz : s.da s.w.nz = 0
  dt_R : s.dt s.w.R = 0
  dt_Z : s.dt s.w.Z = 0
  dt_nr : s.dt s.w.nr = 0
  dt_nz : s.dt s.w.nz = 0

abbrev Upright (h : A) := IsUnit (s.sig h)

/-- Normal pairing at fixed h (before accounting for slopes). -/
def cross (h : A) (u : Trip A) :=
  s.w.ez s.dx h * u.r - s.w.er s.dx h * u.z

/-- Physical velocity from rates: coordinate velocities x,a (angular
speed a not multiplied by R), and height rate t at fixed horizontal
point (including drift in vertical label). -/
def motion (h t x a : A) : Trip A :=
  (t * s.w.nr + x * s.dx (s.w.r h) + a * s.da (s.w.r h),
   t * s.w.nz + x * s.dx (s.w.z h) + a * s.da (s.w.z h),
   s.w.r h * a)

lemma flux_split (h u) :
    s.flux h u = s.c h * s.cross h u -
      s.dx h * s.fx h u - s.da' h * s.fa h u := by
  unfold flux defect perp c cross Wall.ez Wall.er
  ring

lemma flux_add (h) (u v : Trip A) :
    s.flux h (u + v) = s.flux h u + s.flux h v := by
  rw [flux_split, flux_split, flux_split]
  simp only [cross, fx, fa, Trip.z, Trip.r, Trip.a, Prod.fst_add, Prod.snd_add]
  ring

lemma vx_add (h) (u v : Trip A) :
    s.vx h (u + v) = s.vx h u + s.vx h v := by
  simp only [vx, fx, Trip.z, Trip.r, Prod.fst_add, Prod.snd_add]
  ring

lemma va_add (h) (u v : Trip A) :
    s.va h (u + v) = s.va h u + s.va h v := by
  simp only [va, fa, Trip.a, Prod.snd_add]
  ring

variable {s} {h : A}

lemma Upright.sig_inv (hu : s.Upright h) : s.sig h * s.inv h = 1 :=
  Ring.mul_inverse_cancel _ hu

lemma Upright.inv_sig (hu : s.Upright h) : s.inv h * s.sig h = 1 :=
  (mul_comm ..).trans hu.sig_inv

lemma Upright.eq_inv_mul_iff (hu : s.Upright h) {x y} :
    x = s.inv h * y ↔ s.sig h * x = y := by
  rw [← hu.mul_right_inj, ← mul_assoc, hu.sig_inv, one_mul]

/-- Recover physical velocity from coordinates and normal flux. -/
lemma Upright.unique (hu : s.Upright h) {u v : Trip A}
    (hx : s.vx h u = s.vx h v)
    (ha : s.va h u = s.va h v)
    (hn : s.flux h u = s.flux h v) : u = v := by
  have hc : IsUnit (s.c h) := isUnit_of_mul_isUnit_left hu
  have hg : IsUnit (s.g h) := isUnit_of_mul_isUnit_right hu
  have hi : IsUnit (s.inv h) := isUnit_of_mul_isUnit_right (hu.sig_inv.symm ▸ isUnit_one)
  have hx' : s.fx h u = s.fx h v := hi.mul_right_inj.mp hx
  have ha' : s.fa h u = s.fa h v := hi.mul_right_inj.mp ha
  rw [flux_split, flux_split, hx', ha', sub_left_inj, sub_left_inj, hc.mul_right_inj] at hn
  rw [fx, fx, hc.mul_right_inj] at hx'
  have hr : u.r = v.r := by
    apply hg.mul_right_inj.mp
    unfold cross at hn
    unfold g Wall.g
    linear_combination s.w.nr * hn + s.w.er s.dx h * hx'
  have hz : u.z = v.z := by
    apply hg.mul_right_inj.mp
    unfold cross at hn
    unfold g Wall.g
    linear_combination s.w.nz * hn + s.w.ez s.dx h * hx'
  exact Prod.ext hr (Prod.ext hz (hg.mul_right_inj.mp ha'))

namespace Right

variable (hs : s.Right)
include hs

lemma unit_R : IsUnit s.w.R := isUnit_of_mul_isUnit_right (hs.radial.symm ▸ isUnit_one)
lemma unit_ri : IsUnit s.ri := isUnit_of_mul_isUnit_left (hs.radial.symm ▸ isUnit_one)
lemma ri_R (f) : s.ri * (s.w.R * f) = f := by rw [← mul_assoc, hs.radial, one_mul]
lemma R_ri (f) : s.w.R * (s.ri * f) = f := by rw [mul_left_comm, hs.ri_R]

lemma c_eq (h) : s.c h = s.ri * s.w.r h := by
  unfold c dc Wall.r
  linear_combination -hs.radial

lemma r_eq (h) : s.w.r h = s.w.R * s.c h := by rw [hs.c_eq, hs.R_ri]

lemma sig_eq (h) : s.sig h = s.ri * s.w.jac s.dx h := by
  rw [sig, hs.c_eq, Wall.jac, mul_assoc]; rfl

lemma jac_eq (h) : s.w.jac s.dx h = s.w.R * s.sig h := by rw [hs.sig_eq, hs.R_ri]

lemma dx_r (h) : s.dx (s.w.r h) = s.w.er s.dx h + s.dx h * s.w.nr := by
  rw [Wall.r, map_add, hs.dx_mul, Wall.er]; abel

lemma dx_z (h) : s.dx (s.w.z h) = s.w.ez s.dx h + s.dx h * s.w.nz := by
  rw [Wall.z, map_add, hs.dx_mul, Wall.ez]; abel

lemma da_r (h) : s.da (s.w.r h) = s.da h * s.w.nr := by
  rw [Wall.r, map_add, hs.da_R, hs.da_mul, hs.da_nr, mul_zero, add_zero, zero_add]

lemma da_z (h) : s.da (s.w.z h) = s.da h * s.w.nz := by
  rw [Wall.z, map_add, hs.da_Z, hs.da_mul, hs.da_nz, mul_zero, add_zero, zero_add]

lemma dt_r (h) : s.dt (s.w.r h) = s.dt h * s.w.nr := by
  rw [Wall.r, map_add, hs.dt_R, hs.dt_mul, hs.dt_nr, mul_zero, add_zero, zero_add]

lemma dt_z (h) : s.dt (s.w.z h) = s.dt h * s.w.nz := by
  rw [Wall.z, map_add, hs.dt_Z, hs.dt_mul, hs.dt_nz, mul_zero, add_zero, zero_add]

lemma flux_eq (h u) : s.flux h u = s.ri * s.w.flux s.dx s.da h u := by
  rw [flux_split]
  simp only [fx, fa, da', hs.c_eq, cross, g, Wall.flux, Wall.fluxH, Wall.fluxX, Wall.fluxA]
  ring

lemma div_eq (x a) :
    s.div x a = s.ri * (s.dx (s.w.R * x) + s.da a) := by
  rw [div, da', ex, hs.dx_mul]
  linear_combination -s.dx x * hs.radial

lemma fx_motion (h t x a) : s.fx h (s.motion h t x a) = s.sig h * x := by
  simp only [fx, motion, Trip.z, Trip.r, hs.dx_r, hs.dx_z, hs.da_r, hs.da_z,
    sig, g, Wall.g]
  ring

lemma fa_motion (h t x a) : s.fa h (s.motion h t x a) = s.sig h * (s.w.R * a) := by
  simp only [fa, motion, Trip.a, hs.r_eq, sig]
  ring

lemma cross_motion (h t x a) :
    s.cross h (s.motion h t x a) = s.g h * (t + x * s.dx h + a * s.da h) := by
  simp only [cross, motion, Trip.r, Trip.z, hs.dx_r, hs.dx_z, hs.da_r, hs.da_z, g, Wall.g]
  ring

lemma flux_motion (h t x a) :
    s.flux h (s.motion h t x a) = s.sig h * t := by
  rw [flux_split, hs.cross_motion, hs.fx_motion, hs.fa_motion, sig, da']
  linear_combination -s.da h * s.c h * s.g h * a * hs.radial

lemma vx_motion (hu : s.Upright h) (t x a) :
    s.vx h (s.motion h t x a) = x := by
  rw [vx, hs.fx_motion, ← mul_assoc, hu.inv_sig, one_mul]

lemma va_motion (hu : s.Upright h) (t x a) :
    s.va h (s.motion h t x a) = s.w.R * a := by
  rw [va, hs.fa_motion, ← mul_assoc, hu.inv_sig, one_mul]

lemma motion_eq (hu : s.Upright h) (t u) :
    s.motion h t (s.vx h u) (s.ri * s.va h u) = u ↔
      s.flux h u = s.sig h * t := by
  constructor
  · intro e
    rw [← e, hs.flux_motion]
  · intro e
    apply hu.unique (hs.vx_motion hu ..)
    · rw [hs.va_motion hu, hs.R_ri]
    · rw [hs.flux_motion, e]

lemma tiltX (h u) :
    s.tan u + s.slopeX h u = s.dx (s.w.r h) * u.r + s.dx (s.w.z h) * u.z := by
  simp only [tan, slopeX, hs.dx_r, hs.dx_z, ex, ez, Wall.er, Wall.ez, Wall.normal]
  ring

lemma tiltA (h) (u : Trip A) :
    u.a + s.slopeA h u =
      s.ri * (s.da (s.w.r h) * u.r + s.da (s.w.z h) * u.z + s.w.r h * u.a) := by
  simp only [slopeA, dc, da', hs.da_r, hs.da_z, Wall.normal]
  unfold Wall.r
  linear_combination -u.a * hs.radial

lemma perp_dt (u) : s.dt (s.perp u) = s.perp (u.via s.dt) := by
  simp only [perp, ez, ex, map_sub, hs.dt_mul, hs.dt_dx, hs.dt_R, hs.dt_Z, map_zero,
    zero_mul, zero_add]

lemma frame (u : Trip A) (x a n) :
    u = s.resolve x a n ↔ s.tan u = x ∧ u.a = a ∧ s.perp u = n := by
  constructor
  · rintro rfl
    refine ⟨?_, rfl, ?_⟩ <;> simp only [tan, resolve, Trip.r, Trip.z, perp]
    · linear_combination x * hs.length
    · linear_combination n * hs.length
  · rintro ⟨rfl, rfl, rfl⟩
    unfold tan perp resolve
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change u.r = _
      linear_combination -u.r * hs.length
    · change u.z = _
      linear_combination -u.z * hs.length

end Right
end Sheet

end

/-!
## Compiling kinematics

This part does not use vacuum extension or cancellation yet. Treat edge
velocities as given. Pass both ways between

1. `Kin`, geometric and mass conditions of the Chronicle;
2. `Moves`, the conditions seen by our solver, along with the volume
   primitive identities and graph flux identities at all heights and
   the outer rim (`Balanced`).
-/

section

variable [Scale]

namespace Sheet.Right

variable {A : Space} {s : Sheet A} (hs : s.Right)
include hs

lemma dt_ri : s.dt s.ri = 0 := by
  have h := congrArg (fun f => s.dt f) hs.radial
  rw [hs.dt_mul, hs.dt_R, mul_zero, add_zero, Leibniz.one hs.dt_mul] at h
  exact hs.unit_R.mul_left_inj.mp (h.trans (zero_mul _).symm)

lemma dt_area (h) :
    s.dt (s.area h) = s.sig h * s.dt h := by
  rw [area, hs.dt_mul, hs.dt_ri, zero_mul, zero_add, hs.sig_eq, mul_assoc]
  rw [Wall.d_area _ _ _ hs.dt_mul]
  have dg : s.dt (s.w.g s.dx 0) = 0 := by
    simp only [Wall.g, Wall.er, Wall.ez, hs.dt_mul, hs.dt_nr, hs.dt_nz,
      zero_mul, add_zero, hs.dt_dx, hs.dt_R, hs.dt_Z, map_zero, map_sub, mul_zero, sub_zero]
  have dgs : s.dt (s.w.gSlope s.dx) = 0 := by
    simp only [Wall.gSlope, map_sub, hs.dt_mul, hs.dt_dx, hs.dt_nr, hs.dt_nz,
      map_zero, zero_mul, mul_zero, add_zero, sub_zero]
  simp only [Wall.jac, Wall.r, Wall.q, Wall.c, map_add, map_smul, hs.dt_mul,
    hs.dt_R, hs.dt_nr, dg, dgs, zero_mul, mul_zero, add_zero, smul_zero]

end Sheet.Right

namespace Sheet

/-- Push the reference sheet onto the layer or the vacuum algebra. -/
abbrev via {A B : Space} (s : Sheet A) (L : A →L[𝓒] B) (t x a : B →L[𝓒] B) : Sheet B :=
  ⟨s.w.via L, L s.ri, L s.gi, L s.ei, t, x, a⟩

lemma Right.via {A B : Space} {s : Sheet A} (h : s.Right)
    (L : A →L[𝓒] B) {t x a : B →L[𝓒] B}
    (one : L 1 = 1) (mul : ∀ f g, L (f * g) = L f * L g)
    (T : ∀ f, t (L f) = L (s.dt f)) (X : ∀ f, x (L f) = L (s.dx f))
    (H : ∀ f, a (L f) = L (s.da f))
    (tr : Leibniz t) (xr : Leibniz x) (ar : Leibniz a)
    (tx : ∀ f, t (x f) = x (t f)) :
    (s.via L t x a).Right := by
  constructor
  · simpa only [mul, one] using congrArg L h.radial
  · simpa only [ex, ez, mul, map_add, ← X, one] using congrArg L h.length
  · exact xr
  · exact ar
  · exact tr
  · exact tx
  all_goals
    simp only [Wall.via, H, T, map_zero, h.da_R, h.da_Z, h.da_nr, h.da_nz,
      h.dt_R, h.dt_Z, h.dt_nr, h.dt_nz]

end Sheet

namespace Setup

/-- Reference rail requirements for kinematics. -/
class Rail (s : Setup) : Prop extends s.p.Stack where
  right : s.base.Right
  shape : s.p.Shape s.p.dom s.w (s.ri * s.gi)

variable (s : Setup) [s.Rail]

lemma base_right : s.base.Right := Rail.right

lemma layer_right : s.layer.Right :=
  s.base_right.via s.p.lift s.p.lift_one s.p.lift_mul
    s.p.dtL_lift s.p.dxL_lift s.p.daL_lift s.p.dtL_mul s.p.dxL_mul s.p.daL_mul s.p.dtL_dxL

lemma round : s.p.Round s.p.dom s.w where
  R := .of_eq s.base_right.da_R
  Z := .of_eq s.base_right.da_Z
  nr := .of_eq s.base_right.da_nr
  nz := .of_eq s.base_right.da_nz

lemma static : s.p.Static s.p.dom s.w where
  R := .of_eq s.base_right.dt_R
  Z := .of_eq s.base_right.dt_Z
  nr := .of_eq s.base_right.dt_nr
  nz := .of_eq s.base_right.dt_nz

lemma layer_div (x a) :
    s.layer.div x a = s.p.dxL x + s.p.lift (s.ri * s.base.ex) * x +
      s.p.lift s.ri * s.p.daL a := by
  unfold Sheet.div Sheet.ex
  rw [Page.lift_mul]
  change s.p.dxL x + s.p.lift s.ri * s.p.dxL (s.p.lift s.w.R) * x + _ = _
  rw [Page.dxL_lift]
  rfl

lemma div_mount (x a) :
    s.layer.div (s.p.mount x) (s.p.mount a) = s.p.mount (s.layer.div x a) := by
  rw [s.layer_div, s.layer_div, Page.dxL_mount, Page.daL_mount, map_add, map_add,
    Page.mount_lift_mul, Page.mount_lift_mul]

lemma div_total (x a) :
    s.base.div (s.p.total x) (s.p.total a) = s.p.total (s.layer.div x a) := by
  rw [s.layer_div, map_add, map_add, Page.total_lift_mul, Page.total_lift_mul,
    ← Page.dx_total, ← Page.da_total]
  rfl

lemma velocity_motion (f : Film s.L) :
    s.p.velocity s.w f =
      s.layer.motion f.h (s.p.dtL f.h + f.w * s.p.dq f.h) f.u f.v := by
  have comp {g n} (dt : s.p.dtL g = s.p.dtL f.h * n)
      (dq : s.p.dq g = s.p.dq f.h * n) :
      s.p.D f g = (s.p.dtL f.h + f.w * s.p.dq f.h) * n +
        f.u * s.p.dxL g + f.v * s.p.daL g := by
    rw [Page.D, dt, dq]
    ring
  exact Prod.ext (comp (s.layer_right.dt_r f.h) (s.p.dq_r s.w f.h))
    (Prod.ext (comp (s.layer_right.dt_z f.h) (s.p.dq_z s.w f.h)) rfl)

lemma kin_iff (h v) :
    s.p.Base s.p.dom (s.p.kin s.w h v) 0 ↔
      s.base.flux h v = s.base.sig h * s.p.dt h := by
  have ext : ∀ f, s.p.Base s.p.dom f 0 ↔ f = 0 := fun _ => ⟨s.p.extB, .of_eq⟩
  rw [ext, s.p.extB (s.static.kin s.p.patch_dom h v),
    s.p.extB (s.static.dt_area s.p.patch_dom h),
    sub_eq_zero, s.base_right.flux_eq, s.base_right.sig_eq, mul_assoc,
    s.base_right.unit_ri.mul_right_inj]

end Setup

variable {s : Setup}
namespace Scene

variable (z : Scene s)

structure Small : Prop where
  hi : ‖z.hi‖ < Column.reach
  h : ‖z.h‖ < Column.reach
  ho : ‖z.ho‖ < Column.reach
  ui : s.base.Upright z.hi
  uh : s.layer.Upright z.h
  uo : s.base.Upright z.ho

/-- Volume constraint via height derivative within strips + joining. -/
structure Vol : Prop where
  height : s.p.Joins s.p.dom z.hi z.h z.ho
  vol : s.p.Layer s.p.dom
    ((s.p.wall s.w).jac s.p.dxL z.h * s.p.dq z.h) (s.p.pitch * z.film.m)

/-- Kinematics in Chronicle equations. -/
structure Kin : Prop extends z.Vol where
  mass : s.p.Layer s.p.dom (s.p.continuity z.film) 0
  vel : s.p.velocity s.w z.film = z.u
  inner : s.p.Base s.p.dom (s.p.kin s.w z.hi (z.edge .inner)) 0
  outer : s.p.Base s.p.dom (s.p.kin s.w z.ho (z.edge .outer)) 0

/-- Volume constraint in normalized primitives. -/
structure Volume : Prop where
  volume : s.layer.area z.h = s.p.lift (s.base.area z.hi) + s.p.mount z.m
  volumeO : s.base.area z.ho = s.base.area z.hi + s.p.total z.m

/-- Flux balance with incident still included. -/
structure Balanced : Prop where
  layer : s.layer.flux z.h z.u =
    s.p.lift z.source - s.layer.div (s.p.mount (z.m * z.vx)) (s.p.mount (z.m * z.va))
  outer : s.base.flux z.ho (z.edge .outer) =
    z.source - s.base.div (s.p.total (z.m * z.vx)) (s.p.total (z.m * z.va))

structure Moves : Prop where
  mass : s.p.dtL z.m = z.rateM
  dtHi : s.p.dt z.hi = z.rateHi
  dtH : s.p.dtL z.h = z.rateH
  dtHo : s.p.dt z.ho = z.rateHo

variable [s.Rail]

lemma vol_of_short (short : s.p.Short s.p.dom z.hi z.h z.ho) : z.Vol ↔ z.Volume := by
  have w : z.Vol ↔ s.p.Rises s.p.dom (s.w.area s.p.dx z.hi)
      ((s.p.wall s.w).area s.p.dxL z.h) (s.w.area s.p.dx z.ho) (s.p.lift s.w.R * z.m) := by
    rw [← Page.volume Set.Subset.rfl Setup.Rail.shape short]
    exact ⟨fun h => ⟨h.height, h.vol⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [w, Page.Rises]
  have el : ∀ f g, s.p.Layer s.p.dom f g ↔ s.layer.ri * f = s.layer.ri * g := by
    intro f g
    rw [s.layer_right.unit_ri.mul_right_inj]
    exact ⟨s.p.extL, fun h => .of_eq h⟩
  have eb : ∀ f g, s.p.Base s.p.dom f g ↔ s.base.ri * f = s.base.ri * g := by
    intro f g
    rw [s.base_right.unit_ri.mul_right_inj]
    exact ⟨s.p.extB, fun h => .of_eq h⟩
  have lift_ri (f) : s.layer.ri * s.p.lift f = s.p.lift (s.base.ri * f) :=
    (s.p.lift_mul ..).symm
  rw [el, eb, mul_add, mul_add, Page.mount_lift_mul, Page.total_lift_mul,
    lift_ri, show s.p.lift s.w.R = s.layer.w.R from rfl, s.layer_right.ri_R, s.base_right.ri_R]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.volume, h.volumeO⟩⟩

lemma vol_iff (hz : z.Small) : z.Vol ↔ z.Volume := by
  have short : s.p.Short s.p.dom z.hi z.h z.ho :=
    Page.short_of_norm (hz.hi.trans Column.reach_lt_one)
      (hz.h.trans Column.reach_lt_one) (hz.ho.trans Column.reach_lt_one)
  exact z.vol_of_short short

lemma vol_scaled (hv : z.Vol) :
    s.layer.sig z.h * s.p.dq z.h = s.p.pitch * z.m := by
  rw [s.layer_right.sig_eq, mul_assoc]
  have e : s.layer.w.jac s.layer.dx z.h * s.p.dq z.h =
      s.p.pitch * (s.layer.w.R * z.m) := s.p.extL hv.vol
  rw [e, mul_left_comm, s.layer_right.ri_R]

lemma mass_iff : s.p.Layer s.p.dom (s.p.continuity z.film) 0 ↔ s.p.dtL z.m = z.rateM := by
  have e : s.layer.ri * s.p.continuity z.film = s.p.dtL z.m - z.rateM := by
    have ha : s.layer.w.R * (z.m * z.spin) = z.m * z.va := by
      rw [mul_left_comm, spin, s.layer_right.R_ri]
    have hR : s.p.dq s.layer.w.R = 0 := s.p.dq_lift _
    change s.layer.ri * (s.layer.dt (s.layer.w.R * z.m) +
      s.layer.dx ((s.layer.w.R * z.m) * z.vx) + s.layer.da ((s.layer.w.R * z.m) * z.spin) +
      s.p.dq ((s.layer.w.R * z.m) * z.drift)) = s.layer.dt z.m - z.rateM
    rw [s.layer_right.dt_mul, s.layer_right.dt_R, zero_mul, zero_add,
      mul_assoc _ _ z.vx, mul_assoc _ _ z.spin, ha,
      mul_assoc _ _ z.drift, Page.dq_mul, hR, zero_mul, zero_add, mul_add, s.layer_right.ri_R,
      add_assoc, mul_add, s.layer_right.ri_R, rateM, s.layer_right.div_eq]
    abel
  rw [← sub_eq_zero, ← e, s.layer_right.unit_ri.mul_right_eq_zero]
  exact ⟨s.p.extL, fun h => .of_eq h⟩

lemma source_iff (hz : z.Small) :
    s.p.Base s.p.dom (s.p.kin s.w z.hi (z.edge .inner)) 0 ↔ s.p.dt z.hi = z.rateHi := by
  rw [s.kin_iff, rateHi, hz.ui.eq_inv_mul_iff]
  exact eq_comm

lemma evolve_iff (hz : z.Small)
    (hm : s.p.dtL z.m = z.rateM) (hi : s.p.dt z.hi = z.rateHi) :
    z.Moves ↔
      s.p.dtL (s.layer.area z.h) = s.p.dtL (s.p.lift (s.base.area z.hi) + s.p.mount z.m) ∧
      s.p.dt (s.base.area z.ho) = s.p.dt (s.base.area z.hi + s.p.total z.m) := by
  have h : s.p.dtL (s.layer.area z.h) = s.layer.sig z.h * s.p.dtL z.h :=
    s.layer_right.dt_area _
  have b (x) : s.p.dt (s.base.area x) = s.base.sig x * s.p.dt x :=
    s.base_right.dt_area _
  have b' : s.base.sig z.hi * s.p.dt z.hi = z.source := hz.ui.eq_inv_mul_iff.mp hi
  rw [map_add, map_add, Page.dtL_lift, Page.dtL_mount, Page.dt_total, hm,
    h, b, b, b', ← hz.uh.eq_inv_mul_iff, ← hz.uo.eq_inv_mul_iff]
  exact ⟨fun h => ⟨h.dtH, h.dtHo⟩, fun h => ⟨hm, hi, h.1, h.2⟩⟩

lemma balance_iff (hz : z.Small) (hq : s.p.Quiet s.p.dom z.drift)
    (hv : z.Vol) (hm : z.Moves) :
    z.Balanced ↔
      s.p.velocity s.w z.film = z.u ∧
      s.p.Base s.p.dom (s.p.kin s.w z.ho (z.edge .outer)) 0 := by
  obtain ⟨ha, hb⟩ := (hq.mul_left z.m).mount Set.Subset.rfl
  have hl : s.layer.sig z.h * (s.p.dtL z.h + z.drift * s.p.dq z.h) =
      s.p.lift z.source - s.layer.div (s.p.mount (z.m * z.vx)) (s.p.mount (z.m * z.va)) := by
    rw [mul_add, hz.uh.eq_inv_mul_iff.mp hm.dtH, rateM, map_sub, map_neg,
      s.p.extL ha, mul_left_comm _ z.drift (s.p.dq _), z.vol_scaled hv, s.div_mount]
    ring
  rw [s.kin_iff, hz.uo.eq_inv_mul_iff.mp hm.dtHo, rateM, map_sub, map_neg, s.p.extB hb,
    sub_zero, ← sub_eq_add_neg, ← s.div_total, s.velocity_motion]
  have he := s.layer_right.motion_eq hz.uh (s.p.dtL z.h + z.drift * s.p.dq z.h) z.u
  rw [hl] at he
  exact ⟨fun h => ⟨he.mpr h.layer, h.outer⟩, fun h => ⟨he.mp h.1, h.2⟩⟩

theorem kin_iff (hz : z.Small) (hq : s.p.Quiet s.p.dom z.drift) :
    z.Kin ↔ z.Volume ∧ z.Moves ∧ z.Balanced := by
  constructor
  · intro h
    have hv := (z.vol_iff hz).mp h.toVol
    have hm : z.Moves := (z.evolve_iff hz (z.mass_iff.mp h.mass)
      ((z.source_iff hz).mp h.inner)).mpr ⟨congrArg _ hv.volume, congrArg _ hv.volumeO⟩
    exact ⟨hv, hm, (z.balance_iff hz hq h.toVol hm).mpr ⟨h.vel, h.outer⟩⟩
  · rintro ⟨hv, hm, hb⟩
    have hv' := (z.vol_iff hz).mpr hv
    obtain ⟨h, h'⟩ := (z.balance_iff hz hq hv' hm).mp hb
    exact ⟨hv', z.mass_iff.mpr hm.mass, h, (z.source_iff hz).mpr hm.dtHi, h'⟩

end Scene

end

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
