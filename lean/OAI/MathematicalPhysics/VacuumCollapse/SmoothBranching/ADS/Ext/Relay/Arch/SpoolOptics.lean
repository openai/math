module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolTorque
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolFlight
public import Mathlib.Tactic.ScopedNS

/-!
# Arch launches: through the lenses

Use all the ingredients. Lines and pendant are ready, and columns
inform the purpose-built calibration data of the fringe. Now we
activate it on a label band, adapt to the normalized screen of the
service API, and run the torque test.

Also verifies gradient closeness, an exact pullback up to a small
longitude component, and includes final assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Probe ZoomCalc.ZDiff KArith Ultra.Auction

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

open Geod.Round Tally Lookout Turnover

open ZoomCalc.Cart hiding uIcc
open ZoomCalc.BigZ

variable [Zoom]

/-! ## Gradient closeness -/

theorem tile_pull (b : Spool K) (a) (h : (b.guide.jac a).det ≠ 0) :
    (b.guide.jac a)ᵀ *ᵥ b.grad a = fun j => difZ b.fringe.tile a.1 (Wing.unit j).1 := by
  rw [Spool.grad,Matrix.mulVec_mulVec,← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.transpose_one,Matrix.one_mulVec]

theorem ride_pull [ShootAPI] {h w d a} (p : Guide.Ready h w d a) :
    (d.jac a)ᵀ *ᵥ (d.ride a).2 = fun j => d.j a.1 ⬝ᵥ (Wing.unit j).1 := by
  funext j
  change (d.jac a).col j ⬝ᵥ _ = _
  rw [guide_J,dotProduct_comm,p.ride_pull]

theorem shear_preserves (c : K) (w) :
    (shear w)ᵀ *ᵥ Pi.single 1 c = Pi.single 1 c := by
  funext j
  change (shear w)ᵀ j ⬝ᵥ Pi.single 1 c = _
  simp [shear, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem undo_shear {A J : Mat4 K} {w c} {v : K4}
    (hne : A.det ≠ 0) (hJ : J.det ≠ 0) (h : A = J * shear w)
    (he : Aᵀ *ᵥ v = Pi.single 1 c) :
    v = J⁻¹ᵀ *ᵥ Pi.single 1 c := by
  have inj : Function.Injective Aᵀ.mulVec := by
    rwa [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_transpose, isUnit_iff_ne_zero]
  apply inj
  rw [he,h,Matrix.mulVec_mulVec,← Matrix.transpose_mul,← mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ),one_mul,shear_preserves]

theorem unit_slip (c : K) (j) :
    c * (Wing.unit j).1 1 = (Pi.single 1 c : K4) j := by
  fin_cases j <;> simp [Wing.unit]

variable [Request] [Design] [Block]

namespace Loom
variable [GenericTheory] [AxK.Theory] [ArcTheory] [ShootAPI]
variable (r : Loom) {g : Background K} (hf : r.Aloft g) {a} (ha : r.tests a)
include hf ha

theorem determinant :
    |((r.clamp g).jac a).det| ∈ Icc (r.f.d^s 612) (r.f.d^s 612)⁻¹ := by
  have hl := r.active_here ha.1
  have h := hf.drift (r.tests_run ha)
  rw [r.clamp_J g ha.1,r.P_eq hf.season h.runs,Matrix.det_mul,shear_det,r.shear_last hl,abs_mul]
  rodprobe r.h.ruler [h.det,h.J_size,r.stretch_bounds hl]

theorem determinant_ne : ((r.clamp g).jac a).det ≠ 0 := by
  rw [← abs_pos]
  rodprobe r.h.ruler [r.determinant hf ha]
def defect (r : Loom) (g : Background K) (a : Coord K) :=
  r.w.χ (a.1 2) • (r.spool g).grad a - ((r.clamp g).ride a).2

theorem signed_pull :
    ((r.clamp g).jac a)ᵀ *ᵥ r.defect g a = Pi.single 1 (r.w.slip (a.1 2)) := by
  have d := r.determinant_ne hf ha
  obtain ⟨_,_,p⟩ := r.clamp_prepared hf.season ha
  rw [defect,Matrix.mulVec_sub,Matrix.mulVec_smul,ride_pull p]
  have e : ((r.clamp g).jac a)ᵀ *ᵥ (r.spool g).grad a = fun j => difZ r.w.tile a.1 (Wing.unit j).1 :=
    tile_pull (r.spool g) a d
  rw [e]
  funext j
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,r.slope_dot g ha.1,
    r.slide_dif ha.1,slide,← unit_slip]
  ring

theorem close : size (r.defect g a) ≤ r.f.d ^ s 624 := by
  have h := hf.drift (r.tests_run ha)
  have d : (r.J g (r.align a)).det ≠ 0 := by
    rw [← abs_pos]
    rodprobe r.h.ruler [h.det]
  rw [undo_shear (r.determinant_ne hf ha) d
    ((r.clamp_J g ha.1).trans (r.P_eq hf.season h.runs)) (r.signed_pull hf ha)]
  apply (size_mulVec_le ..).trans
  rw [size_single,size_transpose]
  rodprobe r.h.ruler [h.J_inv,r.slip_bound ha.1]

end Loom

/-! ## One light ray -/

structure Strip extends Loom where
  g : Background K
  flight : toRack.Aloft g
  l : Launch K
  strip : toLoom.active l

namespace Strip
variable (r : Strip)

def shaft : Shaft :=
  ⟨r.clamp r.g,r.fringe r.g,r.l,r.f.width,r.lever r.g r.l⟩

theorem lo : r.shaft.lo = r.pair r.g r.l := by
  have e : r.shaft.f.bias r.shaft.ℓ = 0 := rfl
  rw [Shaft.lo,Shaft.leafV,e,smul_zero,sub_zero]
  rfl

theorem q :
    (r.spool r.g).q r.l = Chirp.q r.shaft.lo r.mass := by
  change Chirp.q (r.pair r.g (r.narrow r.l)) r.mass = _
  rw [r.lo,r.narrow_fixed r.strip]

theorem p :
    (r.spool r.g).p r.l = Chirp.p r.shaft.lo r.mass r.pitch := by
  change Chirp.p (r.pair r.g (r.narrow r.l)) r.mass r.pitch = _
  rw [r.lo,r.narrow_fixed r.strip]

theorem tv : r.shaft.tv = r.throw r.g r.l := r.tile_v r.g r.strip

theorem thin_label : |r.l 2| ≤ r.f.range := r.active_range r.strip

theorem platform : r.toRack.here r.l := r.active_here r.strip

theorem season : r.Season r.g := r.flight.season

theorem longitudinal : (r.clamp r.g).j r.l 0 ∈ Icc 0.9 1.1 := by
  rw [r.clamp_j r.g r.strip]
  change r.factor r.l * 1 ∈ _
  rodprobe r.h.ruler [r.factor_bounds r.l]

theorem ju : (r.clamp r.g).j r.l ⬝ᵥ r.f.width = 0 := by
  rw [r.clamp_j r.g r.strip,r.paint_dot]
  simp [Forge.width]

theorem jv : (r.clamp r.g).j r.l ⬝ᵥ r.lever r.g r.l = 0 := by
  rw [r.clamp_j r.g r.strip,r.paint_dot]
  simp [Loom.lever,Band.lever]

theorem width_ne : r.f.width ≠ 0 := by
  intro e
  have : r.f.width 2 ≠ 0 := by
    change r.f.μ⁻¹ ≠ 0
    rodprobe (unfold := [Forge.μ]) r.h.ruler
  exact this (congrFun e 2)

-- Mark the usable times (s variable).

def admits (y : K) := r.tests (r.l,y)

theorem origin [GenericTheory] : r.admits 0 :=
  ⟨r.strip,(r.hinge_run r.thin_label).2⟩

variable [GenericTheory] [AxK.Theory] [ArcTheory] [ShootAPI] [MatchAPI]

theorem tile : r.f.d^s 626 ≤ |r.shaft.tv| := by
  rw [r.tv]
  rodprobe r.h.ruler [r.throw_lower r.flight r.thin_label]

theorem axes : r.shaft.Axes :=
  ⟨(lt_of_lt_of_le (by karith) r.longitudinal.1).ne',
    r.ju,r.jv,r.tile_u r.strip,r.width_ne,by rw [← abs_pos]; rodprobe r.h.ruler [r.tile]⟩

omit [MatchAPI] in
theorem basis : size r.shaft.lo ≤ (r.f.d^s 612)⁻¹ := by
  rw [r.lo,size_matrix_le_iff,Loom.pair,tails]
  intro i j
  fin_cases j <;> fin_cases i <;> simp [Forge.width]
  all_goals rodprobe (unfold := [Forge.μ]) r.h.ruler [r.lever_bound r.flight r.thin_label]

theorem ticket {y} (hy : r.admits y) : r.Ticket r.shaft y where
  ready := by
    obtain ⟨_,_,a,b⟩ := r.prepared r.flight hy
    exact ⟨_,_,a,b,r.axes⟩
  jac := r.determinant r.flight hy
  j := r.longitudinal
  basis := r.basis
  det := by rw [r.lo]; exact r.pair_lower r.flight r.thin_label
  tile := r.tile
  tilt := r.tilt_lb r.g r.strip
  metric := by
    let x := (r.clamp r.g).Z (r.l,y)
    have p : x ∈ band := by
      unfold x Guide.Z
      rw [(r.ray r.season hy).1]
      exact r.fly_band r.season (r.covers_run (r.tests_run hy))
    obtain ⟨a,b⟩ := abs_le.mp (r.slate r.season p).det
    change (r.g x).det ∈ _
    constructor <;> karith [a,b]

/-! ## Focus -/

theorem ride_hol {y} (hy : r.admits y) : HolAt (r.clamp r.g).ride (r.l,y) := by
  obtain ⟨_,_,p⟩ := (r.ticket hy).ready
  exact Rack.hol_ride (d := r.clamp r.g) p.guide

omit [GenericTheory] [MatchAPI] [ShootAPI] [AxK.Theory] in
theorem position {y} (h : HolAt (r.clamp r.g).ride (r.l,y)) (v) :
    (difZ (r.clamp r.g).ride (r.l,y) v).1 = difZ (r.paint r.g).Z (r.l,y) v := by
  rw [← r.clamp_dif (a := (r.l,y)) r.g r.strip]
  exact (h.difZ_fst v).symm

omit [GenericTheory] [MatchAPI] [ShootAPI] [AxK.Theory] in
theorem squared {y} (h : HolAt (r.clamp r.g).ride (r.l,y)) :
    r.shaft.C y 1 1 = r.length r.g r.l y := by
  have n : (r.shaft.N y).1 = difZ (r.paint r.g).Z (r.l,y) (r.lever r.g r.l,0) :=
    r.position h _
  have g : r.shaft.g y = r.g ((r.paint r.g).Z (r.l,y)) := by
    change r.g (((r.clamp r.g).ride (r.l,y)).1) = _
    rw [r.clamp_ride (a := (r.l,y)) r.g r.strip]; rfl
  change Geod.bil (r.shaft.g y) (r.shaft.N y).1 (r.shaft.N y).1 = _
  rw [g,n]; rfl

section
omit [Request] [Design] [Block] [GenericTheory] [ShootAPI] [MatchAPI] [AxK.Theory]

theorem diagonal {f : K → Mat2 K} (hf : HolAt f 0) :
    difZ (fun y => f y 1 1) 0 1 = difZ f 0 1 1 1 := by
  zdiff [hf]

omit [ArcTheory] in
private theorem cancel {a b c : K} (hc : c ≠ 0) :
    a - 2 * (c * (b + ((a/2 - b*c)/c^2)*c)) = 0 := by
  field_simp
  ring
end

theorem dif_length [ShaftAPI] :
    difZ r.shaft.C 0 1 1 1 = difZ (r.length r.g r.l) 0 1 := by
  obtain ⟨_,_,p⟩ := (r.ticket r.origin).ready
  rw [← diagonal p.frame.hol_c]
  have e : HolAt (fun y : K => (r.l,y)) 0 := by zdiff
  exact difZ_congr ((e.contAtZ.tendsto.eventually (r.ride_hol r.origin).eventually).mono
    fun _ h => r.squared h) 1

theorem rate [ShaftAPI] : difZ r.shaft.G 0 1 1 1 = 0 := by
  obtain ⟨_,_,p⟩ := (r.ticket r.origin).ready
  have e : difZ r.shaft.f.tilt r.shaft.ℓ r.shaft.v =
      difZ r.w.χ (r.l 2) (r.lever r.g r.l 2) := r.tilt_dif ..
  have f : r.shaft.f.focus r.shaft.ℓ = r.setting r.g r.l := by
    change r.setting r.g (r.narrow r.l) = _
    rw [r.narrow_fixed r.strip]
  rw [p.initial.rate,r.dif_length,Shaft.kappa,e,f,r.setting_eq,← r.tv]
  exact cancel r.axes.tv_ne

end Strip

omit [Request] [Design] [Block] in
/-- Vanishing rate in launch time gives vanishing radial pairing
(position and covariant momentum) in the screen time. -/
theorem focus_of_rate [ArcTheory] (o : Screen) (t : o.Torque 0)
    (w : ∀ y, o.weight (y,0) = 1/9) (h : HolAt o.time 0) (z : o.time 0 = 0)
    (g : HolAt o.G 0) (p : difZ o.G 0 1 1 1 = 0) :
    o.xv 0 ⬝ᵥ o.cov o.xv 0 = 0 := by
  have g' : HolAt o.G (o.time 0) := z.symm ▸ g
  have f : o.weightedGram = fun y => (1/9 : K) • o.G (o.time y) :=
    funext fun y => by rw [Screen.weightedGram,w]
  have e : difZ o.weightedGram 0 1 1 1 = 0 := by
    rw [f,(g'.comp h).difZ_const_smul,g'.difZ_comp h,z,
      show difZ o.time 0 1 = o.pace 0 • 1 by rw [smul_eq_mul,mul_one]; rfl,
      g.difZ_dir_smul,Matrix.smul_apply,Matrix.smul_apply,p,smul_zero,smul_zero]
  rw [t.dif,Matrix.smul_apply,smul_eq_mul,mul_eq_zero] at e
  have e' := e.resolve_left (by karith)
  simpa [Matrix.mul_apply,Screen.leaf,Screen.momenta,cols,dotProduct,Fin.sum_univ_two] using e'

/-! ## Angle service -/

namespace Strip
variable (r : Strip)

-- y in calibrated affine parameter, view y in line parameter from
-- turn, τ in screen parameter from hinge. b converts the latter two.

def view (y : K) := r.i.hinge + r.stretch r.l * y
abbrev b := r.lam r.g r.l
abbrev τ (y) := r.count r.b (r.view y)
def speed := r.stretch r.l * r.b

def scope : Screen := Round.screen r.f.S r.shaft (r.node r.g r.l) r.speed

theorem mark (y) : r.τ y = r.speed * y := by
  unfold τ Rack.count view speed
  rw [add_sub_cancel_left,mul_left_comm,← mul_assoc]

theorem stretch_pos : 0 < r.stretch r.l :=
  lt_of_lt_of_le (by karith) (r.stretch_bounds r.platform).1

theorem holds {y} (hy : r.admits y) : r.view y ∈ r.f.runway := hy.2

theorem span_view {t} (ht : t ∈ r.f.runway) : ∃ y, r.admits y ∧ r.view y = t := by
  let y := (t-r.i.hinge)/r.stretch r.l
  have e : r.view y = t := by rw [view, mul_div_cancel₀ _ r.stretch_pos.ne',add_sub_cancel]
  exact ⟨y,⟨r.strip,show r.view y ∈ _ from e.symm ▸ ht⟩,e⟩

variable [GenericTheory]

theorem subtime {y z} (hy : r.admits y) (hz : z ∈ uIcc 0 y) : r.admits z := by
  have m : MonotoneOn r.view (uIcc 0 y) := fun _ _ _ _ h =>
    add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h r.stretch_pos.le)
  exact ⟨r.strip, ordConnected_Icc.uIcc_subset (r.holds r.origin) (r.holds hy)
    (m.image_uIcc_subset ⟨_,hz,rfl⟩)⟩

variable [AxK.Theory] [ArcTheory]

theorem speed_ne : r.speed ≠ 0 :=
  mul_ne_zero r.stretch_pos.ne' (r.lam_ne r.platform r.season)

theorem running : sign r.σ * r.b ∈ Icc 0.989 1.011 := r.lam_signed r.platform r.season

theorem time (y) : r.scope.time (r.τ y) = y := by
  rw [r.mark]
  exact mul_div_cancel_left₀ _ r.speed_ne

theorem pace (t) : sign r.σ * r.scope.pace t ∈ Icc 1 3 := by
  have e : r.scope.pace t = 1 / r.speed := by
    change difZ (fun y => y / r.speed) t 1 = _
    zdiff
  have h : sign r.σ * (1/r.speed) = 1/(sign r.σ * r.speed) := by
    generalize r.σ = i
    cases i <;> simp [sign]
  rw [e,h,speed,mul_left_comm]
  rodprobe r.h.ruler [r.stretch_bounds r.platform,r.running]

variable [ShootAPI] [MatchAPI]

theorem clock_ticket {y} (hy : r.admits y) :
    ∃ h w, r.shaft.Ready h w (r.scope.time (r.τ y)) := by
  rw [r.time]; exact (r.ticket hy).ready

theorem angle {y} (hy : r.admits y) :
    Angle r.f.S r.g r.scope (r.node r.g r.l) (r.τ y) (r.f.m^994) := by
  obtain ⟨_,_,h⟩ := r.clock_ticket hy
  have t : |r.τ y| ≤ 4 :=
    r.tick_bound (a := r.align (r.l,y)) r.season (r.covers_run (r.tests_run hy))
  exact (r.season.medium.2.angle (a := r.shaft)
    (r.seed r.platform r.season) t rfl r.speed_ne
    (r.clamp_fit r.season r.strip).launch.1 h).1

theorem placed {y} (hy : r.admits y) : r.scope.Placed (r.τ y) :=
  (r.angle hy).carries.1 _ right_mem_uIcc

theorem projected {y} (hy : r.admits y) (u : Launch K) :
    coords r.f.S r.g (sail r.g (r.node r.g r.l) (r.τ y))
      (difZ (r.clamp r.g).ride (r.l,y) (u,0)).1 =
      r.column r.g (r.align (r.l,y)) u := by
  rw [r.position (r.ride_hol hy)]
  exact r.paint_screen r.season (r.tests_run hy) (u,0)

theorem bright {y} (hy : r.admits y) :
    r.Bright (r.view y) (r.scope.xu (r.τ y)) := by
  have e := (mem_of_mem_nhdsZ (r.angle hy).columns).1
  rw [r.time] at e
  rw [e.trans (r.projected hy r.f.width)]
  exact (r.flight.drift (r.tests_run hy)).bright

variable [ScreenAPI]

theorem facts {y} (hy : r.admits y) : r.scope.Facts (r.τ y) := by
  obtain ⟨_,_,p⟩ := r.clock_ticket hy
  exact (r.placed hy).facts p

theorem launch_xv : r.scope.xv 0 = r.foot r.g r.l := by
  have e := (mem_of_mem_nhdsZ (r.angle r.origin).columns).2.1
  rw [r.time] at e
  have h := ((r.facts r.origin).at_launch (r.time 0)).trans
    (e.trans (r.projected r.origin (r.lever r.g r.l)))
  rw [r.mark,mul_zero] at h
  exact h

theorem torque {y} (hy : r.admits y) : r.scope.Torque (r.τ y) := by
  obtain ⟨_,_,p⟩ := r.clock_ticket hy
  exact (r.placed hy).torque p

theorem torque_zero : r.scope.Torque 0 := by
  simpa only [r.mark,mul_zero] using r.torque r.origin

variable [ShaftAPI]

theorem focus : r.scope.xv 0 ⬝ᵥ r.scope.cov r.scope.xv 0 = 0 := by
  have hol := (r.placed r.origin).hol_time
  have z := r.time 0
  rw [r.mark,mul_zero] at hol z
  obtain ⟨_,_,p⟩ := (r.ticket r.origin).ready
  exact focus_of_rate _ r.torque_zero (fun _ => rfl) hol z p.frame.hol_gram r.rate

theorem picture : r.Picture r.b r.scope where
  speed := r.running
  bright t ht := by obtain ⟨_,h,rfl⟩ := r.span_view ht; exact r.bright h
  foot := by rw [r.launch_xv]; exact r.foot_bounds r.flight r.thin_label
  u t ht := by obtain ⟨_,h,rfl⟩ := r.span_view ht; exact (r.angle h).u
  v t ht := by obtain ⟨_,h,rfl⟩ := r.span_view ht; exact (r.angle h).v
  metric t ht := by
    obtain ⟨_,h,rfl⟩ := r.span_view ht
    have a := r.angle h
    exact ⟨a.metric,a.rate,a.cross⟩
  hol t ht := by obtain ⟨_,h,rfl⟩ := r.span_view ht; exact (r.facts h).u.hol_x
  symm := r.torque_zero.symmetric
  focus := r.focus

variable [ElemTheory]

theorem exposure {y} (hy : r.admits y) : r.Exposure r.shaft y := by
  rw [← r.time y]
  exact r.picture.expose (r.holds hy) (r.torque hy) (r.facts hy) rfl (r.pace _)

theorem lit {y} (hy : r.admits y) : r.Lit r.shaft y where
  prefix_ok _ hz := ⟨r.ticket (r.subtime hy hz),r.exposure (r.subtime hy hz)⟩

variable [LensTheory] [IntegrationTheory]

theorem optics {y} (hy : r.admits y) :
    r.f.Optics (r.spool r.g) r.dw (r.l,y) :=
  (r.lit hy).optics (q := (r.spool r.g).q) (p := (r.spool r.g).p) r.q r.p

end Strip

/-! ## Assembly -/

variable [GenericTheory] [AxK.Theory] [ArcTheory] [ElemTheory]
variable [Geod.Theory] [ScreenTheory] [LensTheory] [IntegrationTheory]

theorem Loom.tension (r : Loom) {g a} (hf : r.Aloft g) (ha : r.tests a) :
    r.f.Tension r.i r.σ g r.w r.dw a where
  optics := Strip.optics ⟨r,g,hf,a.1,ha.1⟩ (y := a.2) ha
  stretch := r.stretch_bounds (r.active_here ha.1)
  ray := r.ray hf.season ha
  close := r.close hf ha
  det := (r.determinant hf ha).1

variable [TransferTheory] [FilterTheory]

attribute [local price_def] Forge.fee Forge.Room Rack.toll

theorem Rack.usable (r : Rack) : r.f.Usable r.dw r.C r.E r.i r.σ where
  flight := r.flight
  move hg hg' ha := r.move hg hg' (r.covers_run ha)
  lifts hc := (r.lifts hc).mono (fun _ h => r.inside_run h)
  width hc hr ha := r.width hc hr (r.inside_run ha)
  echo {σ' g g' a t z} hg hg' ha := r.echo (b := σ') (t := t) (z := z)
    hg hg' (r.inside_run ha)
  renders {u h g τ p g'} hg hw hr ht hp hm := by
    have k : r.toll u ≤ h := by price [hr,r.h.now]
    exact (r.renders (r.printed_side hp) hg hw hm k ht).mono (fun _ ha => r.inside_run ha)
  tension {g w a} hg hw := Loom.tension ⟨r,w,hw⟩ (r.aloft hg)
  tensionWide {G w u h v a} hc hw hr ha :=
    Loom.ready ⟨r,w,hw⟩ hc (r.aloft (hc.at_each v)) ha hr
  global {G w u h} hc hw :=
    Loom.wide ⟨r,w,hw⟩ hc (fun v => r.aloft (hc.at_each v))
  localize {σ' g g' w t z l} hg hg' hw :=
    Loom.localized ⟨r,w,hw⟩ (b := σ') (t := t) (z := z) (l := l) hg hg'

omit [Zoom] [Request] [Design] [Block] in
theorem provideSpool : SpoolTheory where
  usable := by
    intro _ _ _ _ f dw C E h i σ
    exact Rack.usable ⟨f,dw,C,E,h,i,σ⟩
  completes := by
    intro _ _ _
    refine ⟨Loom.Raw.finish, ?_⟩
    intro _ f dw C E g w u h hr hg hu room hw τ i p w' g' k ht hp hb hm hk σ
    let r : Loom := ⟨⟨f,dw,C,E,hr,i,σ⟩,w,hw⟩
    exact r.renders (r.aloft hg) hu room ht (r.printed_side hp) hb hm hk

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Arch.provideSpool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
