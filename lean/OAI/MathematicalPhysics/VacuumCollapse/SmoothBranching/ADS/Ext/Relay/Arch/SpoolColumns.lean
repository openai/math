module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.SpoolWidth

/-!
# Calibration and arch columns

Here we exploit the flight estimates for the line congruence (the
`Aloft` hypothesis).

* Compare line and core columns in the screen. This transfers the
  bright margins even when the angular component is extremely small.
* Pass to painted rays. In the screen, an affine-time correction
  disappears; in chart Jacobians, it is only a shear.
* Bound both lever components needed later: upper bound on its
  size, and lower bound on its longitude component. For the latter
  we use that its screen image, designed to be nearly radial,
  makes a definite angle with the width column.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Probe ZoomCalc.ZDiff KArith

open Ultra Set ZoomCalc AxK Geod DSL
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

open Geod.Round Tally Lookout Turnover

variable [Request] [Design] [Block] [Zoom]
open ZoomCalc.Cart hiding uIcc
open ZoomCalc.BigZ

section
omit [Request] [Design] [Block]

/-! ## Jacobians -/

theorem unit_cast (i : Fin 3) : Wing.unit i.castSucc = (Pi.single i 1,0) := by
  refine Prod.ext (funext fun j => ?_) ((ite_eq_right (Ne.symm (Fin.castSucc_ne_last i))))
  simp [Wing.unit,Pi.single_apply]

theorem unit_last : Wing.unit (Fin.last 3) = (0,1) :=
  Prod.ext (funext (fun j => ite_eq_right (Fin.castSucc_ne_last j))) rfl

theorem unit_sum (v : K4) :
    ∑ i, v i • Wing.unit i = Geod.unpack v := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp [Wing.unit,Geod.unpack,Prod.fst_sum]
  · simp [Wing.unit,Geod.unpack,Prod.snd_sum]

theorem unpack_pack (x : Launch K) (t : K) :
    Geod.unpack (Geod.pack x t) = (x,t) :=
  Prod.ext (funext (packed_cast x t)) (packed_last x t)

theorem guide_J (d : Guide K) (a) (i) :
    (d.jac a).col i = difZ d.Z a (Wing.unit i) := by
  unfold Guide.jac
  induction i using Fin.lastCases with
  | last => rw [col_basis_last,unit_last]; rfl
  | cast j => rw [col_basis_cast,unit_cast]

theorem col_entry (M : Mat4 K) (i j) : M.col j i = M i j := rfl

theorem jac_mv [ArcTheory] {f : Coord K → K4} {a} {M : Mat4 K} (h : HolAt f a)
    (hm : ∀ i, M.col i = difZ f a (Wing.unit i)) (v) :
    M *ᵥ v = difZ f a (Geod.unpack v) := by
  rw [← unit_sum]
  change _ = h.difZLinear _
  rw [map_sum]
  simp only [map_smul]
  funext i
  rw [Finset.sum_apply]
  change ∑ j, M i j * v j = _
  apply Finset.sum_congr rfl
  intro j _
  change M i j * v j = v j * difZ f a (Wing.unit j) i
  rw [← hm,col_entry,mul_comm]

/-- Time shear in the Jacobian. -/
def shear (w : K4) : Mat4 K := (1 : Mat4 K).updateRow (Fin.last 3) w

theorem shear_det (w : K4) : (shear w).det = w (Fin.last 3) := by
  have h := Matrix.det_updateRow_sum (1 : Mat4 K) (Fin.last 3) w
  have e : ∑ i, w i • (1 : Mat4 K) i = w := by
    funext j
    simp [Finset.sum_apply, Matrix.one_apply]
  rwa [Matrix.det_one,smul_eq_mul,mul_one,e] at h

theorem shear_col (w : K4) (j) :
    (shear w).col j = Geod.pack (Wing.unit j).1 (w j) := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [packed_last,col_entry,shear,Matrix.updateRow_self]
  | cast k =>
    rw [packed_cast,col_entry,shear,Matrix.updateRow_ne (Fin.castSucc_ne_last _),Matrix.one_apply]
    rfl

theorem unit_size [GenericTheory] (j) : size (Wing.unit j) ≤ 1 := by
  induction j using Fin.lastCases
  · rw [unit_last]
    apply size_prod_le
    · rw [size_zero]; exact zero_le_one
    · rw [size_k,abs_one]
  · rw [unit_cast]
    exact size_prod_le (Rack.size_single_le _) (by rw [size_zero]; exact zero_le_one)
end

namespace Rack

variable (r : Rack)

def place (g : Background K) (a : Coord K) := (r.fly g a).1
abbrev J := r.f.spanJac r.i r.σ
def refJac (a) := Turnover.turn r.σ * r.coreJac a

structure Drift (g : Background K) (a : Coord K) : Prop where
  season : r.Season g
  runs : r.f.runs a
  derivative (v) : size v ≤ 1 →
    size (difZ (r.place g) a v - difZ r.pos a v) ≤ r.f.d^s 648

/-- Metric in season with flight estimates as needed here. -/
structure Aloft (g : Background K) : Prop where
  season : r.Season g
  drift {a} : r.f.runs a → r.Drift g a

variable [GenericTheory] [AxK.Theory] [ArcTheory] [ShootAPI]
variable {a : Coord K} {g : Background K}

theorem place_hol (hg : r.Season g) (ha : r.f.runs a) :
    HolAt (r.place g) a :=
  (r.fly_hol hg (r.inside_run ha)).fst

theorem place_time (hg : r.Season g) (ha : r.f.runs a) :
    difZ (r.place g) a (0,1) = (r.pass g a).2 :=
  ((r.fly_hol hg (r.inside_run ha)).difZ_fst _).trans (r.time hg (r.inside_run ha))

theorem J_col (hg : r.Season g) (ha : r.f.runs a) (j) :
    (r.J g a).col j = difZ (r.place g) a (Wing.unit j) :=
  ((r.fly_hol hg (r.inside_run ha)).difZ_fst _).symm

theorem mkDrift [MatchAPI] (hg : r.Season g) (ha : r.f.runs a)
    (h : HolAt (r.pass g) a) (h' : HolAt (r.pass r.f.g) a)
    (hc : ∀ v, size v ≤ 1 →
      size (difZ (r.pass g) a v - difZ (r.pass r.f.g) a v) ≤ r.f.d^s 648) :
    r.Drift g a := by
  have e : r.place r.f.g =ᶠ[nhdsZ a] r.pos := (r.launches ha).mono fun _ => congrArg Prod.fst
  refine ⟨hg,ha,fun v hv => ?_⟩
  rw [← difZ_congr e v]
  change size (difZ (fun x => (r.pass g x).1.1) a v -
    difZ (fun x => (r.pass r.f.g x).1.1) a v) ≤ _
  rw [h.fst.difZ_fst,h'.fst.difZ_fst,h.difZ_fst,h'.difZ_fst]
  let d := difZ (r.pass g) a v - difZ (r.pass r.f.g) a v
  exact (size_fst_le d.1).trans ((size_fst_le d).trans (hc _ hv))
section
omit [ShootAPI]

omit [GenericTheory] in
theorem ref_col (ha : r.f.runs a) (j) :
    (r.refJac a).col j = difZ r.pos a (Wing.unit j) := by
  have hl := (r.covers_run ha).1
  have ht := r.h.runway_span ha.2
  rw [refJac,col_mul,turn_apply]
  have e := r.pos_dif hl ht (Wing.unit j)
  rw [Prod.mk.eta] at e
  rw [e]
  unfold coreJac Forge.jac
  cases j using Fin.lastCases with
  | last =>
    rw [col_basis_last,unit_last]
    exact congrArg _ (r.traj hl ht).deriv.symm
  | cast j => rw [col_basis_cast,unit_cast]

theorem ref_dif_size (ha : r.f.runs a) {v} (hv : size v ≤ 1) :
    size (difZ r.pos a v) ≤ (r.f.d^s 601)⁻¹ := by
  cases a
  have hl := (r.covers_run ha).1
  have ht := r.h.runway_span ha.2
  rw [r.pos_dif hl ht,sided_size]
  exact (r.traj hl ht).first _ hv

theorem ref_size (ha : r.f.runs a) : size (r.refJac a) ≤ (r.f.d^s 601)⁻¹ :=
  size_matrix_le_iff.mpr fun i j =>
    (size_apply_le ((r.refJac a).col j) i).trans
      (by rw [r.ref_col ha]; exact r.ref_dif_size ha (unit_size _))

end

namespace Drift
variable {r} (p : r.Drift g a)
include p

theorem J_gap : size (r.J g a - r.refJac a) ≤ r.f.d^s 648 :=
  size_matrix_le_iff.mpr fun i j =>
    (size_apply_le ((r.J g a).col j - (r.refJac a).col j) i).trans (by
      rw [r.ref_col p.runs, r.J_col p.season p.runs]
      exact p.derivative _ (unit_size _))

theorem J_size : size (r.J g a) ≤ (r.f.d^s 601.1)⁻¹ := by
  rodprobe r.h.ruler [p.J_gap,r.ref_size p.runs]

theorem det : r.f.d^s 611.1 ≤ |(r.J g a).det| := by
  have t := r.traj (r.covers_run p.runs).1 (r.h.runway_span p.runs.2)
  have low : r.f.d^s 611 ≤ |(r.refJac a).det| := by
    rw [refJac,Matrix.det_mul,abs_mul,turn_det,abs_sign,one_mul]
    exact t.jac.trans (le_abs_self _)
  have gap : |(r.J g a).det - (r.refJac a).det| ≤ r.f.d^s 647 := by
    rodprobe r.h.ruler [p.J_size,p.J_gap,r.ref_size p.runs]
  have step := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans gap)
  karith [step.1,low,
    show r.f.d^s 611.1 + r.f.d^s 647 ≤ r.f.d^s 611 by rodprobe r.h.ruler]

theorem J_inv : size (r.J g a)⁻¹ ≤ (r.f.d^s 611.2)⁻¹ := by
  rodprobe r.h.ruler [p.det,p.J_size]
end Drift

/-! ## Position columns in the normalized screen -/

def screen (g : Background K) (a : Coord K) : K4 → Vec2 K :=
  coords r.f.S g (r.normalized g a)

def column (g : Background K) (a) (v : Launch K) :=
  r.screen g a (difZ (r.place g) a (v,0))

/-- The estimates for the first screen column (width direction).
No smallness of its angular entry is assumed. -/
structure Bright (t : K) (x : Vec2 K) : Prop where
  radial : |x 0 - r.f.scale * Round.sinh t| ≤ 1e-6 * r.f.scale
  angular : |sign r.σ * x 1 + 12.5 * K.cos t| ≤ 1e-6
  dark : sign r.σ * x 1 ≤ -(r.f.m^1958)

theorem screen_compare (hg : r.Season g) (ha : r.covers a) (v) :
    coords r.f.S g (r.fly g a) v = ![r.screen g a v 0,sign r.σ * r.screen g a v 1] := by
  rw [r.fly_scale hg ha,coords_scale _ _ _ _ _ (r.lam_ne ha.1 hg)]
  have e : r.lam g a.1 / |r.lam g a.1| = sign r.σ := by
    rw [div_eq_iff (abs_ne_zero.mpr (r.lam_ne ha.1 hg)), r.orient ha.1 hg,
      ← mul_assoc]
    have h : sign r.σ * sign r.σ = 1 := by rw [← sq, ← sq_abs, abs_sign,one_pow]
    rw [h,one_mul]
  rw [e]; rfl

theorem column_add (hg : r.Season g) (ha : r.f.runs a) (u v) :
    r.column g a (u+v) = r.column g a u + r.column g a v := by

  unfold column screen
  rw [show (u+v,(0:K)) = (u,0) + (v,0) from Prod.ext rfl (add_zero _).symm,
    (r.place_hol hg ha).difZ_dir_add, coords_add]

theorem column_smul (hg : r.Season g) (ha : r.f.runs a) (t : K) (u) :
    r.column g a (t • u) = t • r.column g a u := by
  unfold column screen
  rw [show (t • u,(0:K)) = t • (u,0) from Prod.ext rfl (smul_zero _).symm,
    (r.place_hol hg ha).difZ_dir_smul, coords_smul]

variable [MatchAPI]

theorem endpoint_view (hg : r.Season g) (ha : r.f.runs a) :
    Readout r.f.S r.f.d r.f.g g (r.reference a) (r.fly g a) := by
  have hl := (r.covers_run ha).1
  have ht := r.h.runway_span ha.2
  have ref := r.effective (r.inside_run ha).1 ht
  have h : size (r.pass r.f.g a - r.pass g a) ≤ r.f.d^s 647 :=
    by rodprobe r.h.ruler [r.close hg (r.covers_run ha)]
  let d := r.pass r.f.g a - r.pass g a
  apply r.h.readout (r.reference_perch hl ht)
  · rw [← ref]
    exact (size_fst_le d.1).trans ((size_fst_le d).trans h)
  · rw [← ref]
    exact (size_snd_le d).trans h

def core_column (a : Coord K) (u : Launch K) :=
  coords r.f.S r.f.g (r.arc a.1 a.2) (difZ (r.f.chart r.i) a (u,0))

omit [MatchAPI] [ShootAPI] [GenericTheory] in
theorem core_column_eq (ha : r.f.runs a) (u) :
    r.core_column a u = coords r.f.S r.f.g (r.reference a) (difZ r.pos a (u,0)) := by
  have hl := (r.covers_run ha).1
  have ht := r.h.runway_span ha.2
  have e := r.pos_dif hl ht (u,0)
  rw [Prod.mk.eta] at e
  rw [e]
  exact (flip_coords _ _ _ r.σ (r.arc_rev hl ht) _).symm

omit [AxK.Theory] [ArcTheory] [GenericTheory] [MatchAPI] [ShootAPI] in
theorem scale_range : r.f.scale ∈ Icc (0.5*r.f.m^991) (r.f.m^990) := by
  unfold Forge.scale Forge.μ
  rodprobe r.h.ruler [r.h.scales]

namespace Drift
variable {r} (p : r.Drift g a)
include p

theorem compare {u v : Launch K} {t : K} (e : u = t • v)
    (hv : size v ≤ 1) (ht : |t| ≤ r.f.μ⁻¹) :
    size (r.core_column a u) ≤ (r.f.d^s 611.8)⁻¹ ∧
    |r.core_column a u 0 - r.column g a u 0| ≤ r.f.d^s 640 ∧
    |r.core_column a u 1 - sign r.σ * r.column g a u 1| ≤ r.f.d^s 640 := by
  have hv' : size (v,(0:K)) ≤ 1 :=
    size_prod_le hv (by change size (0:K) ≤ _; rw [size_zero]; exact zero_le_one)
  have pos : HolAt r.pos a := r.pos_hol (r.covers_run p.runs).1 (r.h.runway_span p.runs.2)
  unfold Forge.μ at ht
  have eu : (u,(0:K)) = t • (v,0) := Prod.ext e (smul_zero _).symm
  have left : size (difZ r.pos a (u,0)) ≤ (r.f.d^s 611.7)⁻¹ := by
    rw [eu,pos.difZ_dir_smul]
    rodprobe r.h.ruler [ht,r.ref_dif_size p.runs hv']
  have gap : size (difZ r.pos a (u,0) - difZ (r.place g) a (u,0)) ≤ r.f.d^s 647 := by
    rw [eu,pos.difZ_dir_smul,(r.place_hol p.season p.runs).difZ_dir_smul,← smul_sub]
    rodprobe r.h.ruler [ht,p.derivative _ hv']
  obtain ⟨h,b⟩ := (r.endpoint_view p.season p.runs).column _ _ left gap
  rw [r.screen_compare p.season (r.covers_run p.runs)] at b
  rw [r.core_column_eq p.runs]
  exact ⟨h,(Compass.comp _ 0).trans b,(Compass.comp _ 1).trans b⟩

theorem column_bound {u} (hu : size u ≤ 1) :
    size (r.column g a u) ≤ (r.f.d^s 611.9)⁻¹ := by
  obtain ⟨h,x,y⟩ := p.compare (one_smul K u).symm hu
    (by unfold Forge.μ; rodprobe r.h.ruler)
  apply Compass.size_le (by rodprobe r.h.ruler)
  intro i
  fin_cases i
  · change |r.column g a u 0| ≤ _
    rodprobe r.h.ruler [h,x]
  · change |r.column g a u 1| ≤ _
    rw [← one_mul |r.column g a u 1|, ← abs_sign r.σ, ← abs_mul]
    rodprobe r.h.ruler [h,y]

theorem bright : r.Bright a.2 (r.column g a r.f.width) := by
  have eu : r.f.width = r.f.μ⁻¹ • (Pi.single 2 1 : Launch K) := by
    funext i; fin_cases i <;> simp [Forge.width]
  obtain ⟨_,x,y⟩ := p.compare eu (size_single_le _)
    ((abs_of_pos (by unfold Forge.μ; rodprobe r.h.ruler)).le)
  have t := r.traj (r.covers_run p.runs).1 (r.h.runway_span p.runs.2)
  have ang : |r.core_column a r.f.width 1 + 12.5 * K.cos a.2| ≤ 1e-7 := t.ang
  have dark : r.core_column a r.f.width 1 ≤ -(r.f.m^1957) := t.ang_sign
  have pos : 0 < r.f.scale := by rodprobe r.h.ruler [r.scale_range]

  have small : r.f.d^s 640 ≤ 1e-7 * r.f.scale := by rodprobe r.h.ruler [r.scale_range]
  have rad : |r.core_column a r.f.width 0 - r.f.scale * Round.sinh a.2| ≤ 1e-7*r.f.scale := by
    rw [← div_le_iff₀ pos,← abs_of_pos pos,← abs_div]
    rw [abs_of_pos pos,sub_div,mul_div_cancel_left₀ _ pos.ne']
    exact t.rad
  rw [abs_le] at x y ang rad
  constructor
  · rw [abs_le]; constructor <;> karith [rad.1,rad.2,x.1,x.2,small,pos]
  · have d : r.f.d^s 640 ≤ (1e-7 : K) := by rodprobe r.h.ruler
    rw [abs_le]; constructor <;> karith [ang.1,ang.2,y.1,y.2,d]
  · karith [dark,y.1,
      show r.f.d^s 640 + r.f.m^1958 ≤ r.f.m^1957 by rodprobe r.h.ruler]
end Drift
end Rack

theorem Rack.room (r : Rack) {a} (ha : r.f.runs a) : ∀ᶠ b in nhdsZ a, r.covers b := by
  refine Filter.eventually_of_mem (disc_mem_nhdsZ r.base) fun b hb =>
    r.covers_span (r.thin_here (r.thin_disc ha.1 hb.fst)) (r.span_close ha.2 ?_)
  have h := hb.snd.abs_lt
    (r.floor (x := r.f.toe) (by rodprobe (unfold := [Forge.toe]) r.h.ruler))
  rw [abs_of_pos r.h.toe_pos] at h
  exact h.le

/-! ## Calibrated columns -/

namespace Loom
variable (r : Loom) {g : Background K} {a : Coord K}

/-- Painted Jacobian. -/
abbrev P (g) := (r.paint g).jac

/-- Alignment time shear row as linear functional. -/
def adjust (a v : Coord K) := difZ r.stretch a.1 v.1 * a.2 + r.stretch a.1 * v.2

def shearRow (a : Coord K) : K4 := fun j => r.adjust a (Wing.unit j)

variable [AxK.Theory] [ArcTheory]

theorem align_hol (hl : r.here a.1) : HolAt r.align a := by
  change HolAt (fun b : Coord K => (b.1,r.i.hinge + r.stretch b.1 * b.2)) a
  zdiff [r.stretch_hol hl]

theorem align_dif (hl : r.here a.1) (v) : difZ r.align a v = (v.1,r.adjust a v) := by
  change difZ (fun b : Coord K => (b.1,r.i.hinge + r.stretch b.1 * b.2)) a v = _
  zdiff [r.stretch_hol hl]
  rw [zero_add]; rfl

theorem shear_last (hl : r.here a.1) :
    r.shearRow a (Fin.last 3) = r.stretch a.1 := by
  have e : difZ r.stretch a.1 0 = 0 := map_zero (r.stretch_hol hl).difZLinear
  simp only [shearRow,adjust,unit_last,e,zero_mul,mul_one,zero_add]

variable [GenericTheory] [ShootAPI]

theorem paint_ride (hg : r.Season g) (ha : r.covers (r.align a)) :
    (r.paint g).ride a = rescale (r.stretch a.1) (r.fly g (r.align a)) :=
  Rack.Fit.ride (a := a) (r.paint_fit hg ha.1) ha

section
variable (hg : r.Season g) (ha : r.f.runs (r.align a))
include hg ha

theorem paint_dif (v) :
    difZ (r.paint g).Z a v = difZ (r.place g) (r.align a) (v.1,r.adjust a v) := by
  have hl : r.here a.1 := (r.covers_run ha).1
  have h := r.align_hol hl
  have e : (r.paint g).Z =ᶠ[nhdsZ a] (fun b => r.place g (r.align b)) :=
    (h.contAtZ.tendsto.eventually (r.room ha)).mono fun b hb =>
      by rw [Guide.Z,r.paint_ride hg hb]; rfl
  rw [difZ_congr e,(r.place_hol hg ha).difZ_comp h,r.align_dif hl]

theorem P_eq :
    r.P g a = r.J g (r.align a) * shear (r.shearRow a) := by
  apply Matrix.ext_col
  intro j
  rw [P,guide_J,col_mul,jac_mv (r.place_hol hg ha) (r.J_col hg ha),shear_col,
    unpack_pack,r.paint_dif hg ha]
  rfl

theorem paint_screen (v) :
    r.screen g (r.align a) (difZ (r.paint g).Z a v) = r.column g (r.align a) v.1 := by
  let c := r.adjust a v
  have e : (v.1,r.adjust a v) = (v.1,0) + c • (0,1) := by simp [c]
  have h := r.place_hol hg ha
  have f := r.endpoint_frame hg (r.covers_run ha)
  rw [r.paint_dif hg ha, e,h.difZ_dir_add,h.difZ_dir_smul,r.place_time hg ha,
    r.pass_vel hg (r.covers_run ha), Rack.screen, coords_add, coords_smul,
    coords_smul, coords_velocity _ _ _ (by karith [f.pace.1]), smul_zero,smul_zero,add_zero]
  rfl
end

section
variable (hf : r.Aloft g)
include hf

theorem P_det (ha : r.f.runs (r.align a)) :
    r.f.d^s 611.2 ≤ |(r.P g a).det| := by
  have hl : r.here a.1 := (r.covers_run ha).1
  rw [r.P_eq hf.season ha,Matrix.det_mul,shear_det,r.shear_last hl,abs_mul]
  rodprobe r.h.ruler [(hf.drift ha).det,r.stretch_bounds hl]
end

section
omit [AxK.Theory] [ArcTheory] [GenericTheory] [ShootAPI]

theorem clamp_ride (g) (hl : r.active a.1) :
    (r.clamp g).ride a = (r.paint g).ride a := by
  unfold Guide.ride Guide.run Guide.start Guide.socket
  rw [r.clamp_q g hl,r.clamp_frame g hl,r.clamp_j g hl]
  rfl

theorem clamp_dif (g) (hl : r.active a.1) (v) :
    difZ (r.clamp g).Z a v = difZ (r.paint g).Z a v := by
  apply difZ_congr
  exact Filter.eventually_of_mem (disc_mem_nhdsZ r.base)
    fun _ hy => congrArg Prod.fst (r.clamp_ride g (r.active_disc hl hy.fst))

theorem clamp_J (g) (hl : r.active a.1) : (r.clamp g).jac a = r.P g a := by
  apply Matrix.ext_col
  intro j
  rw [P,guide_J,guide_J,r.clamp_dif g hl]
end

theorem ray (hg : r.Season g) (ha : r.tests a) :
    (r.clamp g).ride a = rescale (r.stretch a.1) (r.fly g (r.align a)) ∧
    (r.clamp g).heading a = r.stretch a.1 • (r.pass g (r.align a)).2 := by
  have h := (r.clamp_ride g ha.1).trans (r.paint_ride hg (r.covers_run (r.tests_run ha)))
  obtain ⟨_,_,p⟩ := r.clamp_prepared hg ha
  refine ⟨h, ?_⟩
  unfold Guide.heading Guide.Z
  rw [(Rack.hol_ride p).difZ_fst,p.ride_time,h]
  exact vel_scale ..

end Loom

/-! ## Lever -/

section
omit [Request] [Design] [Block]

theorem dt_sign (σ) : sided σ dt = sign σ • dt := by
  cases σ
  · exact (one_smul K _).symm
  funext i
  fin_cases i <;> simp [sided,dt,sign]

end

namespace Loom
variable (r : Loom)

abbrev lever (g) := r.w.lever r.pendant g

/-- Back transformation of radial direction. -/
def back (g : Background K) (l : Launch K) : K4 := (r.P g (l,0))⁻¹ *ᵥ dr (r.hinge l)

def skew (g : Background K) (l) :=
  -(r.back g l 0 + r.pendant.cost (l 2) * r.back g l 1)

theorem lever_add (g) (l) :
    (r.lever g l,(r.back g l) 3) =
      Geod.unpack (r.back g l) + (jump (r.skew g l) 0,0) := by
  refine Prod.ext (funext fun j => ?_) (add_zero _).symm
  fin_cases j
  · change -(r.pendant.cost (l 2) * r.back g l 1) = r.back g l 0 + r.skew g l
    rw [skew,neg_add,← add_assoc,add_neg_cancel,zero_add]
  · exact (add_zero _).symm
  · exact (add_zero _).symm

theorem paint_dot (g l) (v) :
    (r.paint g).j l ⬝ᵥ v = r.factor l * (v 0 + r.pendant.cost (l 2)*v 1) := by
  change (r.factor l • ![1,r.pendant.cost (l 2),0]) ⬝ᵥ v = _
  rw [smul_dotProduct,smul_eq_mul]
  simp [dotProduct, Fin.sum_univ_succ]

theorem paint_hinge (g l) : (r.paint g).Z (l,0) = r.hinge l := by
  unfold Guide.Z Guide.ride Guide.run
  dsimp only
  rw [sail_zero]
  rfl

variable {l : Launch K}

theorem hinge_run [GenericTheory] (hl : |l 2| ≤ r.f.range) : r.f.runs (r.align (l,0)) :=
  (r.at_hinge l).symm ▸ show r.f.runs (l,r.i.hinge) from ⟨hl,r.h.runway_hinge _⟩

variable [AxK.Theory] [ArcTheory]
variable {g : Background K}

theorem clock_column (h : HolAt (r.paint g).Z (l,0)) (b : K) :
    difZ (r.paint g).Z (l,0) (jump b 0,0) = b • sided r.σ dt := by
  let v := jump b 0
  have e : (fun t : K => (r.paint g).Z (l + t • v,0)) = fun t =>
      r.hinge l + (t*b) • sided r.σ dt := by
    funext t
    rw [r.paint_hinge, show t • v = jump (t*b) 0 by
      funext i; fin_cases i; rfl; exact mul_zero _; exact mul_zero _]
    exact Forge.Strung.clock_shift ..
  have a : difZ (fun t : K => (r.paint g).Z (l + t • v,0)) 0 1 =
      difZ (r.paint g).Z (l,0) (jump b 0,0) := by
    have hz : HolAt (r.paint g).Z (l + (0 : K) • v,0) := by simpa
    conv_lhs => zdiff [id hz]
    simp [v]
  rw [← a,e]
  conv_lhs => zdiff
  simp

variable [GenericTheory] [ShootAPI] (hf : r.Aloft g) (hl : |l 2| ≤ r.f.range)

omit [ShootAPI] [GenericTheory] [AxK.Theory] [ArcTheory] in
theorem hinge_shear (hl : r.here l) (j) : |r.shearRow (l,0) j| ≤ 1 := by
  induction j using Fin.lastCases with
  | last =>
    simp only [shearRow,adjust,unit_last,mul_one,mul_zero,zero_add]
    rodprobe r.h.ruler [r.stretch_bounds hl]
  | cast i => simp [shearRow,adjust,unit_cast]

include hf hl

theorem P_size :
    size (r.P g (l,0)) ≤ (r.f.d^s 601.2)⁻¹ := by
  have ha := r.hinge_run hl
  have hs : size (shear (r.shearRow (l,0))) ≤ 1 := by
    apply size_matrix_le_iff.mpr
    intro i j
    rw [size_k,shear]
    induction i using Fin.lastCases with
    | last =>
      rw [Matrix.updateRow_self]
      exact r.hinge_shear (r.covers_run ha).1 j
    | cast i =>
      rw [Matrix.updateRow_ne (Fin.castSucc_ne_last _),Matrix.one_apply]
      split <;> simp
  rw [r.P_eq hf.season ha]
  rodprobe r.h.ruler [hs,(hf.drift ha).J_size]

theorem back_bound : size (r.back g l) ≤ (r.f.d^s 611.3)⁻¹ := by
  unfold back
  rodprobe r.h.ruler [r.P_size hf hl,r.P_det hf (r.hinge_run hl),Compass.dr_size (r.hinge l)]

theorem lever_bound : size (r.lever g l) ≤ (r.f.d^s 611.3)⁻¹ := by
  have hb := r.back_bound hf hl
  apply Compass.size_le (by rodprobe r.h.ruler)
  intro i; fin_cases i
  · change |-(r.pendant.cost (l 2) * r.back g l 1)| ≤ _
    rw [abs_neg,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((Compass.comp _ 1).trans hb)
    rodprobe r.h.ruler [r.cost (r.thin_here (r.range_thin hl))]
  · exact (Compass.comp (r.back g l) 1).trans hb
  · exact (Compass.comp (r.back g l) 2).trans hb

theorem paint_hinge_hol : HolAt (r.paint g).Z (l,0) :=
  let ⟨_,_,p⟩ := r.paint_prepared hf.season (r.inside_run (r.hinge_run hl))
  (Rack.hol_ride p).fst

theorem back_eq :
    difZ (r.paint g).Z (l,0) (Geod.unpack (r.back g l)) = dr (r.hinge l) := by
  have ha := r.hinge_run hl
  have d := r.P_det hf ha
  have nz : (r.P g (l,0)).det ≠ 0 :=
    abs_pos.mp ((pow_pos r.h.d_pos _).trans_le d)
  rw [← jac_mv (M := r.P g (l,0)) (r.paint_hinge_hol hf hl) (guide_J _ _),back,
    Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz), Matrix.one_mulVec]

theorem skew_bound : |r.skew g l| ≤ 100 := by
  have ha := r.hinge_run hl
  have c := r.covers_run ha
  obtain ⟨_,_,p⟩ := r.paint_prepared hf.season (r.inside_run ha)
  have h := p.ride_pull (Geod.unpack (r.back g l))
  rw [r.back_eq hf hl,r.paint_dot,r.paint_ride hf.season c] at h
  have dot :
      |(r.stretch l • (r.fly g (r.align (l,0))).2) ⬝ᵥ dr (r.hinge l)| ≤ 50 := by
    have s := r.stretch_bounds (l := l) c.1
    rodprobe r.h.ruler [id s,r.moment hf.season c,Compass.dr_size (r.hinge l)]
  have k : |r.factor l * (-(r.skew g l))| ≤ 50 := by
    rw [skew,neg_neg]
    exact (congrArg (abs) h).symm.trans_le dot
  have pos : r.factor l ≠ 0 := by karith [(r.factor_bounds l).1]
  rw [← abs_neg]
  nth_rw 1 [← mul_div_cancel_left₀ (-(r.skew g l)) pos]
  rodprobe r.h.ruler [k,r.factor_bounds l]

abbrev foot (r : Loom) (g) (l) := r.column g (r.align (l,0)) (r.lever g l)

theorem foot_bounds :
    r.foot g l 0 ∈ Icc 0.57 0.59 ∧ |r.foot g l 1| ≤ r.f.m^998 := by
  have ha := r.hinge_run hl
  have c := r.covers_run ha
  have e := r.paint_screen hf.season ha (r.lever g l,r.back g l 3)
  change _ = r.foot g l at e
  have h := r.paint_hinge_hol hf hl
  rw [r.lever_add,h.difZ_dir_add,r.back_eq hf hl,r.clock_column h,dt_sign,smul_smul] at e
  have f := r.endpoint_frame hf.season c
  have eq : r.normalized g (r.align (l,0)) = r.node g l := by
    simp only [r.at_hinge,Rack.normalized,Rack.tick,sub_self,mul_zero,sail_zero]
  rw [eq] at f
  rw [← e,Rack.screen,eq]
  exact r.h.radial_column f (r.seed c.1 hf.season).vel
    (by rw [abs_mul,abs_sign,mul_one]; exact (r.skew_bound hf hl).trans (by karith))

end Loom

namespace Rack

theorem longitude_bound [GenericTheory] {r : Rack} {t} (ht : t ∈ r.f.span) {x} (hx : r.Bright t x)
    {y z : Vec2 K} {c b : K} (hy : size y ≤ (r.f.d ^ s 611.9)⁻¹)
    (hz : z 0 ∈ Icc 0.57 0.59 ∧ |z 1| ≤ r.f.m^998)
    (e : z = c • x + b • y) :
    r.f.d ^ s 612 ≤ |b| := by
  by_contra! small
  have key : c = (z 1 - b * y 1) / x 1 := by
    have n : sign r.σ * x 1 < 0 := by rodprobe r.h.ruler [hx.dark]
    have n' := right_ne_zero_of_mul n.ne
    rw [eq_div_iff n', e,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      add_sub_cancel_right]
  have low : r.f.m^1958 ≤ |x 1| := by
    rw [← one_mul |x 1|, ← abs_sign r.σ, ← abs_mul]
    exact le_trans (by karith [hx.dark]) (neg_le_abs _)
  have p : z 0 = c * x 0 + b * y 0 := congrFun e 0
  have bound : c * x 0 + b * y 0 < 0.57 := by
    rw [key]
    rodprobe r.h.ruler [id small, id low, hz.2, hx.radial,r.scale_range,r.sinh_bound ht,hy]
  exact (hz.1.1.trans_eq p).not_gt bound
end Rack

namespace Loom
variable (r : Loom) {l : Launch K} {g : Background K}
variable [AxK.Theory] [ArcTheory] [GenericTheory] [ShootAPI] [MatchAPI]

/-- If the longitude component is too small, the lever
would have to achieve its radial component almost entirely
by scaling the width column. The resulting angular component
would be too large. -/
theorem lever_lower (hf : r.Aloft g) (hl : |l 2| ≤ r.f.range) :
    r.f.d ^ s 612 ≤ |r.lever g l 1| := by
  let w : Launch K := ![-(r.pendant.cost (l 2)),1,0]
  let c := r.f.μ * r.lever g l 2
  have hw : size w ≤ 1 := by
    have h := r.cost (r.thin_here (r.range_thin hl))
    apply Compass.size_le zero_le_one
    intro i
    fin_cases i
    · show |-(r.pendant.cost (l 2))| ≤ _
      rodprobe r.h.ruler [id h]
    · exact abs_one.le
    · exact abs_zero.trans_le zero_le_one
  have he : r.lever g l = c • r.f.width + (r.lever g l 1) • w := by
    have hn : r.f.μ ≠ 0 := by unfold Forge.μ; rodprobe r.h.ruler
    funext i
    fin_cases i <;> simp only [w,Forge.width,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    · change -(_ * r.lever g l 1) = c * 0 + r.lever g l 1 * -_
      rw [mul_zero,zero_add,mul_neg,mul_comm]
    · change r.lever g l 1 = c * 0 + r.lever g l 1 * 1
      simp
    · change r.lever g l 2 = (r.f.μ * r.lever g l 2) * r.f.μ⁻¹ + _ * 0
      rw [mul_zero,add_zero,mul_comm r.f.μ,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  have p := hf.drift (r.hinge_run hl)
  refine Rack.longitude_bound (r.h.runway_span p.runs.2)
    p.bright (p.column_bound hw) (r.foot_bounds hf hl) (c := c) ?_
  rw [← r.column_smul hf.season p.runs,← r.column_smul hf.season p.runs,
    ← r.column_add hf.season p.runs,← he]

end Loom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
