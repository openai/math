module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryWallLauncherChirp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryWallLauncherRatchet

/-!
# The launch metric and frame

In launch tetrad coordinates the metric is close through first
order, to within the spin error, to the constant comparison metric.
Thus the heading solution and its gain from `Ratchet` apply.
And we have the separate radial-row estimate needed for the
launch determinant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ext.Relay.Wall.Launcher.Grease

section
namespace Ext.Relay.Wall.Launcher
open scoped ZoomCalc.Cloud.RGrow
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
local notation "bil" => Geod.bil
open AxK (srad sdir dr)

section
variable [Zoom]

def diag (r : K) : Mat4 K :=
  Matrix.diagonal ![27 - 27*(2-2/r),1 + 2/(r-2),r^2,r^2]

theorem dt_dot (v : Pt K) : AxK.dt ⬝ᵥ v = v 0 := by
  rw [dotProduct,Fin.sum_univ_four]
  change 1 * v 0 + 0 * v 1 + 0 * v 2 + 0 * v 3 = _
  simp

theorem sq_apply (x v : Pt K) : KerrK.square x *ᵥ v = (x ⬝ᵥ v) • x := by
  rw [KerrK.square,Matrix.vecMulVec_mulVec]
  funext i; exact mul_comm _ _

theorem model_form (x v w : Pt K) :
    bil (Round.schwarz x) v w =
      v ⬝ᵥ w + 2/(srad x-2)*(dr x ⬝ᵥ v)*(dr x ⬝ᵥ w) -
      (2-2/srad x)*v 0*w 0 := by
  simp only [Geod.bil,Round.schwarz,Matrix.sub_mulVec,Matrix.add_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec,sq_apply,dotProduct_sub,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm v (dr x), dotProduct_comm v AxK.dt,dt_dot,dt_dot]
  ring

/-! ## Southern attitude -/

def tail (s : Bool) (n : Vec K) : Vec K :=
  if s then ![n 0,-n 1,-n 2] else n

theorem flip_date (s : Bool) (v : Pt K) : flip s v 0 = (if s then -1 else 1) * v 0 := by
  cases s <;> simp [flip]

theorem flip_space (s : Bool) (v : Pt K) : ksp (flip s v) = tail s (ksp v) := by
  cases s
  · rfl
  · funext i; fin_cases i <;> rfl

theorem tail_dot (s : Bool) (v w : Vec K) :
    tail s v ⬝ᵥ tail s w = v ⬝ᵥ w := by
  cases s <;> simp [tail,dotProduct, Fin.sum_univ_three]

theorem flip_dot (s : Bool) (v w : Pt K) :
    flip s v ⬝ᵥ flip s w = v ⬝ᵥ w := by
  cases s <;> simp [flip,dotProduct, Fin.sum_univ_four]

theorem tail_smul (s : Bool) (r : K) (v : Vec K) :
    tail s (r • v) = r • tail s v := by
  cases s
  · rfl
  funext i; fin_cases i <;> simp [tail]

theorem tail_add (s : Bool) (v w : Vec K) :
    tail s (v+w) = tail s v + tail s w := by
  cases s
  · rfl
  funext i; fin_cases i <;> simp [tail,add_comm]

theorem sp_cons (t : K) (u : Vec K) : ksp (Matrix.vecCons t u) = u := by
  funext i; fin_cases i <;> rfl

theorem dr_dot (x v : Pt K) : dr x ⬝ᵥ v = sdir x ⬝ᵥ ksp v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [dr,ktx,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add]
  rfl

namespace Mold
variable (f : Mold K) (x : Vec K)

def pos := unit f.r.copy (x 0) (x 1) (f.r.start (x 1))
def side := south (x 0) (x 1)
def front := unitDot f.r.copy (x 0) (x 1) (f.r.start (x 1))

local notation "s" => f.r.south
local notation "r" => f.radius x
local notation "A" => f.axes x

theorem sp_q : ksp (f.q x) = r • tail s (f.pos x) := by
  rw [q,predict,flip_space,sp_cons,tail_smul]
  rfl

theorem srad_q (h : 0 < r) : srad (f.q x) = r := by
  rw [srad,f.sp_q,smul_dotProduct,dotProduct_smul,tail_dot,pos,unit_unit]
  simpa only [smul_eq_mul,mul_one,sq] using K.sqrt_sq h.le

theorem dir_q (h : 0 < r) : sdir (f.q x) = tail s (f.pos x) := by
  rw [sdir,f.srad_q x h,f.sp_q,inv_smul_smul₀ h.ne']

theorem axes_date (v : Pt K) : (A *ᵥ v) 0 = f.β * (v 0 * sqrt 27) := by
  rw [f.axes_apply,flip_date]; rfl

theorem β_sq : f.β ^ 2 = 1 := by unfold β; split <;> norm_num

theorem axes_sp (v : Pt K) :
    ksp (A *ᵥ v) = tail s (v 1 • f.pos x + r • (v 2 • side x + v 3 • f.front x)) := by
  rw [f.axes_apply,flip_space,sp_cons]; rfl

theorem dr_axes (h : 0 < r) (v : Pt K) :
    dr (f.q x) ⬝ᵥ (A *ᵥ v) = v 1 := by
  rw [dr_dot,f.dir_q x h,f.axes_sp,tail_dot,pos,side,front]
  simp [dotProduct_add,dotProduct_smul,unit_unit,unit_south,unit_unitDot]

theorem date_prod (v w : Pt K) : (A *ᵥ v) 0 * (A *ᵥ w) 0 = 27 * v 0 * w 0 := by
  rw [axes_date,axes_date]
  have : (sqrt 27 : K)^2 = 27 := K.sq_sqrt (by norm_num)
  calc
    _ = (f.β^2 * (sqrt 27)^2) * v 0 * w 0 := by ring
    _ = _ := by rw [β_sq,this,one_mul]

theorem axes_dot (v w : Pt K) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = 27 * v 0 * w 0 + v 1 * w 1 +
      r^2*(v 2*w 2 + v 3*w 3) := by
  have sp (u z : Pt K) : u ⬝ᵥ z = u 0*z 0 + ksp u ⬝ᵥ ksp z := Fin.sum_univ_succ _
  rw [sp,date_prod,axes_sp,axes_sp,tail_dot,pos,side,front]
  simp [add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    unit_unit,unit_south,unit_unitDot,south_unit,south_south,south_unitDot,
    unitDot_unit,unitDot_south,unitDot_unitDot]
  ring

theorem ext_bil (m n : Mat4 K) (h : ∀ v w, bil m v w = bil n v w) : m = n := by
  ext i j
  simpa [Geod.bil] using h (Pi.single i 1) (Pi.single j 1)

theorem model_diag (h : 0 < r) : Aᵀ * Round.schwarz (f.q x) * A = diag r := by
  apply ext_bil
  intro v w
  rw [←bil_change,model_form,f.srad_q x h,f.dr_axes x h,f.dr_axes x h,axes_dot]
  rw [mul_assoc (2 - _),date_prod]
  simp [Geod.bil,diag,dotProduct,Matrix.mulVec_diagonal,Fin.sum_univ_four]
  ring

theorem det_axes : (A).det^2 = 27 * r^4 := by
  have m : Aᵀ * 1 * A = Matrix.diagonal ![27,1,r^2,r^2] := by
    apply ext_bil
    intro v w
    rw [←bil_change, Geod.bil,Matrix.one_mulVec,axes_dot]
    simp [Geod.bil,dotProduct,Matrix.mulVec_diagonal,Fin.sum_univ_four]
    ring
  rw [mul_one] at m
  rw [sq, ←Matrix.det_transpose A]
  nth_rw 2 [Matrix.det_transpose]
  rw [←Matrix.det_mul,m]
  simp [Matrix.det_diagonal,Fin.prod_univ_four]
  ring

end Mold

variable {x : Pt K}

theorem hol_sp : HolAt ksp x :=
  holAt_pi_iff.mpr fun _ => HolAt.id.apply _

theorem dif_sp (v : Pt K) : HasDifZ ksp x v (ksp v) :=
  hasDifZ_pi_iff.mpr fun i =>
    let t := (HasDifZ.id (x:=x) (v:=v)).apply i.succ
    t

variable [ElemTheory]

theorem dif_rad (h : 0 < srad x) (v : Pt K) : HasDifZ srad x v (dr x ⬝ᵥ v) := by
  refine (((dif_sp (x:=x) v).dotZ (dif_sp v)).sqrt (K.sqrt_pos.mp h)).congr_value ?_
  rw [dotProduct_comm (ksp v),dr_dot,sdir,smul_dotProduct,smul_eq_mul,←srad]
  ring

variable [ArcTheory]

theorem hol_rad (h : 0 < srad x) : HolAt srad x := by
  obtain ⟨p,e⟩ := exists_low (K.sqrt_pos.mp h).ne'
  have k : HolAt K.sqrt (ksp x ⬝ᵥ ksp x) := ⟨_,hol_sqrt e⟩
  exact k.comp (f:=fun y => ksp y ⬝ᵥ ksp y) (hol_sp.dotZ hol_sp)

theorem hol_dir (h : 0 < srad x) : HolAt sdir x :=
  ((hol_rad h).inv h.ne').smul hol_sp

theorem hol_dr (h : 0 < srad x) : HolAt dr x :=
  holAt_pi_iff.mpr fun i => by
    cases i using Fin.cases
    · exact .const _
    · simpa [dr,ktx,sdir] using (hol_dir h).apply _

theorem hol_model (h : 2 < srad x) : HolAt Round.schwarz x := by
  have p : 0 < srad x := (by norm_num : (0:K)<2).trans h
  have k := hol_rad p
  have m : HolAt (fun y => KerrK.square (dr y)) x :=
    holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun j =>
      ((hol_dr p).apply i).mul ((hol_dr p).apply j)
  have u := (HolAt.const 2).div (k.sub (.const 2)) (sub_pos.mpr h).ne'
  have w := (HolAt.const 2).sub ((HolAt.const 2).div k p.ne')
  exact ((HolAt.const 1).add (u.smul m)).sub (w.smul (.const _))

end

section
variable [Overcast]

structure Motor (f : FactoryLine) (x : Labels) extends Climate f x where
  metric : fare.Bill (f.q x) (f.q x) f.g Round.schwarz
  symm : Fell (f.g (f.q x)).IsSymm

omit [Overcast] in
theorem three [Zoom] : diag 3 = diagonal := by
  unfold diag diagonal
  norm_num

variable [GenericAPI.SizeTheory]

namespace Climate
variable {f : FactoryLine} {x : Labels} (c : Climate f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

theorem rad_pos : Fell (0 < f.radius x) :=
  CLim.zero.fell_lt c.radius_lim (by norm_num)

theorem srad_lim : srad (f.q x) ➝ᶜ 3 :=
  c.radius_lim.congr (c.rad_pos.mono fun e => (f.srad_q x e).symm)

theorem axes_det : (f.axes x).det^2 ➝ᶜ 27 * 3^4 := by
  simp only [Mold.det_axes]
  rlim [c.radius_lim]

theorem zenith : |f.q x 3| ➝ᶜ 3 := by
  have k : f.radius x * (cos a * cos (f.r.start a)) ➝ᶜ 3 := by
    rlim [c.radius_lim,c.cos_lim,c.start_cos]; simp
  apply (k.abs.change (by norm_num)).congr
  apply Fell.of_forall
  intro
  change _ = |ksp (f.q x) 2|
  rw [f.sp_q]
  simp only [Mold.pos,tail]
  split <;> simp [unit_last]

variable [ArcTheory] [ElemTheory]

theorem model_bill : (R).Bill x x
    (fun u => (f.axes u)ᵀ * Round.schwarz (f.q u) * f.axes u) (fun _ => diagonal) := by
  have t : (R).Bill x x (fun u => diag (f.radius u)) (fun _ => diag 3) := by
    apply Bill.matrix
    intro i j
    by_cases e : i = j
    · subst j
      simp only [diag,Matrix.diagonal_apply_eq]
      fin_cases i
      · exact (Bill.num 27).sub ((Bill.num 27).mul ((Bill.num 2).sub
          ((Bill.num 2).div c.radius_match ((by rlim [] : 3 ➝ᶜ 3).base (by norm_num)))))
      · exact Bill.one.add ((Bill.num 2).div (c.radius_match.sub (.num 2))
          ((by rlim [] : 3-2 ➝ᶜ 3-2).base (by norm_num)))
      · exact c.radius_match.pow 2
      · exact c.radius_match.pow 2
    · simpa only [diag,Matrix.diagonal_apply_ne _ e] using Bill.zero
  simp only [three] at t
  apply t.congr _ (.of_forall Filter.EventuallyEq.rfl)
  filter_upwards [c.rad_pos,c.radius_match.hol] with _ h g
  exact (g.contAtZ.tendsto.eventually (stable_order h).2).mono fun _ k => (f.model_diag _ k).symm

end Climate

namespace Motor
variable [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Motor f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

theorem turns : Ratchet c.fare x f.crank f.refCrank :=
  c.ratchet <| ((c.axes_bill.transpose.mat_mul
    (Bill.pullTab (x:=x) (y:=x) (f:=f.q) (g:=f.q) c.metric c.q_tab)).mat_mul c.axes_bill).trans c.model_bill

local notation "b" => f.crank x

theorem good : Fell (b).Good :=
  c.turns.firm_left.good <| c.symm.mono fun h => by
    change ((f.axes x)ᵀ * f.g (f.q x) * f.axes x).IsSymm
    rw [Matrix.IsSymm,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h,
      mul_assoc]

theorem gain_bill : (R).Bill x x (fun u => (f.crank u).gain) (fun u => f.r.pace (u 1)) := by
  apply c.turns.gain.congr (.of_forall Filter.EventuallyEq.rfl)
  filter_upwards [c.pace_ref,c.a_bill.hol] with _ h j
  exact (j.contAtZ.tendsto.eventually h).mono fun u k => (f.ref_gain u).trans k.symm

theorem gain_lim : (b).gain ➝ᶜ c.freq :=
  c.gain_bill.val.lim c.pace_lim

theorem χ_bill : (R).Bill x x f.χ (fun u => f.trill (u 1)) := by
  have h := c.turns.χ
  simp only [Mold.ref_χ] at h
  exact h

theorem χ_lim : f.χ x ➝ᶜ (c.α - 0.01)⁻¹ :=
  c.χ_bill.val.lim c.trill_lim

theorem n_bill : (R).Bill x x (fun u => (f.crank u).N) (fun _ => ![1,0,0,1]) := by
  have h := c.turns.N
  simp only [Mold.ref_N] at h
  exact h

theorem n_lim : (b).N ➝ᶜᵛ ![1,0,0,1] := by
  refine fun i => (c.n_bill.val.apply i).lim ?_
  fin_cases i <;> first | exact .one | exact .zero

theorem lead_bill : c.toClimate.BillAt f.lead :=
  c.axes_bill.mulVec (c.turns.L.left (fun h => h))

/-! ## Determinants -/

theorem m_lim : (b).m ➝ᶜᵐ diagonal := by
  intro i j
  refine (c.turns.m.val.entry i j).lim ?_
  change diagonal i j ➝ᶜ diagonal i j
  simp only [diagonal,Matrix.diagonal_apply]
  split
  · fin_cases i
    · exact (by rlim [] : -9 ➝ᶜ -9)
    · exact (by rlim [] : 3 ➝ᶜ 3)
    · exact (by rlim [] : 9 ➝ᶜ 9)
    · exact (by rlim [] : 9 ➝ᶜ 9)
  · exact .zero

omit [ArcTheory] [ElemTheory] in
theorem axes_ne : Fell ((f.axes x).det ≠ 0) :=
  (c.axes_det.fell_ne_zero (by norm_num)).mono fun e => fun z => e (by rw [z]; norm_num)

theorem det : (f.g (f.q x)).det ➝ᶜ -1 :=
  ((c.m_lim.det.div c.axes_det (by norm_num)).change (by
    rw [diagonal,Matrix.det_diagonal,Fin.prod_univ_four]
    change (-9:ℝ)*3*9*9/_ = _; norm_num)).congr (c.axes_ne.mono fun e => by
      simp only [Mold.crank,Matrix.det_mul,Matrix.det_transpose]
      field_simp)

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem scaled_y :
    p⁻¹ • (b).y ➝ᶜᵛ ![-(c.w.sign * 0.01), 0, 0, -(c.w.sign * c.α)] := by
  intro i; fin_cases i
  · exact (c.sign_lim.mul c.pitch).neg.congr (.of_forall (by
      intro; simp [Mold.crank,Mold.y,Mold.skew]; ring))
  · simpa [Mold.crank,Mold.y] using CLim.zero
  · exact (((c.sign_lim.mul (scaled_sin c.start_lim c.base.ne c.start_scaled)).mul c.cos_lim).change
      (show _ = 0 by simp)).congr (.of_forall (by intro; simp [Mold.crank,Mold.y]; ring))
  · exact (c.sign_lim.mul c.sin_scaled).neg.congr (.of_forall (by
      intro; simp [Mold.crank,Mold.y]; ring))

theorem z_lim : (b).z ➝ᶜᵛ ![0,0,1,0] := by
  intro i; fin_cases i
  · exact c.h_lim
  · exact (c.spin_lim.mul c.slope_lim).change (mul_zero _)
  · exact c.start_cos
  · exact c.h_lim

def stamp : ℝ := c.freq * c.w.sign * c.α * 0.0001

theorem stilt_det : (f.stilt x).det ➝ᶜ stamp c := by
  have z : f.zUp x ➝ᶜᵛ ![0,0,1,0] := by
    intro i; fin_cases i
    · exact c.h_lim
    · exact c.slope_lim
    · exact c.start_cos
    · exact c.h_lim
  have n : f.nUp x ➝ᶜᵛ ![1,0.0001,0,1] := by
    intro i; fin_cases i
    · exact .one
    · exact c.v_lim
    · exact c.n_lim 2
    · exact c.n_lim 3
  have m : f.stilt x ➝ᶜᵐ tetrad
      ![-(c.w.sign * 0.01),0,0,-(c.w.sign * c.α)] ![0,0,1,0] ![1,0,0,0]
      (c.freq • ![1,0.0001,0,1]) := by
    intro i j; fin_cases j
    · exact c.scaled_y i
    · exact z i
    · fin_cases i <;> first | exact .one | exact .zero
    · exact c.gain_lim.mul (n i)
  apply m.det.change
  rw [Matrix.det_succ_column _ 2,Finset.sum_eq_single 0]
  · rw [Matrix.det_fin_three]
    simp [tetrad,stamp,show (2:Fin 4).succAbove 1 = 1 by decide,
      show (2:Fin 4).succAbove 2 = 3 by decide]
    ring
  · intro i _ e
    apply mul_eq_zero_of_left
    apply mul_eq_zero_of_right
    fin_cases i
    · exact (e rfl).elim
    all_goals rfl
  · simp

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem stamp_ne : stamp c ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero c.freq_pos.ne' c.w.sign_ne) c.α_pos.ne') (by norm_num)

end Motor
end

/-! ## On the active aperture -/

namespace Mold
variable [Zoom] (f : Mold K)

def openAperture (a : K) := a / f.r.p ∈ Set.Ioo (0.045 : K) 1.155

theorem clamp_eq {a} (h : f.openAperture a) : f.clamp a = a := by
  have lo : rise (200*(a/f.r.p-0.04)) = 1 :=
    K.smoothTransition.one_of_one_le (by linear_combination 200 * h.1)
  have hi : rise (200*(1.16-a/f.r.p)) = 1 :=
    K.smoothTransition.one_of_one_le (by linear_combination 200 * h.2)
  rw [clamp,lo,hi]; ring

theorem unscale_scale (hs : f.r.s ≠ 0) (x) : f.unscale (f.scale x) = x := by
  funext i; fin_cases i <;> simp [scale,unscale,hs]

open Filter

variable [ArcTheory]

theorem unclamped (hp : f.r.p ≠ 0) (l : Vec K) (h : f.openAperture (l 1)) :
    f.atLabel =ᶠ[nhdsZ l] f.unscale := by
  have t : HolAt (fun x => x 1 / f.r.p) l :=
    (HolAt.id.apply 1).div (.const _) hp
  filter_upwards [t.contAtZ.tendsto.eventually (stable_interval h)] with u hu
  rw [atLabel,unscale,f.clamp_eq hu]

variable {f} {l x : Vec K}

theorem Lit.dj (i : f.Lit l x) (h : HolAt f.χ x) (v) :
    difZ f.guide.j l v = ![0,0,difZ f.χ x (f.unscale v) / f.r.s] := by
  have k : HolAt f.χ (f.unscale l) := by rwa [i.param]
  have w : HasDifZ (fun y => f.χ (f.atLabel y) / f.r.s) l v
      (difZ f.χ x (f.unscale v)/f.r.s) := by
    have u := k.hasDifZ_comp (f:=f.unscale) (f.unscale_dif (.id (x:=l) (v:=v)))
    rw [i.param] at u
    have j := (u.congr (i.active.symm.mono fun y e => congrArg f.χ e)).mul (.const f.r.s⁻¹)
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using j
  apply HasDifZ.difZ
  apply hasDifZ_pi_iff.mpr
  intro j; fin_cases j
  · exact HasDifZ.const f.C
  · exact HasDifZ.const (0:K)
  · exact w

def across : Vec K := ![0,1,0]

theorem Lit.twist (i : f.Lit l x) (h : HolAt f.χ x) :
    (f.shaft l x).twist / (f.shaft l x).tv = difZ f.χ x across / f.r.k := by
  rw [f.tv,Shaft.twist]
  dsimp only [shaft]
  rw [i.dj h,i.dj h]
  simp [tangent,dotProduct,Fin.sum_univ_three,across,unscale]
  field_simp [i.k_ne,i.s_ne]

omit [ArcTheory] in
theorem Lit.frame (i : f.Lit l x) (hp : f.r.p ≠ 0) :
    (f.guide.frame l).det = f.r.p * ((f.axes x).det * (f.stilt x).det) :=
  f.frame_det _ hp i.s_ne _ i.atLabel i.dif

omit [ArcTheory] in
theorem C00 (o : Shaft) : o.C 0 0 0 = bil (o.g 0) (o.U 0).1 (o.U 0).1 := rfl

variable {h : ℝ} {w : Scale}

theorem Lit.start [ShootAPI] (i : f.Lit l x) (r : (f.shaft l x).Ready h w 0) :
    (f.shaft l x).C 0 0 0 = (f.crank x).square := by
  rw [C00,i.u r,i.g]
  exact bil_change ..

omit [ArcTheory] in
theorem Lit.jac [ShaftAPI] (i : f.Lit l x) (r : (f.shaft l x).Ready h w 0) :
    ((f.shaft l x).jac 0).det = (f.guide.frame l).det := by
  have e := r.guide.det_launch
  change ((f.shaft l x).jac 0).det = _ * K.sqrt (f.guide.socket l (f.guide.j l)).delta at e
  rw [e,i.pure.delta,K.sqrt_one,mul_one]
  rfl

omit [ArcTheory] in
theorem Lit.volume [ShaftAPI] [LensTheory] (i : f.Lit l x) (r : (f.shaft l x).Ready h w 0)
    (hp : f.r.p ≠ 0) :
    ((f.shaft l x).C 0).det =
      -(f.g (f.q x)).det * (f.axes x).det^2 * (f.stilt x).det^2 := by
  have e := r.volume.det
  rw [i.g,i.lo,Matrix.det_one,i.jac r,i.frame hp] at e
  have j : ((f.shaft l x).d.j (f.shaft l x).ℓ 0)^2 = f.r.p^2 := by
    change (f.r.copy.sign * f.r.p)^2 = _
    rw [mul_pow,Copy.sign_sq,one_mul]
  rw [j] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  linear_combination e

variable (f)

theorem lit [ElemTheory]
    (hp : f.r.p ≠ 0) (hs : f.r.s ≠ 0) (hk : f.r.k ≠ 0)
    (hd : f.d = Dials.zoom) (he : f.unscale l = x) (ha : f.openAperture (x 1))
    (start : HolAt f.r.start (x 1))
    (t : ExpOK (f.r.start (x 1))) (u : ExpOK (-f.r.start (x 1)))
    (good : (f.crank x).Good) (g : (f.g (f.q x)).det ≠ 0)
    (axes : (f.axes x).det ≠ 0) (stilt : (f.stilt x).det ≠ 0) : f.Lit l x := by
  subst x
  have a := f.unclamped hp l ha
  have d v : difZ f.guide.q l v =
      f.axes (f.unscale l) *ᵥ (f.crank (f.unscale l)).push (f.unscale v) := by
    have w := f.q_dif (u:=f.unscale) hd (f.unscale_dif (.id (x:=l) (v:=v))) start t u
    exact (w.congr (a.symm.mono fun _ e => congrArg f.q e)).difZ
  exact ⟨hs,hk,hd,a,rfl,d,good,g,by
    rw [f.frame_det _ hp hs l (mem_nhdsZ.mp a).mem d]
    exact mul_ne_zero hp (mul_ne_zero axes stilt)⟩

end Mold

namespace Motor
variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Motor f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

theorem square_lim : (f.crank x).square ➝ᶜ 9 := by
  apply c.turns.square.val.lim
  simp only [Mold.ref_square]
  rlim [c.start_cos,c.spin_lim,c.slope_lim]
  norm_num

theorem across_lim : p * difZ f.χ x Mold.across ➝ᶜ -(1/(c.α - 0.01)^2) := by
  have u : (R).Good Mold.across := by
    apply FareCut.Fits.pi
    intro i; fin_cases i
    · exact .zero
    · exact Good.one
    · exact .zero
  apply (c.p_lim.good.pair.mul (c.χ_bill.dif u.pair)).lim
  refine ((c.cos_lim.div (c.width_scaled.pow 2) (pow_ne_zero _ c.gap.ne')).neg).congr ?_
  filter_upwards [c.base.ne,c.base_width.ne] with _ e w
  rw [f.trill_rate _ _ w,show (Mold.across 1 : K) = 1 by rfl]
  field_simp

variable {l : Labels}

theorem lit (hk : Fell (f.r.k ≠ 0)) (he : Fell (f.unscale l = x))
    (ha : Fell (f.openAperture a)) : Fell (f.Lit l x) := by
  filter_upwards [c.base.ne,c.s_pos,hk,c.d,he,ha,c.start_single.hol,
    c.start_lim.expOK,c.start_lim.neg.expOK,c.good,c.det.fell_ne_zero (by norm_num),
    c.axes_ne,c.stilt_det.fell_ne_zero c.stamp_ne] with _ p₁ s k d e w u v b g r m n
  exact f.lit p₁ s.ne' k d e w u v b g r m n

def panel := 27 * (stamp c)^2

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem panel_pos : 0 < panel c := mul_pos (by norm_num) (sq_pos_of_ne_zero c.stamp_ne)

local notation "o" => f.shaft l x
variable (i : Fell (f.Lit l x))
include i

theorem twist_lim (k : f.r.k ➝ᶜ 1) :
    p * ((o).twist / (o).tv) ➝ᶜ -(1/(c.α - 0.01)^2) :=
  ((c.across_lim.div k one_ne_zero).change (div_one _)).congr <|
    (i.and c.χ_bill.hol).mono fun t => by rw [t.1.twist t.2,mul_div_assoc]

theorem frame_sq : ((f.guide.frame l).det / p)^2 ➝ᶜ 81 * c.panel :=
  ((c.axes_det.mul (c.stilt_det.pow 2)).change (by unfold panel; ring)).congr <|
    (i.and c.base.ne).mono fun t => by rw [t.1.frame t.2,mul_div_cancel_left₀ _ t.2,mul_pow]

variable (r : Fell (∃ h w, (f.shaft l x).Ready h w 0))
include r

variable [ShootAPI]

theorem start : (o).C 0 0 0 / 9 ➝ᶜ 1 :=
  ((c.square_lim.div (by rlim [] : 9 ➝ᶜ 9) (by norm_num)).change (by norm_num)).congr <|
    (i.and r).mono fun ⟨j,_,_,k⟩ => by rw [j.start k]

omit c [GenericAPI.SizeTheory] [ElemTheory] in
theorem orthog : (o).C 0 0 1 / 9 ➝ᶜ 0 :=
  CLim.zero.congr <| (i.and r).mono fun ⟨j,_,_,k⟩ => by rw [j.cross k,zero_div]

variable [ShaftAPI] [LensTheory]

theorem radial : (o).C 0 1 1 / 9 ➝ᶜ c.panel := by
  have g : ((o).C 0).det / 81 ➝ᶜ c.panel := by
    refine ((((c.det.neg.mul c.axes_det).mul (c.stilt_det.pow 2)).div
      (by rlim [] : 81 ➝ᶜ 81) (by norm_num)).change (by unfold panel; ring)).congr ?_
    filter_upwards [i,r,c.base.ne] with _ j k e
    obtain ⟨_,_,k⟩ := k
    rw [j.volume k e]
  have h := c.start i r
  apply ((g.div h one_ne_zero).change (div_one _)).congr
  filter_upwards [i,r,h.fell_ne_zero one_ne_zero] with _ j k e
  obtain ⟨_,_,k⟩ := k
  apply (div_eq_iff e).mpr
  rw [Matrix.det_fin_two,j.cross k]
  ring

theorem rate
    (speed : Fell ((fun t => (difZ f.guide.ride (t,0) (0,1)).1) =ᶠ[nhdsZ l] f.guide.lead)) :
    difZ (o).G 0 1 1 1 ➝ᶜ 18 * (c.freq * leadRate * c.panel) := by
  have q : 1.25 ➝ᶜ 1.25 := by rlim []
  have k : f.desired x ➝ᶜ c.freq * leadRate := c.gain_lim.mul (q.ch_wall.div q.sh_wall
    (Real.sinh_pos_iff.mpr (by norm_num)).ne')
  refine ((by rlim [] : 18 ➝ᶜ 18).mul (k.mul (c.radial i r))).congr ?_
  filter_upwards [i,r,c.metric.hol,c.lead_bill.hol,c.χ_bill.hol,speed] with _ j d g b h v
  obtain ⟨_,_,d⟩ := d
  rw [j.tuned d g b h v]
  ring

end Motor

/-! ## Normalized initial phase -/

section
variable [Zoom]

theorem turn (t : K) (n : Vec K) :
    Round.turn t n = ![cos t*n 0 - sin t*n 1,sin t*n 0 + cos t*n 1,n 2] := by
  funext i; fin_cases i <;> rfl

theorem spin_turn (t : K) (n : Vec K) :
    let v := Round.axial (Round.turn t n)
    v ⬝ᵥ v = n ⬝ᵥ n - (n 2)^2 := by
  rw [turn]
  simp [Round.axial,vec3,dotProduct,Fin.sum_univ_three]
  have k : sin t^2 + cos t^2 = 1 := K.sin_sq_add_cos_sq _
  linear_combination ((n 0)^2 + (n 1)^2) * k

theorem turn_zero (n : Vec K) : Round.turn 0 n = n := by
  rw [turn, show (sin (0:K)) = 0 by exact K.sin_zero,
    show (cos (0:K)) = 1 by exact K.cos_zero]
  funext i; fin_cases i <;> simp

theorem self_nonneg (x : Vec K) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem pitch_sq_aux (x y : Vec K) :
    2*|x ⬝ᵥ y| ≤ x ⬝ᵥ x + y ⬝ᵥ y := by
  have p := self_nonneg (x-y)
  have q := self_nonneg (x+y)
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,dotProduct_comm y x] at p q
  rcases abs_cases (x ⬝ᵥ y) with h|h <;> rw [h.1] <;> linarith

theorem pitch_bound (s : K) (g : Background K) (z : Phase K) :
    2*|Round.pitch s g z| ≤ sdir z.1 ⬝ᵥ sdir z.1 - (sdir z.1 2)^2 + 1 := by
  rw [Round.pitch,Round.n,abs_neg]
  refine (pitch_sq_aux _ _).trans ?_
  rw [spin_turn]
  gcongr
  dsimp only [Round.front]
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq,inv_pow,
    K.sq_sqrt (self_nonneg _)]
  by_cases e : Round.W s g z ⬝ᵥ Round.W s g z = 0
  · simp [e]
  · rw [inv_mul_cancel₀ e]

namespace Mold
variable (f : Mold K) (x : Vec K)

def startVel := f.β • f.forward x

def phase : Phase K :=
  (f.q x, -(f.g (f.q x) *ᵥ f.startVel x))

def factor := f.β * (f.crank x).gain

theorem lead_factor : f.lead x = f.factor x • f.startVel x := by
  rw [lead,Crank.L,Matrix.mulVec_smul,startVel,factor,smul_smul,mul_right_comm f.β,←sq,
    f.β_sq,one_mul]
  rfl

/-- Pointwise hypotheses at a normalized start. -/
structure Ground : Prop where
  spin : f.r.s ≠ 0
  radius : 0 < f.radius x
  det : (f.g (f.q x)).det ≠ 0
  good : (f.crank x).Good

namespace Ground
variable {f x} (h : Ground f x)
include h

theorem vel : Geod.vel f.g (f.phase x) = f.startVel x := by
  simp only [Geod.vel,phase,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det),Matrix.one_mulVec,neg_neg]

theorem pace : Round.pace f.g (f.phase x) = 1 := by
  rw [Round.pace,h.vel,Round.T,startVel,Pi.smul_apply,forward,axes_date,smul_eq_mul,
    ←mul_assoc,←sq,f.β_sq,Crank.N_time,one_mul,one_mul]
  exact div_self (K.sqrt_pos.mpr (by norm_num)).ne'

theorem energy : Geod.energy f.g (f.phase x) = 0 := by
  rw [Geod.energy,h.vel,dotProduct_comm]
  change _ ⬝ᵥ (-_) / _ = _
  rw [dotProduct_neg,←Geod.bil,startVel,bil_smul,bil_smul',forward,bil_change]
  change -(f.β * (f.β * bil (f.crank x).m _ _)) / _ = _
  rw [h.good.null,mul_zero,mul_zero,neg_zero,zero_div]

theorem rad : Round.R f.r.s (f.phase x).1 =
    radial f.r.p f.r.copy (x 1) (f.r.start (x 1)) := by
  dsimp only [Round.R,phase]
  rw [f.srad_q x h.radius,Mold.radius,add_sub_cancel_left,mul_div_cancel_left₀ _ h.spin]

theorem v : Round.V f.r.s f.g (f.phase x) = f.β * f.v (x 1) := by
  rw [Round.V,h.vel,startVel,dotProduct_smul,forward]
  change f.β * (dr (f.q x) ⬝ᵥ _) / _ = _
  rw [f.dr_axes x h.radius,Crank.N_rad,mul_div_assoc]
  rw [show (f.crank x).v = f.r.s*f.v (x 1) from rfl,mul_div_cancel_left₀ _ h.spin]

theorem factor_ne : f.factor x ≠ 0 :=
  mul_ne_zero (by unfold β; split <;> norm_num) h.good.gain_ne

theorem seed (r : |radial f.r.p f.r.copy (x 1) (f.r.start (x 1))| ≤ 30)
    (v : |f.v (x 1)| ≤ 30) (a : 0.8 ≤ cos (x 1) * cos (f.r.start (x 1))) (z : 0.1 ≤ |f.q x 3|) :
    Round.Seed f.r.s f.g (f.phase x) where
  pace := h.pace
  null := h.energy
  rad := by rwa [h.rad]
  vel := by rw [h.v,β]; split <;> simpa
  pitch := by
    have k := pitch_bound f.r.s f.g (f.phase x)
    rw [show (f.phase x).1 = f.q x from rfl, f.dir_q x h.radius, tail_dot,pos,
        unit_unit] at k
    have e : (0.8:K)^2 ≤ (cos (x 1) * cos (f.r.start (x 1)))^2 :=
      pow_le_pow_left₀ (by norm_num) a _
    unfold tail at k
    split at k <;> simp [unit_last] at k <;> linear_combination k/2 + e/2
  good := Or.inr z

end Ground

theorem Lit.initial {f : Mold K} {x l} (i : f.Lit l x) :
    f.guide.start l (f.guide.j l) = Round.rescale (f.factor x) (f.phase x) := by
  rw [i.pure.start,i.q,i.lead,f.lead_factor]
  dsimp only [Round.rescale,phase]
  rw [Matrix.mulVec_smul,smul_neg]
  rfl

end Mold
end

namespace Motor
variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Motor f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

theorem ground : Fell (f.Ground x) := by
  filter_upwards [c.s_pos,c.rad_pos,c.det.fell_ne_zero (by norm_num),c.good]
    with _ s r d g
  exact ⟨s.ne',r,d,g⟩

theorem seed : Fell (Round.Seed f.r.s f.g (f.phase x)) := by
  have n : 30 ➝ᶜ 30 := by rlim []
  filter_upwards [c.ground,c.radial_lim.abs.fell_le n (by norm_num),
    c.v_lim.abs.fell_le n (by norm_num),
    (by rlim [] : 0.8 ➝ᶜ 0.8).fell_le (c.cos_lim.mul c.start_cos) (by norm_num),
    (by rlim [] : 0.1 ➝ᶜ 0.1).fell_le c.zenith (by norm_num)] with _ g r v t z
  exact g.seed r v t z

def speed := c.B * c.freq

omit [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory] in
theorem abs_speed : |speed c| = c.freq := by
  rw [speed,abs_mul,abs_of_pos c.freq_pos,Climate.B]
  split <;> simp

theorem factor_lim : f.factor x ➝ᶜ speed c := c.south_lim.mul c.gain_lim

theorem factor_bill : c.toClimate.BillAt f.factor :=
  (Bill.fixed c.south_lim.good).mul (c.gain_bill.left (fun h => h))

theorem phase_tab : (R).Tab x x f.phase f.phase :=
  have m : c.toClimate.BillAt (fun u => f.g (f.q u)) :=
    (c.metric.left (fun h => h)).pullTab (f:=f.q) (g:=f.q) c.q_tab
  have v : c.toClimate.BillAt f.startVel :=
    (Bill.fixed c.south_lim.good).smul (c.axes_bill.mulVec (c.n_bill.left (fun h => h)))
  c.q_tab.prodMk ((m.mulVec v).neg.tab)

end Motor

/-! ## Initial angles in the fixed (non-corotating) frame -/

namespace Mold
variable [Zoom] (f : Mold K) (x : Vec K)

def angle : Vec K :=
  f.β • tail f.r.south ((f.crank x).N 2 • side x + (f.crank x).N 3 • f.front x)

namespace Ground
variable {f x} (h : Ground f x)
include h

theorem n : Round.n 0 (f.phase x).1 = tail f.r.south (f.pos x) := by
  simp only [Round.n,phase,neg_zero,zero_div,zero_mul,turn_zero]
  exact f.dir_q x h.radius

theorem angle : Round.W 0 f.g (f.phase x) = f.angle x := by
  rw [Round.W,h.vel,Round.dn,h.n,startVel,dotProduct_smul]
  have u (t : K) (v : Pt K) : ksp (t • v) = t • ksp v := rfl
  simp only [phase,u,neg_zero,zero_div,zero_mul,turn_zero,zero_smul,sub_zero,forward,Mold.angle]
  rw [f.srad_q x h.radius, f.axes_sp, f.dr_axes x h.radius,
    tail_add,tail_smul,tail_smul,smul_add,smul_eq_mul,←smul_smul,add_sub_cancel_left,
    smul_comm _ f.β,inv_smul_smul₀ h.radius.ne']

end Ground

def look := f.β • tail f.r.south (f.front x)

theorem look_unit : f.look x ⬝ᵥ f.look x = 1 := by
  rw [look,smul_dotProduct,dotProduct_smul,tail_dot,front,unitDot_unitDot,smul_eq_mul,
    smul_eq_mul,mul_one,←sq,f.β_sq]

theorem looked :
    -(Round.axial (tail f.r.south (f.pos x)) ⬝ᵥ f.look x) = center f.r.copy (x 1) := by
  have k (v : Vec K) : Round.axial (tail f.r.south v) = f.β • tail f.r.south (spin v) := by
    simp only [tail,β]; split <;>
      funext i <;> fin_cases i <;> simp [Round.axial,vec3,spin]
  rw [k,look,smul_dotProduct,dotProduct_smul,tail_dot,smul_eq_mul,smul_eq_mul,←mul_assoc,
    ←sq,f.β_sq,one_mul,dotProduct_comm,front,pos,unitDot_spin,neg_neg]
  rfl

end Mold

end Ext.Relay.Wall.Launcher
end

section
namespace ZoomCalc.Cloud.Fare.Bill
open Ext Ext.Relay Ext.Relay.Wall Ext.Relay.Wall.Launcher

variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory]
variable {A : [Drop] → Type} [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
  [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
variable {x y : [Drop] → A} {R : Fare} {f g : [Drop] → A → Vec K}

theorem flip_tail (h : R.Bill x y f g) (s : [Drop] → Bool) :
    R.Bill x y (fun u => tail s (f u)) (fun u => tail s (g u)) := by
  have k := (zero.cons h).flip s
  have e [Drop] (v : Vec K) : tail s v = ksp (Wall.flip s (Matrix.vecCons 0 v)) := by
    rw [flip_space,sp_cons]
  simp only [e]
  exact pi fun i => k.apply i.succ

theorem axial (h : R.Bill x y f g) : R.Bill x y
    (fun u => Geod.Round.axial (f u)) (fun u => Geod.Round.axial (g u)) := by
  apply pi
  intro i; fin_cases i
  · exact (h.apply 1).neg
  · exact h.apply 0
  · exact .zero

end ZoomCalc.Cloud.Fare.Bill
end

namespace Ext.Relay.Wall.Launcher.Motor
open ZoomCalc ZoomCalc.Cloud ZoomCalc.Cloud.Fare Geod DSL Ops
open scoped Matrix
local notation "bil" => Geod.bil
open Filter
variable [Overcast] [GenericAPI.SizeTheory] [ArcTheory] [ElemTheory]
variable {f : FactoryLine} {x : Labels} (c : Motor f x)

local notation "p" => f.r.p
local notation "σ" => f.r.copy.sign
local notation "a" => x 1
local notation "R" => c.fare
include c

variable (g : Fell (∀ᶠ u in nhdsZ x, f.Ground u))
include g

theorem n_fixed : (R).Bill x x (fun u => Round.n 0 (f.phase u).1)
    (fun u => tail f.r.south (f.pos u)) :=
  (c.unit_bill.flip_tail f.r.south).congr
    (g.mono fun h => h.mono fun _ k => k.n.symm)
    (.of_forall EventuallyEq.rfl)

theorem w_fixed : (R).Bill x x (fun u => Round.W 0 f.g (f.phase u)) f.look := by
  have k := (((c.n_bill.apply 2).smul c.south_bill).add
    ((c.n_bill.apply 3).smul c.dot_bill)).flip_tail f.r.south
  simp only [Matrix.cons_val,zero_smul,one_smul,zero_add] at k
  have t : (R).Bill x x f.angle f.look :=
    (Bill.fixed c.south_lim.good).smul k
  exact t.congr (g.mono fun h => h.mono fun _ j => j.angle.symm) (.of_forall EventuallyEq.rfl)

theorem front_fixed : (R).Bill x x (fun u => Round.front 0 f.g (f.phase u)) f.look := by
  have k := c.w_fixed g
  have m := k.dotProduct k
  simp only [Mold.look_unit] at m
  have n := m.sqrt (CLim.one.base one_ne_zero) (.of_forall zero_le_one)
  simp only [K.sqrt_one] at n
  have t := (n.inv (CLim.one.base one_ne_zero)).smul k
  simp only [inv_one,one_smul] at t
  exact t

theorem pitch_fixed : (R).Bill x x (fun u => Round.pitch 0 f.g (f.phase u))
    (fun u => center f.r.copy (u 1)) := by
  have k := ((c.n_fixed g).axial.dotProduct (c.front_fixed g)).neg
  simp only [Mold.looked] at k
  exact k

end Ext.Relay.Wall.Launcher.Motor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
