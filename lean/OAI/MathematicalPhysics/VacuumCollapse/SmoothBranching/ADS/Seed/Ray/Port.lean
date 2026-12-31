module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray.Equator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APICassette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Deck.Slab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Port chart and model trajectory

Coordinates on the ray corridor. The spherical reciprocal chart
uses u as its first coordinate, even through scri. We use it both to
avoid switching charts on the trajectory and to keep the impulses
localized to short intervals of the evolution coordinate itself.
The slab time on our trajectories will be strictly increasing too.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix KArith RealLinear VRing

open _root_.Set _root_.Filter _root_.Matrix Hamilton
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

open Deck.Slab
open Real (sin cos)

/-! ### Coordinates -/

def loop (k : ℤ) : V 4 := vec4 0 (k*(2*Real.pi)) 0 0

def arm (q : V 4) := vec4 (q 0) (q 1) (1+q 2) (q 3)

def head (q : V 4) : V 4 := Ax.polar (arm q)

def land (D : Deck) (q : V 4) : V 4 := D.dock (head q)

lemma head_period (k : ℤ) : Function.Periodic head (loop k) := by
  intro q
  rw [head, show arm (q+loop k) = Ax.shiftZ (k*(2*Real.pi)) (arm q) by vring,
    Ax.polar_shiftZ_period, head]

lemma land_period (D : Deck) (k : ℤ) : Function.Periodic (land D) (loop k) :=
  fun q => congrArg D.dock (head_period k q)

lemma head_tx (q : V 4) :
    head q = tx (q 0) ((1+q 2) • Ax.unit (q 1) (q 3)) := rfl

lemma head_time (q : V 4) : head q 0 = q 0 := rfl

lemma head_tr (q : V 4) : head q = Ax.polar (q + vec4 0 0 1 0) :=
  congrArg Ax.polar (by vring)

lemma head_cd : ContDiff ℝ ∞ head := by
  rw [funext head_tr]
  exact Ax.contDiff_polar.comp (contDiff_id.add contDiff_const)

lemma head_diff (q : V 4) : DifferentiableAt ℝ head q :=
  head_cd.contDiffAt.differentiableAt (by decide)

lemma head_jac (q : V 4) : jacmat head q = Ax.polarJac (arm q) := by
  rw [funext head_tr, ← Ax.jacmat_polar, show arm q = q + vec4 0 0 1 0 by vring]
  ext
  simp [jacmat, pd, fderiv_comp_add_right]

/-- A fixed corridor in the domain of land. -/
def Here (q : V 4) : Prop :=
  q 0 ∈ Ioo (-1) 5 ∧ q 2 ∈ Ioo (-0.01) 0.5 ∧ |q 3| < Real.pi/2

lemma isOpen_here : IsOpen {q | Here q} :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter ((isOpen_Ioo.preimage
    (continuous_apply _)).inter (isOpen_lt (continuous_apply _).abs continuous_const))

lemma here_loop (q : V 4) (k : ℤ) : Here (q+loop k) ↔ Here q := by simp [Here,loop]

variable {q : V 4} {D : Deck}

namespace Here

variable (h : Here q)
include h

lemma radius : 0 < 1+q 2 := by rlinear [h.2.1]

lemma armDom : arm q ∈ Ax.polarDom := ⟨h.radius,h.2.2⟩

lemma cos_pos : 0 < cos (q 3) := Ax.cos_pos (q:=arm q) h.armDom

lemma head_det : (jacmat head q).det ≠ 0 := by
  rw [head_jac, ← Ax.jacmat_polar]; exact Ax.det_polar_ne h.armDom

lemma head_R : R (head q) = 1+q 2 := Ax.srad_polar h.armDom

lemma head_dir : dir (sp (head q)) = Ax.unit (q 1) (q 3) := by
  rw [head_tx, sp_tx, dir_smul h.radius]; simp [dir, Ax.rad_unit]

lemma head_v : Align.v (head q) = q 2 := by
  change R _ - 1 = _
  rw [h.head_R]; ring

lemma harbor {u} (hu : q 0 < u) : head q ∈ Seed.harbor u :=
  ⟨⟨show -2 < q 0 by rlinear [h.1], hu⟩, by rw [h.head_v]; rlinear [h.2.1]⟩

lemma head_image : head q ∈ Deck.Slab.image := by
  unfold Deck.Slab.image
  simp only [mem_ofPred, h.head_R, head_time, h.head_v]
  have hp : 0 < 4+q 0 := by rlinear [h.1]
  exact ⟨h.radius, hp, by karith [hp*h.2.1.1,h.1.2]⟩

variable (hD : D.Good)
include hD

lemma domain : land D q ∈ D.domain := (port_dock hD h.head_image).1

lemma port : D.port (land D q) = head q := (port_dock hD h.head_image).2

lemma ret : D.ret (land D q) = q 0 := congrFun (h.port hD) 0

variable [SlabAPI]

lemma depth : D.depth (land D q) = q 2 := by
  rw [← hD.geometry.port_v (h.domain hD), h.port hD, h.head_v]

lemma omg : D.omg (land D q) = R (land D q) * q 2 := by
  have := h.depth hD
  rw [Deck.depth, div_eq_iff (h.domain hD).1.ne'] at this
  rw [this,mul_comm]

lemma phase : D.phase (land D q) = label (q 0) := by
  rw [← (hD.geometry.label_ret (h.domain hD).2.1).2, h.ret hD]

omit [SlabAPI] in
lemma land_unique {q' : V 4} (h' : Here q') (e : land D q = land D q') :
    ∃ k, q' = q+loop k := by
  have he : head q = head q' := by rw [← h.port hD,e,h'.port hD]
  obtain ⟨k,hk⟩ := (Ax.polar_eq_polar_iff h.armDom h'.armDom).mp he
  exact ⟨k, by vring_mod [hk]⟩

lemma land_cd : ContDiffAt ℝ ∞ (land D) q := by
  have hd := (hD.geometry.port (h.domain hD)).cd_inv
  rw [h.port hD] at hd
  exact hd.comp q head_cd.contDiffAt

lemma land_diff : DifferentiableAt ℝ (land D) q :=
  (h.land_cd hD).differentiableAt (by decide)

lemma land_port :
    jacmat D.port (land D q) * jacmat (land D) q = jacmat head q := by
  rw [← jacmat_comp ((hD.geometry.port (h.domain hD)).cd.differentiableAt (by decide))
    (h.land_diff hD)]
  exact Filter.EventuallyEq.jacmat_eq <|
    Eventually.mono (isOpen_here.mem_nhds h) fun _ hy => Here.port hy hD

lemma land_det : (jacmat (land D) q).det ≠ 0 := by
  have := h.head_det
  rw [← h.land_port hD, det_mul] at this
  exact (mul_ne_zero_iff.mp this).2

end Here

/-! ### Port metric -/

def scale (D : Deck) (q : V 4) := D.factor (land D q) * R (land D q)

/-- Port metric from a slab metric. -/
def listen (D : Deck) (g : Form) (q : V 4) :=
  (scale D q ^ 2)⁻¹ • pull (g (land D q)) (jacmat (land D) q)

/-- Port metric directly from a rectangle. -/
def read (f : Form) (q : V 4) :=
  pull (f (head q)) (jacmat head q)

lemma period_jac {f : V 4 → V 4} {c : V 4} (h : Function.Periodic f c) :
    Function.Periodic (jacmat f) c := by
  intro q
  simp [jacmat,pd,period_fderiv h q]

lemma listen_period (D : Deck) (g : Form) (k : ℤ) :
    Function.Periodic (listen D g) (loop k) := by
  intro q
  simp [listen,scale,land_period D k _, period_jac (land_period D k) q]

lemma read_period (f : Form) (k : ℤ) :
    Function.Periodic (read f) (loop k) := by
  intro q
  simp [read,head_period k _, period_jac (head_period k) q]

lemma read_cd {f : Form} (hf : ContDiffAt ℝ ∞ f (head q)) :
    ContDiffAt ℝ ∞ (read f) q :=
  (hf.comp q head_cd.contDiffAt).pull (head_cd.contDiffAt.jacmat (by simp))

lemma read_model (h : Here q) (m J : ℝ) :
    pull (vaidyaEnd m (head q) + tailEnd (vec4 0 0 0 (-J)) (head q)) (jacmat head q) =
      model m J q := by
  simp only [head_jac, vaidyaEnd, Align.schwEnd, tailEnd, h.head_v,
    show rad (sp (head q)) = 1+q 2 from h.head_R, h.head_R, h.head_dir,
    pull, expand_mul, ← inv_pow]
  vring_mod [mul_inv_cancel₀ h.radius.ne', Real.sin_sq_add_cos_sq (q 1),
    Real.sin_sq_add_cos_sq (q 3)]

lemma tail_zero (z : V 4) : tailEnd 0 z = 0 := by vring

lemma tail_smul (t : ℝ) (p z : V 4) : t • tailEnd p z = tailEnd (t • p) z := by vring

lemma read_vaidya (h : Here q) (m : ℝ) : read (vaidyaEnd m) q = model m 0 q := by
  have e := read_model h m 0
  rw [show vec4 0 0 0 (-(0:ℝ)) = 0 by vring, tail_zero, add_zero] at e
  exact e

lemma read_schw (h : Here q) : read Align.schwEnd q = model 1 0 q := by
  rw [← read_vaidya h]
  have e : vaidyaEnd 1 = Align.schwEnd := by
    funext z; rw [vaidyaEnd,show @Eq (V 4) (tx (2*1-2) 0) 0 by vring, tail_zero,add_zero]
  rw [e]

namespace Here

variable [SlabAPI] (h : Here q) (hD : D.Good)
include h hD

lemma scale_pos : 0 < scale D q := mul_pos (hD.geometry.factor_pos _) (h.domain hD).1

lemma scale_cd : ContDiffAt ℝ ∞ (scale D) q :=
  (hD.geometry.cd_factor.comp_contDiffAt q (h.land_cd hD)).mul
    ((cdR (h.domain hD).1).comp q (h.land_cd hD))

lemma listen_cd {g : Form} (hg : ContDiffAt ℝ ∞ g (land D q)) :
    ContDiffAt ℝ ∞ (listen D g) q :=
  (((h.scale_cd hD).pow 2).inv (pow_ne_zero _ (h.scale_pos hD).ne')).smul
    ((hg.comp q (h.land_cd hD)).pull ((h.land_cd hD).jacmat (by simp)))

lemma listen_read {g f : Form} (e : g (land D q) = D.fromEnd f (land D q)) :
    listen D g q = read f q := by
  rw [listen,e,Deck.fromEnd,Coord.pullback,h.port hD,smul_pull,← pull_mul,h.land_port hD]
  exact inv_smul_smul₀ (pow_ne_zero 2 (h.scale_pos hD).ne') _

lemma listen_vaidya (m : ℝ) : listen D (D.vaidya m) q = model m 0 q := by
  rw [h.listen_read hD (hD.geometry.model.end_vaidya m (h.domain hD)).symm,
    read_vaidya h]

lemma listen_flat : listen D D.flat q = model 0 0 q := by
  have e : D.flat = D.vaidya 0 := by
    funext x
    simp [Deck.flat,Deck.vaidya,Deck.coeff]
  rw [e,h.listen_vaidya hD]

end Here

/-! ### The equatorial reflection -/

lemma head_shift (q : V 4) (b : ℝ) :
    head (q + vec4 0 b 0 0) = Ax.rot b (head q) := by
  rw [head, head, show arm (q + vec4 0 b 0 0) = Ax.shiftZ b (arm q) by vring,
    Ax.polar_shiftZ]

lemma jac_shift (q : V 4) (b : ℝ) :
    jacmat head (q + vec4 0 b 0 0) = Ax.rotM b * jacmat head q := by
  rw [← Ax.jacmat_rot _ (head q),
    ← jacmat_comp (((Ax.contDiff_rot_const (k:=1) b).contDiffAt).differentiableAt_one)
      (head_diff _), show Ax.rot b ∘ head = (fun q => head (q + vec4 0 b 0 0))
        from funext fun q => (head_shift q b).symm]
  simp [jacmat,pd,fderiv_comp_add_right]

lemma arm_mirror (q : V 4) :
    arm (mirror *ᵥ q) = vec4 (q 0) (q 1) (1+q 2) (-q 3) := by
  rw [expand_mv]; vring

lemma head_mirror (q : V 4) :
    head (mirror *ᵥ q) = Ax.rot Real.pi (turn (head q)) := by
  rw [head,arm_mirror]
  simp only [head, Ax.polar_eq, Ax.rot, turn, expand_mv, Real.cos_pi,
    Real.sin_pi, vec4_3, Real.cos_neg, Real.sin_neg]
  vring

lemma jac_mirror (q : V 4) :
    jacmat head (mirror *ᵥ q) * mirror =
      Ax.rotM Real.pi * (CEFE.parityQ * jacmat head q) := by
  simp only [head_jac, arm_mirror, Ax.polarJac, Ax.rotM, Real.cos_pi,
    Real.sin_pi, vec4_3, Real.cos_neg, Real.sin_neg, expand_mul]
  vring

lemma jac_radial (h : Here q) :
    jacmat head q *ᵥ vec4 0 0 1 0 = tx 0 (dir (sp (head q))) := by
  rw [h.head_dir, head_jac, expand_mv]
  vring

lemma read_symAxis {t t' start strength : ℝ} {f : Form}
    (h : Here q) (hs : Sails t f) (ho : Opening t' start strength f)
    (ht : q 0 < t) (ht' : q 0 < t') (he : 0 < read f q 1 1) (hn : 0 < read f q 3 3) :
    SymAxis (read f) q where
  cd := read_cd (hs.cd (h.harbor ht))
  axial b := by
    rw [read, head_shift, jac_shift, pull_mul, ho.axial (h.harbor ht'), read]
  reflect := by
    rw [read, head_mirror, ← pull_mul, jac_mirror, pull_mul,
      ho.axial ((turn_mem_harbor ..).mpr (h.harbor ht')), pull_mul, ho.parity (h.harbor ht'),
      read]
  symm := (hs.lorentz (h.harbor ht)).isSymm.pull _
  radial := by
    obtain ⟨a,ha,e⟩ := hs.radial (h.harbor ht)
    refine ⟨a,ha,?_⟩
    rw [read,pull_mulVec,jac_radial h,e,head_jac,expand_mv]
    vring
  east := he
  north := hn

lemma east_slot (f : Form) (q : V 4) :
    read f q 1 1 = bil (f (head q)) (Ax.axis (head q)) (Ax.axis (head q)) := by
  simp only [read, bil, pull, head_jac, expand_mul, expand_mv, dotProduct, expand_sum]
  vring

lemma drift_read (f : Form) : drift (read f) = Seed.drift f ∘ head := by
  funext q
  have m : read f q 0 1 = bil (f (head q)) Ax.dt (Ax.axis (head q)) := by
    simp only [read, bil, pull, head_jac, expand_mul, expand_mv, dotProduct, expand_sum]
    vring
  rw [drift, east_slot, m]
  simp [Seed.drift,div_eq_mul_inv]

lemma shear {f : Form} (h : Here q) (cd : ContDiffAt ℝ ∞ f (head q))
    (he : 0 < read f q 1 1) :
    fderiv ℝ (drift (read f)) q (vec4 0 0 1 0) = shearDrift f (head q) := by
  have ci := contDiffAt_pi.mp (contDiffAt_id (𝕜:=ℝ) (n:=∞) (x:=head q))
  have ca : ContDiffAt ℝ ∞ Ax.axis (head q) :=
    cd_vec4 contDiffAt_const (ci 2).neg (ci 1) contDiffAt_const
  rw [east_slot] at he
  have cg : ContDiffAt ℝ ∞ (Seed.drift f) (head q) :=
    (cd.bil contDiffAt_const ca).neg.div (cd.bil ca ca) he.ne'
  rw [drift_read,fderiv_comp _ (cg.differentiableAt (by decide)) (head_diff _),
    ContinuousLinearMap.comp_apply, ← jacmat_mulVec, jac_radial h, shearDrift]

lemma kick_read {f : Form} {t t' start strength : ℝ} {u z v : ℝ}
    (h : Here (axis u z v)) (hs : Sails t f) (ho : Opening t' start strength f)
    (ht : u < t) (ht' : u < t') (he : 0 < read f (axis u z v) 1 1)
    (hv : v ∈ Icc 0.25 0.42) :
    0 ≤ kick (read f) u z v ∧ (start ≤ u → strength ≤ kick (read f) u z v) := by
  rw [kick,shear h (hs.cd (h.harbor ht)) he]
  exact ho.opens (h.harbor ht')
    (by rw [head, Ax.polar_eq]; change _ * sin 0 = 0; simp) (by rw [h.head_v]; exact hv)

/-! ### Time in slab coordinates -/

def A (q : V 4) := (4+q 0)⁻¹
def F (q : V 4) := 2+(4+q 0)*q 2
def B (q : V 4) := q 2 / F q

lemma Here.Apos (h : Here q) : 0 < A q :=
  inv_pos.mpr (by rlinear [h.1])

lemma Here.Fpos (h : Here q) : 0 < F q := by
  have := h.head_image.2.2
  rw [head_time,h.head_v] at this
  exact this

lemma Here.subpos (h : Here q) : 0 < A q - B q :=
  sub_pos.mpr ((div_lt_iff₀ h.Fpos).mpr <| by
    have ne : (4+q 0) ≠ 0 := by rlinear [h.1]
    have := h.Apos
    unfold A F at *
    karith [this, inv_mul_cancel₀ ne * q 2])

lemma land_eq (h : Here q) (D : Deck) :
    land D q =
      D.unBase (tx (-A q - B q) ((A q - B q) • Ax.unit (q 1) (q 3))) := by
  simp only [land,Deck.dock,head_time,h.head_v,h.head_dir,A,B,F]

lemma land_R (h : Here q) (D : Deck) :
    R (land D q) = A q - B q := by
  rw [land_eq h]
  simp [Deck.unBase,R,rad_smul,Ax.rad_unit,abs_of_pos h.subpos]

lemma land_time (h : Here q) (D : Deck) :
    land D q 0 = (-A q - B q - D.bottom (A q - B q)) / D.lapse (A q - B q) := by
  rw [land_eq h]
  simp [Deck.unBase,R,rad_smul,Ax.rad_unit,abs_of_pos h.subpos]

lemma land_time_eq {q' : V 4} (D : Deck) (h : Here q) (h' : Here q')
    (e : q 0 = q' 0) (e' : q 2 = q' 2) :
    land D q 0 = land D q' 0 := by simp [land_time h,land_time h',A,B,F,e,e']

lemma land_time_zero (D : Deck) (h : Here q) (e : q 0 = 0) (e' : q 2 = 1/3) :
    land D q 0 = D.star := by
  rw [land_time h]
  norm_num [A,B,F,e,e',Deck.star]

section

variable (h : Here q)
include h

lemma deriv_A (w : V 4) (w0 : w 0 = 1) :
    HasDerivAt (fun t : ℝ => A (q+t • w)) (-(A q^2)) 0 := by
  refine (deriv_inv ((deriv_elem (test_line q w) 0).const_add 4) ?_).congr_deriv ?_
  · simpa using (show 4+q 0 ≠ 0 by rlinear [h.1])
  · simp [A,w0]

def thrust (q w : V 4) := ((q 2)^2 - 2*w 2) / F q^2

lemma deriv_B (w : V 4) (w0 : w 0 = 1) :
    HasDerivAt (fun t : ℝ => B (q+t • w)) (-(thrust q w)) 0 := by
  have u := deriv_elem (test_line q w) 0
  have v := deriv_elem (test_line q w) 2
  refine (v.div (((u.const_add 4).fun_mul v).const_add 2)
    (by simpa [F] using h.Fpos.ne')).congr_deriv ?_
  simp only [zero_smul,add_zero,w0,thrust,F]
  ring

variable [SlabAPI] (hD : D.Good)
include hD

lemma land_T : D.T (land D q) = -A q - B q := by
  rw [land_eq h]; exact congrFun (hD.geometry.base_unBase _) 0

lemma land_rate (w : V 4) (w0 : w 0 = 1) :
    D.lapse (R (land D q)) * fderiv ℝ (land D) q w 0 =
      A q^2 * (1 + D.slope (land D q)) + thrust q w * (1 - D.slope (land D q)) := by
  have t : Tendsto (fun t : ℝ => q+t • w) (𝓝 0) (𝓝 q) := by
    simpa using (test_line q w).continuousAt.tendsto
  have near := t.eventually (isOpen_here.mem_nhds h)
  have dx := test_deriv (h.land_diff hD) w
  have ddR := differentiableAt_rad (rad_pos_iff.mp (h.domain hD).1)
  have dr : HasDerivAt (fun t => R (land D (q+t • w)))
      (dir (sp (land D q)) ⬝ᵥ sp (fderiv ℝ (land D) q w)) (0:ℝ) := by
    rw [← fderiv_rad (rad_pos_iff.mp (h.domain hD).1)]
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using ddR.hasFDerivAt) dx.sp
  have dt : HasDerivAt (fun t => D.base (land D (q+t • w)))
      (jacmat D.base (land D q) *ᵥ fderiv ℝ (land D) q w) (0:ℝ) := by
    rw [jacmat_mulVec]
    exact HasFDerivAt.comp_hasDerivAt 0 (by simpa only [zero_smul,add_zero] using!
      ((hD.geometry.base (land D q)).cd.differentiableAt (by decide)).hasFDerivAt) dx
  have a := deriv_A h w w0
  have b := deriv_B h w w0
  have er := dr.unique ((a.sub b).congr_of_eventuallyEq (near.mono fun _ hy => land_R hy D))
  have et := (deriv_elem dt 0).unique ((a.neg.sub b).congr_of_eventuallyEq
    (near.mono fun _ hy => land_T hy hD))
  rw [hD.geometry.jac_base,tx_zero,er] at et
  karith [et]

end

/-- Region used in extending through the top of the slab. -/
def Room (D : Deck) (q : V 4) : Prop :=
  Here q ∧ land D q 0 ∈ Ioo 0 0.25001 ∧ R (land D q) < 0.27

lemma room_loop (D : Deck) (q : V 4) (k : ℤ) :
    Room D (q + loop k) ↔ Room D q := by simp [Room, here_loop, land_period D k q]

lemma isOpen_room [SlabAPI] (hD : D.Good) : IsOpen {q | Room D q} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro q ⟨h,ht,hr⟩
  have c := (h.land_cd hD).continuousAt
  exact inter_mem (isOpen_here.mem_nhds h) (inter_mem
    ((continuousAt_pi.mp c 0).eventually (isOpen_Ioo.mem_nhds ht))
    ((cR.continuousAt.comp c).eventually (gt_mem_nhds hr)))

lemma slope_room (hD : D.Good) {x : V 4} (ht : x 0 ∈ Ioo 0 0.25001) :
    D.slope x ∈ Icc (-1.00004) 0.00004 := by
  have bound (b : ℝ) (hb : 0 < b) :
      R x / √(R x ^ 2 + b ^ 2) ∈ Icc (0:ℝ) 1 := by
    have p := hb.trans_le (root_low (R x) b)
    exact ⟨div_nonneg (nn x) p.le, (div_le_one p).mpr (by rlinear [root_abs (R x) b])⟩
  have a := bound D.a (by rlinear [a_lim hD])
  have b := bound D.ε hD.eps.1
  simp only [Deck.slope]
  exact ⟨by karith [ht.2*a.2,a.1,ht.1*b.2],
    by karith [ht.2*a.1,a.2,ht.1*b.1]⟩

/-- Sufficiently positive for passage to slab time. -/
lemma clock_rate [SlabAPI] (hD : D.Good) (h : Room D q)
    (w : V 4) (w0 : w 0 = 1) (hw : 0.0001 ≤ thrust q w) :
    0 < fderiv ℝ (land D) q w 0 := by
  have a : A q < 1 := by
    unfold A; exact inv_lt_one_of_one_lt₀ (by rlinear [h.1.1])
  have a2 : A q ^ 2 < 1 := by karith [a*h.1.Apos,a]
  have s := slope_room hD h.2.1
  have o : 0.9 < 1 - D.slope (land D q) := by rlinear [s]
  have l : 0 < D.lapse (R (land D q)) := by rlinear [hD.geometry.lapse (R (land D q))]
  apply pos_of_mul_pos_right _ l.le
  rw [land_rate h.1 hD w w0]
  karith [s.1 * sq_nonneg (A q),a2,o,hw*o,hw]

lemma here_axis {u v : ℝ} (z : ℝ)
    (hu : u ∈ Ioo (-1) 5) (hv : v ∈ Ioo (-0.01) 0.5) : Here (axis u z v) :=
  ⟨hu,hv,(show |(0:ℝ)| < Real.pi/2 by rw [abs_zero]; positivity)⟩

/-- Corridor test for the limiting path. -/
structure Box (q : V 4) : Prop where
  here : Here q
  time : q 0 ∈ Icc 0 uEnd
  span : q 2 ∈ Ioo (-0.000003) 0.4

namespace Box

variable (h : Box q)
include h

lemma weight : F q ∈ Ioo 1.9 6 := by
  have u : 4+q 0 ∈ Icc 4 9 := by rlinear [h.here.1,h.time]
  have p : 0 < 4+q 0 := by rlinear [u]
  unfold F
  exact ⟨by karith [p*h.span.1,u.2], by karith [p*h.span.2,u.2]⟩

lemma Amax : A q ≤ 0.25 := by
  have p : 0 < 4+q 0 := by rlinear [h.time]
  rw [A, ← one_div, div_le_iff₀ p]; karith [h.time.1]

lemma interval : B q ∈ Ioo (-0.000002) 0.112 := by
  refine ⟨(lt_div_iff₀ h.here.Fpos).mpr (by karith [h.span.1,h.weight.1]),
    (div_lt_iff₀ h.here.Fpos).mpr ?_⟩
  by_cases p : q 2 ≤ 0
  · karith [p,h.weight.1]
  unfold F
  karith [lt_of_not_ge p*h.time.1,h.span.2]

lemma radius (D : Deck) : R (land D q) < 0.27 := by
  rw [land_R h.here]
  rlinear [h.Amax,h.interval]

variable [SlabAPI] (hD : D.Good)
include hD

lemma room : Room D q := by
  refine ⟨h.here, ?_,h.radius D⟩
  rw [land_time h.here]
  set r := A q - B q
  have rp : 0 < r := h.here.subpos
  have l := hD.geometry.lapse r
  have p : 0 < D.lapse r := by rlinear [l]
  have top : -r ≤ D.top r := by unfold Deck.top; rlinear [root_hi hD.eps.1 r, rp, hD.eps]
  have s : 0.7*(r+D.a) ≤ √(r^2+D.a^2) := by
    rw [Real.le_sqrt (by rlinear [rp,a_lim hD]) (by positivity)]
    karith [sq_nonneg (r-D.a),sq_nonneg r,sq_nonneg D.a]
  have bot : D.bottom r ≤ -0.7*r-1.7*D.a := by unfold Deck.bottom; rlinear [s]
  have e : D.lapse r = 4*(D.top r - D.bottom r) := rfl
  have er : r = A q - B q := rfl
  exact ⟨div_pos (by rlinear [er,h.Amax,h.interval,a_lim hD,bot]) p,
    (div_lt_iff₀ p).mpr (by rlinear [er,e,l,h.interval,top])⟩

lemma above (hv : q 2 < -0.000002) : 0.25 < land D q 0 := by
  have hb : B q < -0.0000001 :=
    (div_lt_iff₀ h.here.Fpos).mpr (by karith [hv,h.weight.2])
  rw [land_time h.here]
  set r := A q - B q
  have top : D.top r ≤ 0.00000002-r := by
    unfold Deck.top
    rlinear [root_abs r D.ε, hD.eps]
  have p : 0 < D.lapse r := by rlinear [hD.geometry.lapse r]
  rw [lt_div_iff₀ p, Deck.lapse]
  have e : r = A q - B q := rfl
  rlinear [top,hb,e]

end Box

lemma ref_box (σ z : ℝ) {u : ℝ} (hu : u ∈ Icc 0 uEnd) :
    Box (site (u,Ref.ray σ z u)) := by
  have hu' : u ∈ Ioo (-1) 5 := by unfold uEnd at hu; rlinear [hu]
  have hv := Ref.v_lo hu.2
  have hw := Ref.v_hi u
  exact ⟨here_axis (v:=Ref.v u) _ hu' (by rlinear [hv,hw]),hu,⟨hv,hw⟩⟩

lemma ref_above [SlabAPI] (hD : D.Good) (σ z : ℝ) :
    0.25 < land D (site (uEnd, Ref.ray σ z uEnd)) 0 :=
  (ref_box _ _ ⟨by unfold uEnd; norm_num,le_rfl⟩).above hD Ref.v_end

lemma ring_box (σ z : ℝ) : Box (site (0,ring z σ)) := by
  rw [← Ref.ini]; exact ref_box _ _ ⟨le_rfl,by unfold uEnd; norm_num⟩

lemma model_rate [SlabAPI] (hD : D.Good) {σ z m u : ℝ} {r : Pair}
    (hs : σ^2 = 1) (hr : r.2 ∈ Ioc 0 6) (hm : 0 ≤ m*r.1^3)
    (h : Box (site (u,axial z σ r))) :
    0 < fderiv ℝ (land D) (site (u,axial z σ r))
      (velocity (model m 0) (u,axial z σ r)) 0 := by
  apply clock_rate hD (h.room hD) _ rfl
  rw [velocity,vector_axis _ hs hr.1,thrust]
  have a : (1:ℝ)/6 ≤ r.2⁻¹ := by rw [← one_div (r.2)]; exact one_div_le_one_div_of_le hr.1 hr.2
  have a2 := pow_le_pow_left₀ (by norm_num) a 2
  have f2 := pow_le_pow_left₀ h.here.Fpos.le h.weight.2.le 2
  rw [le_div_iff₀ (sq_pos_of_pos h.here.Fpos)]
  change _ ≤ r.1^2 - 2*((r.1^2-2*m*r.1^3-r.2⁻¹^2)/2)
  karith [a2,f2,hm]

lemma ref_rate [SlabAPI] (hD : D.Good) {σ : ℝ} (hs : σ^2 = 1) (z : ℝ)
    {u : ℝ} (hu : u ∈ Icc 0 uEnd) :
    0 < fderiv ℝ (land D) (site (u,Ref.ray σ z u))
      (velocity (model 0 0) (u,Ref.ray σ z u)) 0 := by
  have hp : Ref.P u ≤ 6 := by
    have d : Ref.D u ≤ 1 := by
      unfold uEnd at hu; unfold Ref.D; karith [hu.1*hu.2,hu.1]
    unfold Ref.P
    karith [P₀_pos*d,P₀_mem.2]
  exact model_rate hD hs ⟨Ref.Ppos u,hp⟩ (by simp) (ref_box _ _ hu)

lemma pulse_rate [SlabAPI] (hD : D.Good) {σ m : ℝ} (hs : σ^2 = 1)
    (z : ℝ) (hm : 0 ≤ m) :
    0 < fderiv ℝ (land D) (site (0,ring z σ))
      (velocity (model m 0) (0,ring z σ)) 0 :=
  model_rate hD hs ⟨P₀_pos,(by rlinear [P₀_mem] : P₀ ≤ 6)⟩ (by dsimp; positivity) (ring_box ..)

/-! ### Scri minor

At scri consider the triple consisting of two tangent vectors to
a sheet (lowered) and the defining covector. This is a test for
non-tangency of the generator. -/

def triple (x y z : V 4) :=
  x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) +
    x 2 * (y 0 * z 1 - y 1 * z 0)

def cov (f : V 4 → ℝ) (x : V 4) : V 4 := fun i => pd i f x

def minorAt (G : Mat 4 4) (v w p : V 4) := triple (G *ᵥ v) (G *ᵥ w) p

def scriCov (D : Deck) (Ω : V 4 → ℝ) (q : V 4) :=
  (jacmat (land D) q)ᵀ *ᵥ cov Ω (land D q)

lemma cov_test (f : V 4 → ℝ) (x v : V 4) :
    v ⬝ᵥ cov f x = fderiv ℝ f x v :=
  (fderiv_apply_eq_sum_pd ..).symm

section

variable [SlabAPI] (hD : D.Good) (h : Here q)
include hD h

lemma scrape_of_minor {g : Form} {Ω : V 4 → ℝ} {v w : V 4}
    (hg : (g (land D q)).det ≠ 0)
    (hm : minorAt (listen D g q) v w (scriCov D Ω q) ≠ 0)
    (a b : ℝ) :
    Coord.gradUp g Ω (land D q) ≠ fderiv ℝ (land D) q (a • v + b • w) := by
  intro e
  have ep : scriCov D Ω q =
      (scale D q)^2 • (listen D g q *ᵥ (a • v + b • w)) := by
    rw [listen, smul_mulVec, smul_inv_smul₀ (pow_ne_zero _ (h.scale_pos hD).ne'),
      pull_mulVec, jacmat_mulVec, ← e, Coord.gradUp, mulVec_mulVec _ (g (land D q)),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), one_mulVec]
    rfl
  apply hm
  rw [ep, minorAt, mulVec_add, mulVec_smul, mulVec_smul]
  generalize (listen D g q *ᵥ v) = x, (listen D g q *ᵥ w) = y
  vring

lemma scriCov_test (ho : q 2 = 0) (v : V 4) :
    v ⬝ᵥ scriCov D D.defining q = scale D q * v 2 := by
  rw [scriCov,dotProduct_mulVec,vecMul_transpose,jacmat_mulVec,cov_test]
  have dx := test_deriv (h.land_diff hD) v
  have d : HasDerivAt (fun t : ℝ => D.defining (land D (q+t • v)))
    (fderiv ℝ D.defining (land D q) (fderiv ℝ (land D) q v)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l:=D.defining) (l':=fderiv ℝ D.defining (land D q)) _ (by simpa using
      (hD.geometry.cd_defining.contDiffAt.differentiableAt (by decide)
        (x := land D q)).hasFDerivAt) dx
  have t : Tendsto (fun t : ℝ => q+t • v) (𝓝 0) (𝓝 q) := by
    simpa using (test_line q v).continuousAt.tendsto
  have d' := (test_deriv ((h.scale_cd hD).differentiableAt (by decide)) v).fun_mul
    (deriv_elem (test_line q v) 2)
  simp only [zero_smul,add_zero,ho,mul_zero,zero_add] at d'
  refine d.unique (d'.congr_of_eventuallyEq ?_)
  filter_upwards [t.eventually (isOpen_here.mem_nhds h)] with y hy
  rw [Deck.defining, Here.omg hy hD, ← mul_assoc, scale]

lemma scriCov_eq (ho : q 2 = 0) :
    scriCov D D.defining q = vec4 0 0 (scale D q) 0 := by
  funext i
  have e := scriCov_test hD h ho (Pi.single i 1)
  rw [single_one_dotProduct] at e
  rw [e,Pi.single_apply]
  fin_cases i <;> simp

end

lemma scri_minor [SlabAPI] (hD : D.Good) {u z σ : ℝ} {r : Pair} (hs : σ^2 = 1)
    (hr : 0 < r.2) (h : Here (axis u z r.1))
    (ho : D.defining (land D (axis u z r.1)) = 0) :
    minorAt (model 0 0 (axis u z r.1)) (velocity (model 0 0) (u,axial z σ r))
      (vec4 0 1 0 0) (scriCov D D.defining (axis u z r.1)) ≠ 0 := by
  have hv : (axis u z r.1) 2 = 0 := by
    rw [Deck.defining,h.omg hD,← mul_assoc] at ho
    exact (mul_eq_zero.mp ho).resolve_left (h.scale_pos hD).ne'
  rw [velocity,vector_axis _ hs hr,scriCov_eq hD h hv,minorAt,expand_mv,expand_mv,model,
    show (axis u z r.1) 3 = 0 from rfl, Real.cos_zero]
  refine ne_of_eq_of_ne (b:=-(r.2⁻¹^2 * scale D (axis u z r.1))/2) ?_
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by positivity) (h.scale_pos hD).ne'))
      (by norm_num))
  vring_mod [hv]

/-! ### Ring phase

Near the ring we use the *linearization* of the comparison phase
in the port coordinates. The difference is quadratic in radial gap
everywhere on a neighborhood. Along an actual Hamiltonian path the
linear phase rate vanishes approximately, by:

* on the ring, with matched spatial momentum, the rate times a
  nonvanishing factor equals (up to sign) the native quadratic;
* varying position or momentum, the rate derivative is a linear
  combination of momentum mismatch and the momentum velocity.

The latter are small because of proximity to the Schwarzschild
circular ray. Here we give the two exact algebra/calculus identities.
-/

def nativePolar (q : V 4) : V 4 := vec4 (q 0 + (q 2)⁻¹) (q 1) (q 2)⁻¹ (q 3)

def nativeJac (v : ℝ) : Mat 4 4 :=
  rows4 (vec4 1 0 (-(v⁻¹^2)) 0) (vec4 0 1 0 0)
    (vec4 0 0 (-(v⁻¹^2)) 0) (vec4 0 0 0 1)

lemma native_polar [SlabAPI] (hD : D.Good) (h : Here q) (hv : 0 < q 2) :
    nativePolar q ∈ Ax.polarDom ∧
      D.native (land D q) = Ax.polar (nativePolar q) := by
  have ho : 0 < D.omg (land D q) := by
    rw [h.omg hD]; exact mul_pos (h.domain hD).1 hv
  refine ⟨⟨inv_pos.mpr hv,h.2.2⟩,?_⟩
  rw [← hD.geometry.link (h.domain hD) ho, h.port hD, Align.ef,h.head_v,h.head_dir]
  rfl

lemma gap_eq [SlabAPI] (hD : D.Good) (h : Here q) (hv : 0 < q 2) :
    Chamber.gap (D.native (land D q)) =
      |(q 2)⁻¹ - 3| + |(q 2)⁻¹ * sin (q 3)| := by
  obtain ⟨hp,e⟩ := native_polar hD h hv
  rw [Chamber.gap,e]
  exact congrArg (fun t => |t-3|+|(q 2)⁻¹ * sin (q 3)|) (Ax.srad_polar hp)

lemma cd_nativePolar (hv : q 2 ≠ 0) : ContDiffAt ℝ ∞ nativePolar q := by
  have i := contDiffAt_pi.mp (contDiffAt_id (𝕜:=ℝ) (x:=q) (n:=∞))
  exact cd_vec4 ((i 0).add ((i 2).inv hv)) (i 1) ((i 2).inv hv) (i 3)

lemma jac_nativePolar (hv : q 2 ≠ 0) : jacmat nativePolar q = nativeJac (q 2) := by
  suffices e : ∀ w, jacmat nativePolar q *ᵥ w = nativeJac (q 2) *ᵥ w from
    ext_of_mulVec_single fun _ => e _
  intro w
  rw [jacmat_mulVec]
  refine (test_deriv ((cd_nativePolar hv).differentiableAt (by decide)) w).unique ?_
  have d := deriv_elem (test_line q w)
  have i := deriv_inv (d 2) (by simpa using hv)
  refine (deriv_vec4 ((d 0).add i) (d 1) i (d 3)).congr_deriv ?_
  rw [zero_smul,add_zero,expand_mv]
  vring

lemma listen_native [SlabAPI] (hD : D.Good) (h : Here q) (hv : 0 < q 2) (f : Form) :
    listen D (D.fromNative f) q = pull (Coord.pullback Ax.polar f (nativePolar q))
      ((q 2) • nativeJac (q 2)) := by
  have ho : 0 < D.omg (land D q) := by rw [h.omg hD]; exact mul_pos (h.domain hD).1 hv
  have e : D.native ∘ land D =ᶠ[𝓝 q] Ax.polar ∘ nativePolar := by
    have v := ((continuous_apply (2 : Fin 4)).continuousAt (x:=q)).eventually (lt_mem_nhds hv)
    filter_upwards [isOpen_here.mem_nhds h, v] with y hy hv using (native_polar hD hy hv).2
  have jac := e.jacmat_eq
  rw [jacmat_comp ((hD.geometry.native ho.ne').cd.differentiableAt (by decide)) (h.land_diff hD),
      jacmat_comp (Ax.contDiff_polar.contDiffAt.differentiableAt_one)
        ((cd_nativePolar hv.ne').differentiableAt (by decide)),jac_nativePolar hv.ne'] at jac
  have d : D.defining (land D q) = scale D q * q 2 := by
    rw [Deck.defining, h.omg hD, ← mul_assoc, scale]
  rw [listen,Deck.fromNative,Coord.pullback,Coord.pullback,smul_pull,← pull_mul,
    jac,(native_polar hD h hv).2,d,mul_pow,mul_smul,
    inv_smul_smul₀ (pow_ne_zero 2 (h.scale_pos hD).ne'),pull_smul,pull_mul]

def linear (spin : ℝ) (q : V 4) :=
  q 1 - spin * q 0 + 27*spin*(q 2-1/3)

lemma psi_eq (hv : q 2 ≠ 0) (spin : ℝ) :
    Chamber.psi spin (nativePolar q) - linear spin q =
      -27*spin*(q 2)⁻¹*(q 2-1/3)^2 := by
  vring_mod [mul_inv_cancel₀ hv]

def tune (σ spin : ℝ) : V 3 := vec3 σ (σ*27*spin) 0

def rate (g : Form) (σ spin : ℝ) (z : Param) :=
  tune σ spin ⬝ᵥ (vector g z).1 - σ*spin

lemma deriv_linear {q : ℝ → V 4} {t σ : ℝ} {g : Form} {z : Param}
    (hq : HasDerivAt q (velocity g z) t) (hs : σ^2 = 1) (spin : ℝ) :
    HasDerivAt (fun t => linear spin (q t)) (σ * rate g σ spin z) t := by
  have d := deriv_elem hq
  refine (((d 1).sub ((d 0).const_mul spin)).add
    (((d 2).sub_const (1/3)).const_mul (27*spin))).congr_deriv ?_
  simp only [rate, dotProduct, Fin.sum_univ_three]
  vring_mod [hs]

section

variable {g : Form}

lemma rate_test {u t : ℝ} {f : ℝ → State} {w : State}
    (d : HasDerivAt f w t) (h : Sound g (u,f t)) (σ spin : ℝ) :
    HasDerivAt (fun t => rate g σ spin (u, f t))
      ((tune σ spin - (f t).2) ⬝ᵥ (fderiv ℝ (vector g) (u,f t) (0,w)).1 -
        (vector g (u,f t)).2 ⬝ᵥ w.1) t := by
  have df := h.vector_cd.differentiableAt (by decide)
  have e := deriv_taut h.diff df h.euler w
  change (vector g (u,f t)).2 ⬝ᵥ w.1 +
    (f t).2 ⬝ᵥ (fderiv ℝ (vector g) (u,f t) (0,w)).1 = 0 at e
  have dv := df.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const t u).prodMk d)
  refine (((hasDerivAt_const t (tune σ spin)).dotProduct (deriv_left dv)).sub_const
    (σ*spin)).congr_deriv ?_
  rw [sub_dotProduct, zero_dotProduct]
  karith [e]

lemma rate_ring [SlabAPI] (hD : D.Good) {f : Form}
    {σ spin : ℝ} (hs : σ^2 = 1) {z : Param} (h : Sound g z)
    (hm : (g (site z)).IsSymm)
    (hq : Here (site z)) (hr : site z 2 = 1/3)
    (hp : z.2.2 = tune σ spin)
    (he : g (site z) = listen D (D.fromNative f) (site z)) :
    9 * Chamber.quadratic spin f (nativePolar (site z)) =
      rate g σ spin z *
        (2*lapse g z + rate g σ spin z *
          bil (g (site z))⁻¹ (tx 1 0) (tx 1 0)) := by
  have euler : z.2.2 ⬝ᵥ (vector g z).1 = pitch g z := h.root.euler
  let A := ((site z) 2) • nativeJac (site z 2)
  let F := Coord.pullback Ax.polar f (nativePolar (site z))
  have e : g (site z) = pull F A := he.trans (listen_native hD hq (by rw [hr]; norm_num) f)
  have det := h.allows.1
  rw [e, pull_det_ne_iff] at det
  let p : V 4 := ![-spin,1,-2*spin,0]
  have col : Aᵀ *ᵥ ((3*σ) • p) =
      covector g z + rate g σ spin z • tx 1 0 := by
    unfold A
    rw [hr,rate,← hp,euler,expand_mv, covector]
    generalize pitch g z = p₀
    rw [hp]
    vring
  have k : bil (g (site z))⁻¹ (tx 1 0) (covector g z) = lapse g z := by
    rw [bil,h.tangent hm,dotProduct_smul,dotProduct,Fin.sum_univ_four]
    rw [velocity]
    generalize (vector g z).1 = v, lapse g z = l
    vring
  have b := bil_inv_pull F det.2 ((3*σ) • p) ((3*σ) • p)
  rw [col, ← e, bil_add_left,bil_add_right,bil_add_right,h.null hm,
    bil_smul_right, bil_smul_left, bil_smul_left, bil_smul_right,
    bil_smul_left, bil_smul_right, bil_comm hm.inv (covector g z), k] at b
  change 9 * bil F⁻¹ p p = _
  karith [b,hs * bil F⁻¹ p p]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Ray
