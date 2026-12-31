module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Diagonal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Pinion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereAngular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Weight

-- internal

/-!
# Pinions of the corner engine

Diagonal operators for mean, amplitude and phase; their regular-singular
leading parts; radial transport interpretation on the outer face.
And the Cartesian counterpart in the inner columns, on remodulated fields.
[V] K3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

noncomputable section

open ER Veil Focus
open scoped Accelerate FieldCache

public section
open Pinion -- internal

/-! ## The three operators (m, a, p: mean, amplitude, phase)

Under `Hub.Good`, always taking k ≠ 0:
`Gear`s for the three indicial solves. The levers are smooth
invertible functions (on the cylinder), of time only; they
normalize the operator so the indicial operator takes the
form `Root.act`, one of `r²Δ`, Euler field, or Euler field + 1.
-/

def mLever (h : Hub) : W := /-impl-/
  clock (knob h 3 1)

def aLever (h : Hub) (B : Branch) (k : ℤ) : W := /-impl-/
  clock (knob h 3 (ik k * (2 * σ B)))

def pLever (h : Hub) (B : Branch) : W := /-impl-/
  clock (knob h 1 (2 * σ B))

@[expose] def mGear (h : Hub) (f : Face) : Gear IdS :=
  ⟨f.meanOp h, .lap, mLever h⟩

@[expose] def aGear (h : Hub) (f : Face) (B : Branch) (k : ℤ) : Gear IdS :=
  ⟨f.ampOp h B k, .euler 0, aLever h B k⟩

@[expose] def pGear (h : Hub) (f : Face) (B : Branch) : Gear Unit :=
  ⟨fun u i => f.phaseOp h B (u i), .euler 1, pLever h B⟩

namespace Hub

/-- Unit to normalize the diagonal of the physical equation. -/
def pitch (h : Hub) : ℝ → ℂ := /-impl-/
  Pinion.knob h 2 1

end Hub
end

-- begin internal

namespace Pinion
open Set Filter Topology

/-!
# Frozen diagonals: calculation

By `Diagonals`, it suffices for all three indicial operators
to compute on the same `model h`. Evaluate at a cone point:

* brush derivative d is r times `light`, the lab projection
  of spatial derivatives. Second order slot is r² times
  the second light derivatives. Thus background is flat
  (constant in space, settings and drive zero). The mean
  operator (`mean_eq`) picks out r² spatial Laplacian
  by normalization of the frame.
* Phase gradient q is `line` in lab frame, null. Flux:
  vector obtained by raising its index; contracting d with
  this vector gives a multiple of Euler. For linearized
  eikonal in χ, get Euler + 1 (`phase`).
* For amplitude v, transport combines flux applied to its
  normalized derivative (`shade`) with Hessian trace
  term. Direct cancellation, leaving pure Euler (`transport`).
* The phase calculation is word-for-word the same on the
  inner face at radius ≥ 1, via `Mirrors`.
-/

section

/-! ## Pointwise pencil calculation -/

def evaluate (x : Pt) : W →+* ℂ := Pi.evalRingHom _ x

def evaluateDual (x : Pt) : DualNumber W →+* DualNumber ℂ where
  toFun z := ⟨z.fst x, z.snd x⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def base (S : Setup) (B : Branch) (x : Pt) : Pencil ℂ := (ink S B).map (evaluate x)

def inc (S : Setup) (k : ℤ) (G : Ten W) (dχ : W) (A : Ten W) (x : Pt) : Pencil ℂ :=
  Pencil.map (evaluate x) (S.brush.stroke k 0 G dχ A)

def shade (a : Brush) (s : Fin 4) (u : W) : W := a.d s u - a.ds s * u

def gradAmp (S : Setup) (u : Ten W) (x : Pt) : Four (Ten ℂ) :=
  fun s i => shade S.brush s (u i) x

theorem base_quiet (C : Plate) (χ : W) (x : Pt) :
    ((C.ink χ).map (evaluate x)).Quiet :=
  (C.quiet χ).map _

section
variable {S : Setup} {B : Branch} {x : Pt} {U : Ten ℂ}
local notation "P" => (base S B x)

theorem phase_eq (u : W)
    (hu : Raw.IsInv (P).G U) (hn : Raw.quad U (P).q = 0) :
    (Pencil.eik (dual S B 0 0 u 0)).snd x =
      Raw.det (P).G * (2 * Raw.bil U (P).q (fun s => S.brush.qVar u s x)) := by
  let Q := inc S 0 0 u 0 x
  have z : (Pencil.eik (dual S B 0 0 u 0)).snd x = (Pencil.eik (withVar P Q)).snd :=
    congrArg TrivSqZeroExt.snd (Pencil.map_eik (evaluateDual x) (dual S B 0 0 u 0))
  rw [z, Pencil.eik_var hu hn]
  have zero : Raw.quad Q.G (Raw.mv U (P).q) = 0 := by
    rw [show Q.G = 0 from rfl]
    simp [Raw.quad, Raw.bil, unpack]
  rw [Pencil.eikDiag, zero, sub_zero]
  rfl

variable {n : ℂ}

theorem wave_eq (st : (P).Standing U n)
    (k : ℤ) (G : Ten W) (dχ : W) (A : Ten W) (l : IdS) :
    (Pencil.wave (dual S B k G dχ A) l).snd x =
      (P).waveDiag U n (inc S k G dχ A x) l := by
  have h := Pencil.map_wave (evaluateDual x) (dual S B k G dχ A) l
  change _ = Pencil.wave (withVar P (inc S k G dχ A x)) l at h
  rw [Pencil.wave_var st] at h
  exact congrArg TrivSqZeroExt.snd h

theorem amp_eq (st : (P).Standing U n) (hp : (P).p = 0) (k : ℤ) (u : Ten W) (l : IdS) :
    ampBlock B k S u l x =
      Raw.det (P).G ^ 3 * ik k * (P).transport U (sample u x) (gradAmp S u x) l := by
  let Q := inc S k 0 0 u x
  have hs : Q.slow = 0 := by
    funext j
    cases j with
    | g | data => rfl
    | p s _ =>
      change S.brush.d s 0 x = 0
      rw [Brush.d_zero]; rfl
    | q s t _ =>
      change shade S.brush s (S.brush.d t 0) x = 0
      simp [shade, Brush.d_zero]
  rw [ampBlock, wave_eq st]
  change (P).waveDiag U n Q l = _
  rw [Pencil.waveDiag, hp, hs, zero_smul, add_zero,
    ((P).slow.linF_linear ..).map_zero, show Q.drive = 0 from rfl, sub_self, smul_zero, zero_add,
    show Q.dot = ik k • sample u x from rfl, show Q.dot1 = ik k • gradAmp S u x from rfl,
    Pencil.transport_smul st.inv, smul_smul]
  rfl

end

/-! ## Frozen phase and its Hessian trace -/

variable {h : Hub} {x : Pt}
variable (hh : h.Good)
variable (B : Branch)
local notation "brush" => (Plate.brush (Setup.toPlate (model h)))
local notation "P" => (base (model h) B x)
local notation "V" => (U h (x 0))
local notation "μ" => (L h (x 0))

def n (i : Fin 3) : W := complexify (fun x => dir x i)
def r : W := complexify rad

def line (B : Branch) : Four W :=
  Fin.cases 1 (fun i x => σ B * n i x)

theorem radial (i : Fin 3) : r x * n i x = x i.succ := by
  rw [r, n, complexify, complexify, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (congrFun (len_smul_ang (X.tail x)) i)

theorem pd_r (hx : 0 < rad x) (i : Fin 3) : pd i.succ r x = n i x := by
  change pd i.succ (fun y => Complex.ofRealCLM (rad y)) x = _
  rw [pd_clm _ _ ((cat_rad hx).diff le_top), pd_rad hx]
  rfl

theorem r_reg (hx : 0 < rad x) : CAt ⊤ r x := cat_real (cat_rad hx)

theorem n_reg (hx : 0 < rad x) (i : Fin 3) : CAt ⊤ (n i) x :=
  cat_real (contDiffAt_pi.mp (cat_dir hx) i)

theorem n_sum (hx : 0 < rad x) : ∑ i : Fin 3, n i x ^ 2 = 1 := by
  have h : len (dir x) = 1 := ang_mem (rad_pos.mp hx)
  have e := (len_sq (dir x)).symm
  rw [h, one_pow] at e
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one]
    using! congrArg Complex.ofReal e

theorem pd_n (hx : 0 < rad x) (i : Fin 3) :
    r x * pd i.succ (n i) x = 1 - n i x ^ 2 := by
  have e : (fun y => r y * n i y) =ᶠ[𝓝 x] fun y => Complex.ofRealCLM (y i.succ) :=
    Eventually.of_forall fun _ => radial i
  have p := pd_congr i.succ e
  rw [pd_mul _ ((r_reg hx).diff le_top) ((n_reg hx i).diff le_top), pd_r hx,
    pd_clm (f := fun y : Pt => y i.succ) _ _ (by fun_prop),
    pd_apply (f := fun y => y) _ differentiableAt_id, pd_id, axis_apply, ite_eq_left rfl,
    show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one] at p
  linear_combination p

theorem line_reg (hx : 0 < rad x) (i : Fin 4) : CAt ⊤ (line B i) x := by
  cases i using Fin.cases
  · exact contDiffAt_const
  · simp only [line, Fin.cases_succ]
    exact contDiffAt_const.mul (n_reg hx _)

theorem divergence (hx : 0 < rad x) :
    r x * ∑ i : Fin 3, pd i.succ (line B i.succ) x = 2 * σ B := by
  rw [Finset.mul_sum]
  have p (i : Fin 3) : r x * pd i.succ (line B i.succ) x = σ B * (1 - n i x ^ 2) := by
    rw [line, Fin.cases_succ,
      pd_mul _ (differentiableAt_const (σ B)) ((n_reg hx i).diff le_top),
      pd_const, zero_mul, zero_add, mul_left_comm, pd_n hx]
  simp [p, ← Finset.mul_sum, Finset.sum_sub_distrib, n_sum hx]
  ring

theorem model_d (s : Fin 4) (u : W) :
    (brush).d s u = fun y => r y * h.light 0 s u y := by
  unfold Brush.d
  rw [show (brush).scale = 0 from rfl, zero_mul, ite_self, zero_add]
  funext y
  rw [light_zero_mode, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Z_space, Pi.mul_apply, Complex.real_smul, mul_left_comm]
  rfl

theorem model_ds (hx : 0 < rad x) (s : Fin 4) :
    (brush).ds s x = h.light 0 s r x := by
  rw [Brush.ds, light_zero_mode, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_r hx]
  change _ * (↑(pd i.succ rad x) : ℂ) = _
  rw [pd_rad hx]
  rfl

theorem q_val (hx : 0 < rad x) (s : Fin 4) :
    (P).q s = (if s = 0 then 1 else 0) + h.light 0 s r x * σ B := by
  change (axisQ (brush).d (brush).ds (fun _ => σ B) s) x = _
  simp [axisQ, model_ds hx, model_d, light_zero_mode]
  split_ifs <;> rfl

include hh

theorem q_frame (hx : x ∈ h.cone) (s : Fin 4) :
    (P).q s = framed h (line B) s x := by
  rw [q_val B hx.2, framed, lab, Fin.sum_univ_succ, wire_time hh hx.1, light_zero_mode]
  simp [pd_r hx.2, Finset.sum_mul, line, mul_assoc, mul_comm (σ B)]

theorem q_bil (hx : x ∈ h.cone) (v : Four ℂ) :
    Raw.bil V (P).q (lab h (x 0) v) =
      μ * (-v 0 + σ B * ∑ i : Fin 3, n i x * v i.succ) := by
  rw [show (P).q = lab h (x 0) (fun i => line B i x) from funext (q_frame hh B hx),
    bil_lab hh (Hub.clocks_of_times hx.1)]
  simp [line, Finset.mul_sum, mul_assoc]

theorem null (hx : x ∈ h.cone) : Raw.quad V (P).q = 0 := by
  unfold Raw.quad
  nth_rw 2 [show (P).q = lab h (x 0) (fun i => line B i x) from funext (q_frame hh B hx)]
  rw [q_bil hh B hx]
  simp [line, mul_left_comm (n _ _), ← Finset.mul_sum, ← sq, n_sum hx.2, σ_sq]

theorem trQ (hx : x ∈ h.cone) : (P).trQ V = μ * (2 * σ B) := by
  let u := (ink (model h) B).q
  have e (s) : u s =ᶠ[𝓝 x] framed h (line B) s :=
    (h.open_cone.eventually_mem hx).mono fun _ hy => q_frame hh B hy s
  calc
    _ = r x * trc h (x 0) (fun s t => h.light 0 s (u t) x) := by
      unfold trc Pencil.trQ
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      change _ * (brush).d s (u t) x = _
      rw [model_d, mul_left_comm]
    _ = _ := by
      rw [tr_light hh hx.1 (line_reg B hx.2) e, show ik 0 = 0 by simp [ik], zero_mul,
        neg_zero, zero_add, mul_left_comm, divergence B hx.2]

local notation "v" => (Raw.mv V (Pencil.q P))

theorem flux (hx : x ∈ h.cone) (u : W) :
    v ⬝ᵥ (fun s => h.light 0 s u x) =
      μ * (σ B * ∑ i : Fin 3, n i x * pd i.succ u x) := by
  rw [dotProduct_comm, Raw.dot_mv, Raw.bil_comm]
  simp only [light_framed hh hx.1, framed]
  rw [q_bil hh B hx]
  simp [jet, ik]

theorem flux_ds (hx : x ∈ h.cone) :
    v ⬝ᵥ (fun s => (brush).ds s x) = μ * σ B := by
  simp only [model_ds hx.2]
  rw [flux hh B hx]
  simp [pd_r hx.2, ← sq, n_sum hx.2]

theorem flux_d (hx : x ∈ h.cone) (u : W) :
    v ⬝ᵥ (fun s => (brush).d s u x) = μ * σ B * (Root.euler 0).act u x := by
  simp only [model_d]
  rw [show (fun s => r x * h.light 0 s u x) = r x • (fun s => h.light 0 s u x) from rfl,
    dotProduct_smul, flux hh B hx, smul_eq_mul, mul_left_comm, mul_left_comm (r x)]
  simp [Finset.mul_sum (a := r x), ← mul_assoc, radial, Root.act, Complex.real_smul]

theorem flux_shade (hx : x ∈ h.cone) (u : W) :
    v ⬝ᵥ (fun s => shade brush s u x) =
      μ * σ B * ((Root.euler 0).act u x - u x) := by
  have e : (fun s => shade brush s u x) =
      (fun s => (brush).d s u x) - u x • (fun s => (brush).ds s x) := by
    funext s; simp [shade, mul_comm]
  rw [e, dotProduct_sub, dotProduct_smul, flux_d hh B hx, flux_ds hh B hx,
    smul_eq_mul, mul_sub, mul_comm (u x)]

theorem flux_phase (hx : x ∈ h.cone) (u : W) :
    Raw.bil V (P).q (fun s => (brush).qVar u s x) =
      μ * σ B * (Root.euler 1).act u x := by
  have e : (fun s => (brush).qVar u s x) =
      u x • (fun s => (brush).ds s x) + (fun s => (brush).d s u x) := by
    funext s; simp [Brush.qVar, mul_comm]
  rw [e, Raw.bil_comm, ← Raw.dot_mv, dotProduct_comm, dotProduct_add, dotProduct_smul,
    flux_ds hh B hx, flux_d hh B hx, smul_eq_mul]
  simp [Root.act]
  ring

/-! ## Phase, including the far part of the inner face -/

omit hh

structure Mirrors (h : Hub) (B : Branch) (x : Pt) (S : Setup) : Prop where
  G : (base S B x).G = bulk h (x 0)
  phase : S.phase B = (model h).phase B
  d (s u) : S.brush.d s u x = (model h).brush.d s u x
  ds (s) : S.brush.ds s x = (model h).brush.ds s x

theorem mirrors : Mirrors h B x (model h) := ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem far (hr : 1 ≤ rad x) : Mirrors h B x (live h .inner) := by
  have e : (live h .inner).brush.radius =ᶠ[𝓝 x] (brush).radius := rho_germ hr
  refine ⟨rfl, rfl, fun s u => ?_, fun s => ?_⟩
  · simp only [Brush.d, Z_time, Z_space, Pi.add_apply, Finset.sum_apply,
      Pi.mul_apply, e.eq_of_nhds]
    rfl
  · simp only [Brush.ds, Finset.sum_apply, Pi.mul_apply, complexify, pd_congr _ e]
    rfl

variable {S : Setup}

theorem mirror_q (hm : Mirrors h B x S) : (base S B x).q = (P).q := by
  funext s
  change axisQ S.brush.d S.brush.ds (S.phase B) s x = _
  simp only [axisQ, Pi.add_apply, Pi.mul_apply, hm.phase, hm.ds, hm.d]
  rfl

theorem pc_ne : 2 * σ B ≠ 0 := mul_ne_zero (by norm_num) (σ_ne B)

include hh

theorem eik (hx : x ∈ h.cone) (hm : Mirrors h B x S) :
    (ink S B).eik x = 0 := by
  have hi : Raw.IsInv (base S B x).G V := hm.G.symm ▸ inverse hh (Hub.clocks_of_times hx.1)
  calc
    _ = (base S B x).eik := Pencil.map_eik (evaluate x) _
    _ = 0 := by rw [Pencil.eik_eq hi, mirror_q B hm, null hh B hx, mul_zero]

theorem phase (hx : x ∈ h.cone) (hm : Mirrors h B x S) (u : W) :
    (Pencil.eik (dual S B 0 0 u 0)).snd x * pLever h B x = (Root.euler 1).act u x := by
  have ht := Hub.clocks_of_times hx.1
  have hi : Raw.IsInv (base S B x).G V := hm.G.symm ▸ inverse hh ht
  have e : (fun s => S.brush.qVar u s x) = fun s => (brush).qVar u s x := by
    funext; simp [Brush.qVar, hm.d, hm.ds]
  apply adjust hh 1 (pc_ne B) ht
  rw [phase_eq u hi (by rw [mirror_q B hm, null hh B hx]), e,
    mirror_q B hm, hm.G, det_bulk, flux_phase hh B hx]
  ring

/-! ## Standing frozen base -/

theorem model_d2 (hx : x ∈ h.cone) {u : W} (hu : CAt ⊤ u x) (s t : Fin 4) :
    shade brush s ((brush).d t u) x = r x ^ 2 * h.light 0 s (h.light 0 t u) x := by
  rw [shade, model_d, model_d, Pi.sub_apply, Pi.mul_apply, model_ds hx.2,
    light_mul (r_reg hx.2) (light_reg hh hx.1 hu _ _)]
  ring

omit hh in
theorem ports (i : Port) : (P) (.port i) = 0 := by
  have hi : i.weight ≠ 0 := by
    cases i with
    | setting j => cases j <;> simp [Port.weight, IdD.weight]
    | drive _ => exact OfNat.ofNat_ne_zero _
  change ((0 : W)^i.weight * (model h).bg (.port i)) x = 0
  rw [zero_pow hi, zero_mul]; rfl

theorem slow_flat (hx : x ∈ h.cone) : (P).slow = Inp.mk (P).G 0 0 0 := by
  funext i
  cases i with
  | g => rfl
  | data => exact ports B _
  | p s l =>
    change (brush).d s (h.innerMetric l) x = 0
    simp only [model_d, light_base hh hx.1, mul_zero]
  | q s t l =>
    change shade brush s ((brush).d t (h.innerMetric l)) x = 0
    have e : h.light 0 t (h.innerMetric l) =ᶠ[𝓝 x] 0 :=
      (h.open_cyl.eventually_mem hx.1).mono fun _ hy => light_base hh hy l t
    rw [model_d2 hh hx, light_vanish e, mul_zero]
    exact clock_reg (bulk_reg hh (Hub.clocks_of_times hx.1) l)

theorem standing (hx : x ∈ h.cone) : (P).Standing V (N h (x 0)) :=
  Pencil.standing_flat (inverse hh (Hub.clocks_of_times hx.1))
    (normalized hh (Hub.clocks_of_times hx.1))
    (base_quiet (model h).toPlate ((model h).phase B) x) (slow_flat hh B hx)
    (funext fun _ => ports B _)

/-! ## Amplitude: Hessian trace cancels derivative on radial weight -/

theorem transport (hx : x ∈ h.cone) (u : Ten W) (l : IdS) :
    (P).transport V (sample u x) (gradAmp (model h) u x) l =
      μ * (2 * σ B) * (Root.euler 0).act (u l) x := by
  rw [Pencil.transport_flat _ _ (slow_flat hh B hx), trQ hh B hx,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  change 2 * (v ⬝ᵥ (fun s => shade brush s (u l) x)) + μ * (2 * σ B) * u l x = _
  rw [flux_shade hh B hx]
  ring

/-! ## Mean -/

theorem mean_lap (hx : x ∈ h.cone) (u : Ten W) (l : IdS) (hu : CAt ⊤ (u l) x) :
    Raw.wave V (inc (model h) 0 u 0 0 x).G2 l = μ * Root.lap.act (u l) x := by
  calc
    _ = r x ^ 2 * trc h (x 0) (fun s t => h.light 0 s (h.light 0 t (u l)) x) := by
      unfold trc Raw.wave
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      change _ * shade brush s ((brush).d t (u l)) x = _
      rw [model_d2 hh hx hu, mul_left_comm]
    _ = _ := by
      rw [tr_light_light hh hx.1 hu, mul_left_comm]
      simp [Root.act, Complex.real_smul, r, complexify]

theorem mean_eq (hx : x ∈ h.cone) (u : Ten W) (l : IdS) (hu : CAt ⊤ (u l) x) :
    (Pencil.wave (dual (model h) B 0 u 0 0) l).snd x * mLever h x = Root.lap.act (u l) x := by
  let Q := inc (model h) 0 u 0 0 x
  have d : Q.dot = 0 := by
    funext i
    change spinK 0 0 x = 0
    simp [spinK]
  have d1 : Q.dot1 = 0 := by
    funext s i
    change spinK 0 (shade brush s 0) x = 0
    simp [spinK]
  have st := standing hh B hx
  apply adjust hh 3 one_ne_zero (Hub.clocks_of_times hx.1)
  rw [wave_eq st, Pencil.waveDiag_flat st.inv st.norm (slow_flat hh B hx) Q rfl rfl,
    show (P).p = 0 from rfl, zero_smul, add_zero, d, d1, Pencil.transport_zero st.inv, add_zero,
    Pi.smul_apply, smul_eq_mul, mean_lap hh hx u l hu,
    show (P).G = bulk h (x 0) from rfl, det_bulk, mul_one, mul_assoc]

end

/-!
# Outer flow calculation

Reuse the pointwise diagonal formulas:

* Static lab data give standing base. Slots weighted lab values (`slow`).
* The ray optics read back our base phase gradient and associated
  null generator field (`mv`, `null`), so phase correction is radial
  transport.
* For amplitude transport we need the slots in addition for the phase
  Hessian and amplitude including derivatives. This gives exactly the
  lab front operator with the scaling (`front`).
* Thus flow properties `PhaseFlow` and `AmpFlow` by `Ray`.
-/

namespace Flow
variable {h : Hub} {x : Pt} (hh : h.Good) (B : Branch)

local notation "S" => (live h Face.outer)
local notation "P" => (base S B x)
local notation "y" => (Axis.lab (Hub.ax h) x)

def raised (h : Hub) (x : Pt) : Ten ℂ := fun i => invTen (h.g (h.ax.lab x)) i
def normal (h : Hub) (x : Pt) : ℂ := normalizer (h.g (h.ax.lab x))

local notation "V" => (raised h x)

include hh

/-! ## Base equation -/

section
variable (χ : W)
local notation "Q" => (Pencil.map (evaluate x) (Plate.ink (Setup.toPlate S) χ))

theorem g_reg (hx : x ∈ h.punct) : CAt ⊤ h.g y :=
  (hh.base x (h.dom_sub hx.1)).self_of_nhds.2.1

theorem g_look (l : IdS) :
    Look h 0 0 ((S).bg (.bulk l)) (fun z => h.g z l) where
  lab x hx := by
    rw [Hub.there, add_zero]
    exact cat_real (contDiffAt_pi.mp (g_reg hh hx) l)
  eq x _ := by rw [Hub.there, add_zero, pow_zero, one_mul]; rfl

theorem g1_look (s : Fin 4) (l : IdS) :
    Look h 0 1 ((S).brush.d s ((S).bg (.bulk l))) (fun z => pd s h.g z l) := by
  apply ((g_look hh l).step0 hh s).replace_lab
  intro x hx
  rw [Hub.there, add_zero]
  filter_upwards [CAt.ev_nat (n := 1) ((g_reg hh hx).lower le_top)] with z hz
  rw [← pd_apply s hz.diff1]
  exact (pd_clm s Complex.ofRealCLM ((contDiffAt_pi.mp hz l).differentiableAt (by simp))).symm

theorem g1 (hx : x ∈ h.punct) (s : Fin 4) (l : IdS) :
    (Q).G1 s l = (rad x : ℂ) * (grad4 h.g y s l : ℂ) := by
  have e := (g1_look hh s l).eq _ hx
  rw [pow_one, Hub.there, add_zero] at e
  exact e

theorem g2 (hx : x ∈ h.punct) (s t : Fin 4) (l : IdS) :
    (Q).G2 s t l = (rad x : ℂ)^2 * (hes4 h.g y s t l : ℂ) := by
  have e := ((g1_look hh t l).step1 hh s).eq x hx
  rw [Hub.there, add_zero] at e
  refine e.trans (congrArg (_ * ·) ?_)
  have d := (g_reg hh hx).pd (l := ⊤) t le_top
  change _ = (pd s (pd t h.g) y l : ℂ)
  rw [← pd_apply s (d.diff le_top)]
  exact pd_clm s Complex.ofRealCLM ((contDiffAt_pi.mp d l).differentiableAt (by simp))

def input (h : Hub) (x : Pt) : Inp ℂ :=
  fun i => h.s.input h.g (h.ax.lab x) i

theorem slow (hx : x ∈ h.punct) :
    (Q).slow = (input h x).scale (rad x : ℂ) := by
  funext i
  cases i with
  | g l =>
    change _ = (rad x : ℂ)^(0 : ℕ) * _
    rw [pow_zero, one_mul]; rfl
  | p s l =>
    change _ = (rad x : ℂ)^(1 : ℕ) * _
    rw [pow_one]; exact g1 hh χ hx s l
  | q s t l => exact g2 hh χ hx s t l
  | data i => rfl

theorem input_eq (hx : x ∈ h.punct) : (input h x).F V (normal h x) = 0 := by
  funext l
  have e : (h.s.F h.g y l : ℂ) = (input h x).F V (normal h x) l :=
    Inp.F.polyrel (mapPoly Complex.ofRealHom) 0 0 (fun _ => h.s.input h.g y)
      (input h x) (fun _ => rfl) (fun _ => invTen (h.g y)) V (fun _ => rfl)
      (fun _ => normalizer (h.g y)) (normal h x) rfl l
  rw [← e, (hh.base x (h.dom_sub hx.1)).self_of_nhds.2.2.2.2.2,
    Pi.zero_apply, Complex.ofReal_zero]; rfl

omit hh in
theorem drive_zero : (Q).drive = 0 := by
  funext l
  change _ * (↑(0 : ℝ) : ℂ) = 0
  rw [Complex.ofReal_zero, mul_zero]

theorem frame (hx : x ∈ h.punct) : (Q).Standing V (normal h x) where
  toQuiet := base_quiet ..
  inv := inv_cast (hh.temporal (h.dom_sub hx.1)).temporal
  norm := norm_cast (hh.temporal (h.dom_sub hx.1)).temporal
  eq := by rw [drive_zero, slow hh χ hx, Inp.F_scale, input_eq hh hx, smul_zero]

end

/-! ## Outer phase flow -/

theorem standing (hx : x ∈ h.punct) : (P).Standing V (normal h x) :=
  frame hh ((S).phase B) hx

omit hh in
theorem det : Raw.det (P).G = h.d0 x := det_cast _

theorem mv (hx : x ∈ h.punct) (s : Fin 4) :
    Raw.mv V (P).q s = h.vField B x s := by
  change ∑ t, ↑(unpack (invTen (h.g y)) s t) * h.qField B t x = _
  rw [invTen_unpack]
  simp only [hh.q_val B hx, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rfl

theorem null (hx : x ∈ h.punct) : Raw.quad V (P).q = 0 := by
  have e := (hh.conic (hh.sync_punct B hx)).clear.q_null
  rw [hh.fire_label B hx, Mat.bil_eq_dot] at e
  rw [Raw.quad, ← Raw.dot_mv]
  simp only [dotProduct, mv hh B hx]
  change ∑ s, h.qField B s x * ↑(h.vField B x s) = _
  simp only [hh.q_val B hx, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  exact (congrArg Complex.ofReal e).trans Complex.ofReal_zero

/-! ## Outer amplitude flow -/

omit hh

/-- A transport computation, homogeneous of weight two. -/
theorem eFirst_scale (z : ℂ) (g u : Ten ℂ) (p : Four (Ten ℂ)) (a : Aux ℂ)
    (w : Four (Ten ℂ)) :
    Raw.eFirst g u (z • p) (z • a) (z • w) = z^2 • Raw.eFirst g u p a w := by
  apply Weight.smul2
  apply Raw.eFirst.polyrel _ 1 1 (fun _ => g) g _ (fun _ => u) u _
    (fun _ => z • p) p _ (fun _ => z • a) a _ (fun _ => z • w) w <;> simp [Weight.scaling]

theorem front_scale (z : ℂ) (g u : Ten ℂ) (p : Four (Ten ℂ)) (a : Aux ℂ) (q : Four ℂ)
    (dq : Four (Four ℂ)) (v : Ten ℂ) (dv : Four (Ten ℂ)) :
    Raw.front g u (z • p) (z • a) q (z • dq) (z • v) (z^2 • dv) =
      z^2 • Raw.front g u p a q dq v dv := by
  have e : (fun i => q i • z • v) = z • (fun i => q i • v) :=
    funext fun i => smul_comm _ _ _
  unfold Raw.front
  rw [e, eFirst_scale, smul_add, smul_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · rw [smul_comm (z^2), Finset.smul_sum (r := z^2)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_comm (Raw.mv u q i) (z^2) (dv i)
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum]
    rw [smul_comm _ z, mul_smul, smul_smul, ← sq]

include hh
local notation "z" => (rad x : ℂ)
local notation "φ" => (Hub.readPhase h B)

theorem front (hx : x ∈ h.punct) (a : Ten W) (ha : ∀ l, COn ⊤ (a l) h.punct) :
    (P).transport V (sample a x) (gradAmp S a x) =
      z^2 • h.s.cfront h.g φ (h.wear a) y := by
  have q : (P).q = fun s => Complex.ofReal (grad4 φ y s) := by
    funext s
    rw [grad4, hh.read_pd B hx]
    exact hh.q_val B hx s
  have dq : (P).q1 = z • fun s t => Complex.ofReal (hes4 φ y s t) :=
    funext fun s => funext fun t => hh.q_der B hx s t
  have p : (P).G1 = z • fun s l => Complex.ofReal (grad4 h.g y s l) :=
    funext fun s => funext fun l => g1 hh ((S).phase B) hx s l
  have aux : (P).slow.a = z • fun i => Complex.ofReal (h.s.a y i) := by
    funext i
    change z^(1 : ℕ) * _ = _
    rw [pow_one]; rfl
  have v : sample a x = z • h.wear a y := by
    funext l
    have e := (hh.wear_look ha l).eq x hx
    rw [pow_one, Hub.there, add_zero] at e
    exact e
  have dv : gradAmp S a x = z^2 • grad4 (h.wear a) y := by
    funext s l
    have e := ((hh.wear_look ha l).step1 hh s).eq x hx
    rw [Hub.there, add_zero, pd_apply s ((hh.wear_reg ha hx).diff le_top)] at e
    exact e
  change Raw.front (P).G V (P).G1 (P).slow.a (P).q (P).q1 (sample a x) (gradAmp S a x) = _
  rw [q, dq, p, aux, v, dv, front_scale]
  rfl

end Flow

/-! ## A few conversions for the results below -/

variable {h : Hub} {x : Pt} (B : Branch)

-- The `op` equalities below hold by definition but prefer rewriting to defeq.

theorem amp_op (f : Face) (k : ℤ) :
    f.ampOp h B k = ampBlock B k (live h f) := by
  funext a l
  rw [Face.ampOp, ampBlock]
  rw [show f.paint h (f.staticPhase h B) k 0 0 a = dual (live h f) B k 0 0 a from rfl]

theorem mean_op (f : Face) :
    f.meanOp h = meanBlock (live h f) := by
  funext a l
  rw [Face.meanOp, meanBlock]
  rw [show f.paint h (f.staticPhase h .incoming) 0 a 0 0 =
    dual (live h f) .incoming 0 a 0 0 from rfl]

theorem hel4 {u : W} (hu : COn ⊤ u h.cyl) (hx : x ∈ h.cyl) (k : ℤ) :
    Quartic.hel4 k u x =
      (∑ i : Fin 3, pd i.succ (pd i.succ u) x) + (k : ℂ)^2 * u x := by
  have h2 (i : Fin 3) (y : X 3) :
      pd i (pd i (fun z => u (X.cons (x 0) z))) y =
        pd i.succ (pd i.succ u) (X.cons (x 0) y) := by
    have d (z : X 3) := hu (X.cons (x 0) z) (by simpa [Hub.cyl] using hx)
    rw [← pd_slice i (((d y).pd i.succ le_top).diff le_top)]
    exact pd_congr i (.of_forall fun z => pd_slice i ((d z).diff le_top))
  simp [Quartic.hel4, Quartic.hel, h2, Complex.real_smul]

end Pinion

-- end internal

public section

/-! # Results
## Indicial correspondence on either face -/

namespace Hub.Good

open Pinion -- internal

variable {h : Hub} (hh : h.Good)
include hh

theorem mValid (f : Face) : (mGear h f).Valid h f := /-impl-/ by
  rw [mGear, mean_op]
  exact valid hh mean_transfer (fun _ => allowed hh 3 one_ne_zero)
    (fun _ hx => knob_ne hh 3 one_ne_zero (Hub.clocks_of_times hx.1))
    (fun u hu l x hx => mean_eq hh .incoming hx u l (hu l x hx))

theorem aValid (f : Face) (B : Branch) {k : ℤ} (hk : k ≠ 0) :
    (aGear h f B k).Valid h f := /-impl-/ by
  rw [aGear, amp_op]
  have ne := mul_ne_zero (ik_ne hk) (pc_ne B)
  refine valid hh (amp_transfer B k) (fun _ => allowed hh 3 ne)
    (fun _ hx => knob_ne hh 3 ne (Hub.clocks_of_times hx.1)) ?_
  intro u _ l x hx
  apply adjust hh 3 ne (Hub.clocks_of_times hx.1)
  rw [amp_eq (standing hh B hx) rfl, transport hh B hx]
  rw [show (Pinion.base (model h) B x).G = bulk h (x 0) from rfl, det_bulk]
  ring

theorem pValid (f : Face) (B : Branch) : (pGear h f B).Valid h f := /-impl-/
  valid hh (phase_transfer B) (fun _ => allowed hh 1 (pc_ne B))
    (fun _ hx => knob_ne hh 1 (pc_ne B) (Hub.clocks_of_times hx.1))
    (fun _ _ _ _ hx => Pinion.phase hh B hx (mirrors B) _)

/-! ## Outer flow -/

theorem ampFlow (B : Branch) {k : ℤ} (hk : k ≠ 0) {u : Ten W}
    (hu : ∀ i, COn ⊤ (u i) h.punct) :
    ∀ x ∈ h.punct, AmpFlow h B k u (Face.outer.ampOp h B k u) x := /-impl-/ by
  intro x hx
  apply hh.amp_by B hk hu hx
  rw [amp_op]
  funext l
  change ampBlock B k (live h .outer) u l x = _
  rw [amp_eq (Flow.standing hh B hx) rfl, Flow.det, Flow.front hh B hx u hu,
    Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rfl

theorem phaseFlow (B : Branch) {u : W} (hu : COn ⊤ u h.punct) :
    ∀ x ∈ h.punct, PhaseFlow h B u (Face.outer.phaseOp h B u) x := /-impl-/ by
  intro x hx
  apply hh.phase_by B hu hx
  change (Pencil.eik (dual (live h .outer) B 0 0 u 0)).snd x = _
  rw [phase_eq _ (Flow.standing hh B hx).inv (Flow.null hh B hx), Flow.det, Raw.bil_comm,
    ← Raw.dot_mv, dotProduct_comm, ← mul_assoc, mul_comm _ (2 : ℂ)]
  simp only [dotProduct, Flow.mv hh B hx, Complex.real_smul]
  rfl

theorem static_eik (B : Branch) :
    Set.EqOn (Pencil.eik ((Face.outer.plate h).ink (h.phase B))) 0 h.punct := /-impl-/ by
  intro x hx
  change (ink (live h .outer) B).eik x = 0
  calc
    _ = (Pinion.base (live h .outer) B x).eik := Pencil.map_eik (evaluate x) _
    _ = 0 := by rw [Pencil.eik_eq (Flow.standing hh B hx).inv, Flow.null hh B hx, mul_zero]

theorem static_wave (χ : W) (l : IdS) :
    Set.EqOn (Pencil.wave ((Face.outer.plate h).ink χ) l) 0 h.punct := /-impl-/ by
  intro x hx
  change ((live h .outer).toPlate.ink χ).wave l x = 0
  refine (Pencil.map_wave (evaluate x) ((live h .outer).toPlate.ink χ) l).trans ?_
  rw [(Flow.frame hh χ hx).wave]
  rfl

/-! ## Inner phase and remodulated light operator -/

theorem far_eik (B : Branch) {x : Pt} (hx : x ∈ h.cyl) (hr : 1 ≤ rad x) :
    Pencil.eik ((Face.inner.plate h).ink (Face.inner.staticPhase h B)) x = 0 := /-impl-/ by
  rw [show (Face.inner.plate h).ink (Face.inner.staticPhase h B) =
    ink (live h .inner) B from rfl]
  exact eik hh B ⟨hx, lt_of_lt_of_le zero_lt_one hr⟩ (far B hr)

theorem far_phase (B : Branch) {u : W} (_hu : COn ⊤ u h.cyl)
    {x : Pt} (hx : x ∈ h.cyl) (hr : 1 ≤ rad x) :
    Face.inner.phaseOp h B u x * pLever h B x = (Root.euler 1).act u x := /-impl-/
  Pinion.phase hh B ⟨hx, lt_of_lt_of_le zero_lt_one hr⟩ (far B hr) u

theorem innerDet_ne {x : Pt} (hx : x ∈ h.cyl) : h.innerDet x ≠ 0 := /-impl-/ by
  rw [inner_det]
  exact Δ_ne hh (clocks_of_times hx)

theorem innerDetReg (G : Gauge) : Regular G h.cyl (fun x => (h.innerDet x)⁻¹) := /-impl-/
  inner_recip hh

theorem pitch_ne {t : ℝ} (ht : t ∈ h.times) : h.pitch t ≠ 0 := /-impl-/
  knob_ne hh 2 one_ne_zero (clocks_of_times ht)

theorem pitch_reg (G : Gauge) : Regular G h.times h.pitch := /-impl-/
  .inside (fun _ => clocks_of_times) h.compact_clocks
    (knob_reg hh 2 one_ne_zero)

/-- In inner Cartesian form (remodulated), natural equation at each new
coefficient changes by the flat Helmholtz operator up to normalization. -/
theorem light_pitch (k : ℤ) {u : Ten W} (hu : ∀ i, COn ⊤ (u i) h.cyl) (l : IdS)
    {x : Pt} (hx : x ∈ h.cyl) :
    let P := withVar (h.lightInput 0 h.innerMetric) (h.lightInput k u)
    (driven P 0 l).snd x * h.pitch (x 0) = Quartic.hel4 k (u l) x := /-impl-/ by
  intro P
  let j := Inp.mk (bulk h (x 0)) 0 0 0
  let w : Inp ℂ := Inp.mk (sample u x) (fun s i => h.light k s (u i) x)
    (fun s t i => h.light k s (h.light k t (u i)) x) 0
  have e : evaluateDual x ∘ P = withVar j w := by
    funext i
    cases i with
    | g | data => rfl
    | p s i => exact TrivSqZeroExt.ext (light_base hh hx i s) rfl
    | q s t i => exact TrivSqZeroExt.ext (light_vanish ((h.open_cyl.eventually_mem hx).mono
        fun _ hy => light_base hh hy i t) s) rfl
  have eqn := map_driven (evaluateDual x) P 0 l
  rw [e] at eqn
  change _ = driven (withVar j w) (withVar 0 0) l at eqn
  have ht := Hub.clocks_of_times hx
  rw [driven_var (j := j) (inverse hh ht) (normalized hh ht) (Inp.F_flat ..),
    sub_zero, Inp.linF_flat, smul_smul, den_mul (j := j) (inverse hh ht) (normalized hh ht)] at eqn
  apply adjust hh _ one_ne_zero ht
  have z := congrArg TrivSqZeroExt.snd eqn
  change (driven P 0 l).snd x = Raw.det (bulk h (x 0)) ^ 2 *
    trc h (x 0) (fun s t => h.light k s (h.light k t (u l)) x) at z
  rw [z, det_bulk, tr_light_light hh hx (hu l x hx), hel4 (hu l) hx, mul_one, mul_assoc]

end Hub.Good
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
