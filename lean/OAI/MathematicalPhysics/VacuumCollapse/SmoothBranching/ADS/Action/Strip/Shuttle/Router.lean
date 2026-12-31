module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Map.Picard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Cord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Routing formulas

In the paired phase method for gauge initiation on the strip (ADS
`xlocal`). Here, exact identities for a single gauge change. We'll
need polynomial structure where high fields appear, smooth structure
for arguments near-fixed on the strip. We delineate the functions
accordingly.

Two formulas of particular relevance to irregular phases:

* leading spike in the high derivative combination, expressed as
  a derivative, through a gauge change;
* transmission of residuals with different weights (a triangular
  property).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Filter Set
open scoped FastInstances FastInstances.Normed
open scoped Real ContDiff Topology
sb_fix_matrix

open SmoothBranching.Extensions
open scoped IsPolyMap PolyFamily

open CEFE Adapter
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances.Elementwise

/-- A gauge transform. -/
structure Lap where
  src : ESU → Phase
  σ : ESU → TAlg
  c : ESU → Frm LorAlg

variable [Kinematics]

namespace Lap
variable (l : Lap)

def dst := gauging l.σ l.c l.src

def J := read (fun p => jacWarp (l.σ p) (connDiff₀ l.σ p))

def land : V 4 → ESU := moved l.σ ∘ ESU.exp
def y : V 4 → V 4 := ESU.log ∘ l.land

abbrev s := read l.σ
abbrev srcAt := read l.src ∘ l.y
abbrev dstAt := read l.dst
abbrev resIn := read (residual l.src) ∘ l.y
abbrev resOut := read (residual l.dst)
abbrev signal (x) := (l.srcAt x).c

end Lap

structure Fly (l : Lap) (x : V 4) : Prop where
  chart : ρ x < π
  reach : ESU.chi (l.land x) < π
  sigma : Cm ESU ∞ l.σ
  c : Cm ESU ∞ l.c
  src : Cm ESU ∞ l.src
  fixes : ESU.exp x ∈ closure (interior {p | Fixes p (l.σ p)})
  fixesAt : Fixes (ESU.exp x) (l.s x)
  small : ‖l.s x‖ < radius
  det : (l.srcAt x).solder.det ≠ 0
  good : (l.srcAt x).Good (l.land x)

namespace Fly

variable {l : Lap} {x : V 4} (h : Fly l x)
include h

lemma lands : ESU.exp (l.y x) = l.land x := ESU.exp_log h.reach

lemma src_eq : l.srcAt x = l.src (l.land x) := congrArg _ h.lands

lemma res_eq : l.resIn x = residual l.src (l.land x) := by
  unfold Lap.resIn read
  rw [Function.comp_apply,Function.comp_apply,h.lands]

variable [ChangeAPI]

lemma cd_land : CdAt (flat 4) ESU ∞ l.land x :=
  (cdAt_moved le_rfl (h.sigma _)).comp (M:=flat 4) x (ESU.cd_exp x)

lemma cd_y : ContDiffAt ℝ ∞ l.y x :=
  cdAt_flat_iff.mp ((ESU.cdAt_log h.reach).comp (M:=flat 4) (f:=l.land) x h.cd_land)

lemma jac :
    frJac ESU ESU ESU.frame ESU.coframe (moved l.σ) (ESU.exp x) =
      l.J x :=
  jac_moved (h.sigma _).one h.small

lemma diff_y :
    fderiv ℝ l.y x = matCL 4 4 (fr (l.y x) * (l.J x * co x)) := by
  apply (matCL 4 4).symm.injective
  rw [← jac_flat,(matCL 4 4).symm_apply_apply]
  have h₀ := ESU.cd_exp (k:=1) x
  have h₁ := cdAt_moved (by decide) (h.sigma (ESU.exp x)).one
  have h₂ := ESU.cdAt_log (k:=1) h.reach
  have j := ESU.isDFrame.frJac_comp (M:=flat 4) (x:=x) (P:=l.land)
    (p:=4) (w:=4) (fr:=fun _ => 1) (fun _ => 1) h₂ (h.cd_land.of_le (by decide))
  unfold Lap.land at j
  rw [ESU.isDFrame.frJac_comp (M:=flat 4) (x:=x) (P:=ESU.exp) _ h₁ h₀, h.jac, frJac, Matrix.mul_one, Matrix.one_mul] at j
  rw [fr,h.lands]
  exact j

lemma exp_y : ESU.exp ∘ l.y =ᶠ[𝓝 x] l.land :=
  ((h.cd_land.continuousAt).eventually
    ((isOpen_lt ESU.continuous_chi continuous_const).eventually_mem h.reach)).mono
    fun _ hy => ESU.exp_log hy

lemma principal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hf : Cm ESU 1 f) (hj : (l.J x).det ≠ 0) (i : Fin 4) :
    Ederiv i f (l.land x) =
      ∑ j, (l.J x)⁻¹ j i • fderiv ℝ (read f ∘ l.y) x ((fr x).col j) := by
  have he : read f ∘ l.y =ᶠ[𝓝 x] read (f ∘ moved l.σ) :=
    h.exp_y.mono fun _ hy => congrArg _ hy
  rw [he.fderiv_eq]
  have d := cdAt_moved (by decide) (h.sigma (ESU.exp x)).one
  have c : CmAt ESU 1 (f ∘ moved l.σ) (ESU.exp x) := (hf _).comp _ d
  simp_rw [← frame_read c h.chart]
  have hh (j : Fin 4) :
      read (Ederiv j (f ∘ moved l.σ)) x = ∑ k, l.J x k j • Ederiv k f (l.land x) := by
    rw [← h.jac]
    exact ESU.isDFrame.frD_comp (fr:=ESU.frame) (hf _) d j
  simp_rw [hh,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  simp_rw [mul_comm ((l.J x)⁻¹ _ i), ← Matrix.mul_apply,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hj)]
  simp [Matrix.one_apply]

end Fly

/-! ## Solder recovery -/

section
omit [Kinematics]

def S (a : Frm TAlg) := legsMat (legs (ESU.A₀ + a))

lemma smooth_S : ContDiff ℝ ∞ S := by
  unfold S
  poly_fam

lemma S_zero : S 0 = 1 := by
  rw [S,add_zero]
  ext i j
  change ESU.leg j i = _
  simp [ESU.leg,Matrix.one_apply,Pi.single_apply]

end

def turn (z : TAlg × Frm TAlg × Frm TAlg) :=
  (multiplier z.1 * S z.2.1)⁻¹ * S z.2.2

variable [ChangeAPI]

lemma mul_zero_fixed : multiplier 0 = 1 := by
  rw [multiplier,rotor_zero,gaugeM_one]

lemma turn_zero : turn (0,0,0) = 1 := by simp [turn,S_zero,mul_zero_fixed]

lemma smooth_turn : ContDiffAt ℝ ∞ turn (0,0,0) := by
  unfold turn
  refine (((smooth_multiplier.comp contDiff_fst).matrix_mul
    (smooth_S.comp (contDiff_fst.comp contDiff_snd))).contDiffAt.matrix_inv ?_).matrix_mul
    (smooth_S.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  simp [S_zero,mul_zero_fixed]

variable {l : Lap} {x : V 4}

lemma Fly.turn [RawAPI] [SplitAPI] (h : Fly l x) :
    l.J x = turn (l.s x,(l.srcAt x).a,(l.dstAt x).a) := by
  have eq : (l.dstAt x).solder = multiplier (l.s x) * (l.srcAt x).solder * l.J x := by
    rw [h.src_eq]
    exact solder_gauging ..
  change _ = (multiplier (l.s x) * (l.srcAt x).solder)⁻¹ * (l.dstAt x).solder
  have hd : (multiplier (l.s x) * (l.srcAt x).solder).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (gaugeM_det (rotor_gauge _)) h.det
  rw [eq,← mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mul]

/-! ## Weighted error -/

abbrev Frag := Frm LorAlg
abbrev Bundle := Res × Two TAlg

section
omit [Kinematics] [ChangeAPI]

lemma fixed_zero [GeoExterior] {f : ESU → Phase} {p : ESU} (h : (f p).Good p) :
    (residual f p).E = 0 := by
  have hl : IsLinearMap ℝ (fun a => tAct a (ESU.I₀ p)) := by poly_fam
  change par (ESU.I₀ p) (ESU.A₀ + (f p).a) (Ed ESU.I₀ p) = 0
  have hz : tAct (f p).a (ESU.I₀ p) = 0 := funext h.fixes
  unfold par
  rw [hl.map_add,hz,add_zero]
  exact par_I₀ p

def hook (c : Frag) (b : Two TAlg) : Res :=
  (0,0,w21 TAlg.op b c,w12 packAct c (de b))

lemma hookL (b) : IsLinearMap ℝ (hook · b) := by poly_fam

lemma hook_eq (c) (r : Res) (h : r.E = 0) :
    toRawError c r = r + hook c r.F := by
  have h₁ : IsLinearMap ℝ (fun e => w11 insertJ e c) := by poly_fam
  have h₂ : IsLinearMap ℝ (fun e => w12 (fun (i:Tcr) b => i.Ω • b) e (lSquare c)) := by poly_fam
  change (r.E,r.F + w11 insertJ r.E c,
    r.G + _ + w12 (fun i b => i.Ω • b) r.E (lSquare c), _) =
    (r.E + 0,r.F + 0, r.G + _, r.H + _)
  rw [h,h₁.map_zero,h₂.map_zero,add_zero,add_zero]
  rw [add_zero]
  rfl

lemma notch_lin (c) : IsLinearMap ℝ (fun b : Bundle => (b.1 + hook c b.2,b.2)) := by
  poly_fam

def notch (c : Frag) : Bundle →L[ℝ] Bundle :=
  ((notch_lin c).mk' _).toContinuousLinearMap

lemma smooth_notch : ContDiff ℝ ∞ notch := by
  refine contDiff_clm_apply_iff.mpr fun b => ?_
  change ContDiff ℝ ∞ (fun c => (b.1 + hook c b.2,b.2))
  poly_fam

lemma notch_zero (b : Bundle) : notch 0 b = b := by
  change (b.1 + hook 0 b.2,b.2) = _
  rw [(hookL _).map_zero,add_zero]

lemma notch_neg (c) (b : Bundle) : notch (-c) (notch c b) = b := by
  change (b.1 + hook c b.2 + hook (-c) b.2,b.2) = _
  rw [(hookL _).map_neg,add_neg_cancel_right]

def wetErr (w : ℝ) (r : Res) : Bundle := (w • r,r.F)

lemma notch_eq (w : ℝ) {r : Res} (h : r.E = 0) (c) :
    wetErr w (toRawError c r) = notch (w • c) (wetErr w r) := by
  rw [hook_eq _ _ h]
  change (w • (r + _),r.F + 0) = (w • r + hook (w • c) r.F,r.F)
  rw [(hookL _).map_smul,add_zero,smul_add]

def pocket (b : Two TAlg) : Res := (0,b,0,0)

end

abbrev TurnInput := TAlg × Mat 4 4

def spool (z : TurnInput) (r : Res) := gaugeRes (rotor z.1) (pullRes z.2 r)

section

variable [TransformAPI]

omit [ChangeAPI] in
lemma spool_lin (z) : IsLinearMap ℝ (spool z) where
  map_add a b := by rw [spool,(linear_pullRes _).map_add,(linear_gaugeRes _).map_add]; rfl
  map_smul w b := by rw [spool,(linear_pullRes _).map_smul,(linear_gaugeRes _).map_smul]; rfl

omit [TransformAPI] in
lemma spool_zero (r) : spool (0,1) r = r := by
  convert errorWarp_zero r
  rw [errorWarp,jacWarp_zero]
  rfl

lemma smooth_spool (r) : ContDiff ℝ ∞ (spool · r) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cd_gaugeRes (smooth_rotor.comp contDiff_fst).contDiffAt
      (rotor_gauge _) (cd_pullRes contDiffAt_snd contDiffAt_const)

omit [ChangeAPI] in
lemma spin_lin (z) :
    IsLinearMap ℝ (fun b : Bundle => (spool z b.1,(spool z (pocket b.2)).F)) := by
  have h : IsLinearMap ℝ pocket := by poly_fam
  constructor
  · intro a b
    rw [Prod.fst_add,Prod.snd_add,h.map_add,(spool_lin z).map_add,(spool_lin z).map_add]
    rfl
  · intro w b
    rw [Prod.smul_fst,Prod.smul_snd,h.map_smul,(spool_lin z).map_smul,(spool_lin z).map_smul]
    rfl

def spin (z : TurnInput) : Bundle →L[ℝ] Bundle :=
  ((spin_lin z).mk' _).toContinuousLinearMap

lemma smooth_spin : ContDiff ℝ ∞ spin := by
  refine contDiff_clm_apply_iff.mpr fun b => ?_
  exact (smooth_spool b.1).prodMk (smooth_spool (pocket b.2)).snd.fst

omit [ChangeAPI] [TransformAPI] in
lemma spool_row (z r) : (spool z r).F =
    map₂ (gaugeA (rotor z.1) 0) (pull₂ z.2 r.F) :=
  rfl

omit [ChangeAPI] in
lemma spin_wet (w z r) : spin z (wetErr w r) = wetErr w (spool z r) := by
  change (spool z (w • r),(spool z (pocket r.F)).F) =
    (w • spool z r,(spool z r).F)
  rw [(spool_lin z).map_smul,spool_row,spool_row]
  rfl

lemma spin_zero (b) : spin (0,1) b = b := by
  change (spool (0,1) b.1,(spool (0,1) (pocket b.2)).F) = b
  rw [spool_zero,spool_zero]
  rfl

def belt (z : TurnInput × Frag × Frag) :=
  (notch (-z.2.2)).comp ((spin z.1).comp (notch z.2.1))

lemma smooth_belt : ContDiff ℝ ∞ belt :=
  (smooth_notch.comp (contDiff_snd.comp contDiff_snd).neg).clm_comp
    ((smooth_spin.comp contDiff_fst).clm_comp
      (smooth_notch.comp (contDiff_fst.comp contDiff_snd)))

lemma belt_zero : belt ((0,1),0,0) = .id ℝ Bundle := by
  apply ContinuousLinearMap.ext
  intro b
  simp only [belt,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  rw [neg_zero,notch_zero,spin_zero,notch_zero]

variable [SplitAPI] [RawAPI] [GeoExterior]

lemma Fly.err (h : Fly l x) (w : ℝ) :
    wetErr w (l.resOut x) =
      belt ((l.s x,l.J x),w • (l.srcAt x).c,w • (l.dstAt x).c)
        (wetErr w (l.resIn x)) := by
  have d : (l.dstAt x).Good (ESU.exp x) :=
    good_gauging h.sigma h.fixes (h.src_eq ▸ h.good) _
  have rz := fixed_zero d
  have iz : (l.resIn x).E = 0 := h.res_eq.symm ▸ fixed_zero (h.src_eq ▸ h.good)
  have cov : toRawError (l.dstAt x).c (l.resOut x) =
      spool (l.s x,l.J x) (toRawError (l.srcAt x).c (l.resIn x)) := by
    rw [h.src_eq,h.res_eq]
    unfold Lap.dstAt Lap.resOut Lap.dst read
    rw [Function.comp_apply,gauging_c,Function.comp_apply]
    rw [residual_gauging h.sigma h.c h.src h.small h.fixes,toRawError_toPhaseError]
    rfl
  change (l.resOut x).E = 0 at rz
  simp only [belt,ContinuousLinearMap.comp_apply]
  rw [← notch_eq _ iz,spin_wet,← cov,notch_eq _ rz,notch_neg]

end

/-! ## Spike formula -/

abbrev PeakForm := Two LorAlg

def frameR (z : TurnInput) (r : PeakForm) : PeakForm :=
  map₂ (gaugeR (rotor z.1)) (pull₂ z.2 r)

omit [ChangeAPI] in
lemma lin_frameR (z) : IsLinearMap ℝ (frameR z) := by
  poly_fam

def radial (z : TurnInput) : PeakForm →L[ℝ] PeakForm :=
  ((lin_frameR z).mk' _).toContinuousLinearMap

lemma smooth_radial : ContDiff ℝ ∞ radial := by
  refine contDiff_clm_apply_iff.mpr fun r => ?_
  change ContDiff ℝ ∞ (fun z => frameR z r)
  poly_fam [rotor]
  · exact (smooth_rotor.comp contDiff_fst).contDiffAt
  · rename_i x; simpa [Cartan.factor] using (rotor_gauge x.1).factor_ne
  · exact (rotor_gauge _).factor_ne
  · exact (rotor_gauge _).det_quotientMap

section
omit [Kinematics] [ChangeAPI]

def spinDeriv (J : Mat 4 4) (D : Frm Frag) : PeakForm :=
  d₁ (fun i => ∑ j, J j i • D j)

lemma lin_spinDeriv (J) : IsLinearMap ℝ (spinDeriv J) := by poly_fam

def pluck (z : Mat 4 4 × Mat 4 4) : (V 4 →L[ℝ] Frag) →L[ℝ] PeakForm :=
  ((lin_spinDeriv z.1).mk' _).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℝ Frag (z.2.col j))

lemma smooth_pluck : ContDiff ℝ ∞ pluck := by
  refine contDiff_clm_apply_iff.mpr fun D => ?_
  change ContDiff ℝ ∞ (fun z : Mat 4 4 × Mat 4 4 => spinDeriv z.1 (fun j => D (z.2.col j)))
  have hs : ContDiff ℝ ∞ (fun z : Mat 4 4 × Frm Frag => spinDeriv z.1 z.2) := by poly_fam
  have hd : ContDiff ℝ ∞ (fun z : Mat 4 4 × Mat 4 4 => (z.1,fun j => D (z.2.col j))) :=
    contDiff_fst.prodMk (contDiff_pi.mpr fun j =>
      ((D.comp (col j)).contDiff.comp contDiff_snd))
  have hh := hs.comp hd
  simp only [Function.comp_def] at hh
  exact hh

abbrev Snapshot := Tcr × Phase

def shear (z : Snapshot) := rShift z.1 z.2.a z.2.c

def gamma (c : Frag) : Frm Frag :=
  fun i j => sum4 fun k => ESU.gamma i j k • c k

def rake (z : Snapshot) : PeakForm :=
  -(d₁ (gamma z.2.c)) + (rShift z.1 (ESU.A₀ + z.2.a) z.2.c + z.2.F)

lemma poly_shear : IsPolyMap shear := by poly_fam_map
lemma poly_rake : IsPolyMap rake := by poly_fam_map

lemma rake_raw (f : ESU → Phase) (p : ESU) :
    (toRaw f p).r =
      d₁ (Ed (fun y => (f y).c) p) + rake (ESU.I₀ p,f p) := by
  change d₁ (Ed (fun y => (f y).c) p - gamma (f p).c) + _ =
    _ + (-_ + _)
  have hl : IsLinearMap ℝ (d₁ : Frm Frag → PeakForm) := by poly_fam
  rw [hl.map_sub, sub_eq_add_neg, add_assoc]
  rfl

end

def picker (z : TurnInput × Mat 4 4) :=
  (radial z.1).comp (pluck (z.1.2⁻¹,z.2))

lemma smooth_picker (z) (h : z.1.2.det ≠ 0) : ContDiffAt ℝ ∞ picker z :=
  (smooth_radial.comp contDiff_fst).contDiffAt.clm_comp
    (smooth_pluck.contDiffAt.comp z ((contDiffAt_fst.snd.matrix_inv h).prodMk contDiffAt_snd))

abbrev Lap.yoke (l : Lap) (x : V 4) := (l.s x,l.J x)
abbrev heart := read ESU.I₀
abbrev Lap.inlet (l : Lap) (x : V 4) : Snapshot := (heart (l.y x), l.srcAt x)
abbrev Lap.outlet (l : Lap) (x : V 4) : Snapshot := (heart x,l.dstAt x)

def Lap.leader (l : Lap) (x : V 4) := picker (l.yoke x, fr x)

def Lap.relic (l : Lap) (x : V 4) :=
  radial (l.yoke x) (rake (l.inlet x)) - shear (l.outlet x)

lemma Fly.lead_in [SplitAPI] (h : Fly l x) (hj : (l.J x).det ≠ 0) :
    (toRaw l.src (l.land x)).r =
      pluck ((l.J x)⁻¹,fr x) (fderiv ℝ l.signal x) + rake (l.inlet x) := by
  let f := fun y => (l.src y).c
  have hd : Ed f (l.land x) =
      fun i => ∑ j, (l.J x)⁻¹ j i • fderiv ℝ l.signal x ((fr x).col j) :=
    funext (h.principal (cm_phase_c h.src).one hj)
  rw [rake_raw,hd]
  unfold Lap.inlet heart read
  rw [Function.comp_apply,h.lands,h.src_eq]
  rfl

lemma Fly.high_eq (h : Fly l x) :
    read (high l.dst) x =
      radial (l.yoke x) (toRaw l.src (l.land x)).r - shear (l.outlet x) := by
  have hh := gauging_high l.σ l.c l.src (ESU.exp x)
  unfold splitHigh at hh
  rw [changeRaw_I h.fixesAt] at hh
  exact hh

lemma Fly.spike [SplitAPI] (h : Fly l x) (hj : (l.J x).det ≠ 0) :
    read (high l.dst) x = l.leader x (fderiv ℝ l.signal x) + l.relic x := by
  rw [h.high_eq,h.lead_in hj,map_add,add_sub_assoc]
  rfl

/-! ## Gauge parameter recovery -/

section
omit [Kinematics] [ChangeAPI]

lemma up_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ESU → E} (hf : Cm ESU 1 f) (x : V 4) :
    fderiv ℝ (read f) x up = Ederiv 0 f (ESU.exp x) := by
  let line (t : ℝ) := x + (t - x 0) • up
  have he : line (x 0) = x := by simp [line]
  have hl : HasDerivAt line up (x 0) := by
    simpa only [one_smul] using (((hasDerivAt_id' (x 0)).sub_const _).smul_const up).const_add x
  have hd := (cd_read (hf (ESU.exp x))).differentiableAt (by decide)
  have h : HasDerivAt (read f ∘ line) (fderiv ℝ (read f) x up) (x 0) :=
    HasFDerivAt.comp_hasDerivAt _ (by rw [he]; exact hd.hasFDerivAt) hl
  have hj : read f ∘ line = fun t => f (t,S3.exp (space x)) := by
    ext t
    have hy : space (line t) = space x := by
      ext i
      simp [line,space,up]
      right
      fin_cases i <;> rfl
    have ht : line t 0 = t := by simp [line,up]
    rw [Function.comp_apply,read,Function.comp_apply,ESU.exp,hy,ht]
  rw [← h.deriv,hj]
  exact (Ederiv_time (hf _)).symm

def rawA (z : Snapshot) := z.2.a + insertJ₁ z.1 z.2.c

lemma poly_rawA : IsPolyMap rawA := by poly_fam_map

abbrev Haws := Frm TAlg × Frm TAlg × TAlg

end

def steerFn (z : TurnInput) (a : Haws) :=
  (tilt z.1).symm (a.2.1 0 - gaugeA (rotor z.1) 0 (pull₁ z.2 a.1 0)) -
    (ESU.A₀ 0).br a.2.2

omit [ChangeAPI] in
lemma steer_lin (z) : IsLinearMap ℝ (steerFn z) := by
  have h₁ : IsLinearMap ℝ
      (fun a : Haws => a.2.1 0 - gaugeA (rotor z.1) 0 (pull₁ z.2 a.1 0)) := by poly_fam
  have h₂ : IsLinearMap ℝ (fun a : Haws => (ESU.A₀ 0).br a.2.2) := by poly_fam
  exact (((tilt z.1).symm.toLinearMap.comp (h₁.mk' _)) - h₂.mk' _).isLinear

def steer (z : TurnInput) : Haws →L[ℝ] TAlg :=
  ((steer_lin z).mk' _).toContinuousLinearMap

lemma smooth_steer : ContDiff ℝ ∞ steer := by
  refine contDiff_clm_apply_iff.mpr fun a => ?_
  have h : ContDiff ℝ ∞ (fun z : TurnInput =>
      a.2.1 0 - gaugeA (rotor z.1) 0 (pull₁ z.2 a.1 0)) := by
    refine contDiff_const.sub (contDiff_iff_contDiffAt.mpr fun z =>
      cd_gaugeA (smooth_rotor.comp contDiff_fst).contDiffAt
        (rotor_gauge _).det_ne contDiffAt_const ?_)
    poly_fam
  exact (smooth_tilt_symm.comp (contDiff_fst.prodMk h)).sub contDiff_const

lemma Fly.steers [SplitAPI] (h : Fly l x) :
    fderiv ℝ l.s x up =
      steer (l.yoke x) (rawA (l.inlet x), rawA (l.outlet x), l.s x) := by
  let p := ESU.exp x
  let v := connDiff₀ l.σ p
  let u := toRaw l.src (l.land x)
  have di : rawA (l.inlet x) = diff u := by
    unfold Lap.inlet heart read
    rw [Function.comp_apply,h.lands,h.src_eq]
    exact (sub_eq_iff_eq_add.mp (splitConn_toRaw ..)).symm
  have dout : rawA (l.outlet x) = diffWarp (l.s x) v (diff u) := by
    have hh := gauging_a l.σ l.c l.src p
    rw [splitConn,changeRaw_I h.fixesAt,changeRaw,diff_warp] at hh
    exact (sub_eq_iff_eq_add.mp hh.symm).symm
  let b := gaugeA (rotor (l.s x)) 0 (pull₁ (l.J x) (diff u) 0)
  rw [di,dout,Lap.s,up_read h.sigma.one]
  change _ = (tilt (l.s x)).symm (tilt (l.s x) (v 0) + b - b) - _
  rw [add_sub_cancel_right,LinearEquiv.symm_apply_apply]
  exact (add_sub_cancel_right ..).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Shuttle
