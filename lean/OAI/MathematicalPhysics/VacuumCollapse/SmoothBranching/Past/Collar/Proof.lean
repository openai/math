module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Sys.DN
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar.Cart

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PastWedgeFar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar.API

/-!
# The adjusted exterior coordinates

Proof of `CollarAPI`. Main work here:

* the evolution formula for the unphysical metric;
* the algebra relating the incoming tensors to the raw ones;
* stability of the coefficients in that algebra;
* the metric estimates using those ingredients, still in scaled charts;
* transfer to Cartesian components and LR jets.

Throughout, `z` is the zoom coordinate, thus `K` denotes components
in `z`, not yet Cartesian. We use the incoming chart in a late lens
(`Chart.Lens`); in particular we are in a region with full adjustment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Ultra Far
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff

sb_fix_matrix

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open _root_.Matrix Coord

/-! ## Fields in incoming coordinates -/

section

namespace Chart

variable (B : Chart)

/-- Incoming to raw. -/
def ψ : Hy (V 4 → V 4) := B.P.adjust B.l B.b

/-- Incoming to raw-stereo. -/
def φ : Hy (V 4 → V 4) := toStereo B.b ∘ B.ψ

def c : Hy (V 4 → ℝ) := fun z => Wedge.c B.P.m (z 1) (B.Y z)

abbrev raw : Hy Field := B.P.loc B.b

/-- Conformal incoming metric. -/
def K : Hy Field := Coord.pullback B.φ B.raw

/-- Incoming components of Schouten. -/
def S : Hy Field := Coord.pullback B.φ (schouten B.raw)

/-- Angular block. -/
def screen : Hy (V 4 → Mat 2 2) := σ ∘ B.K

/-- Physical metric in Cartesian coordinates. -/
def cartesian : Hy Field := Coord.pullback B.P.pm (phys B.P.g)

/-- Auxiliary: raw-stereo metric along chart. -/
def hRaw : Hy Field := B.raw ∘ B.φ

def q : Hy (V 4 → Mat 2 2) := σ ∘ B.hRaw

/-- τ one-form. -/
def dtau (i : Fin 4) : Hy (V 4 → ℝ) := fun z => pd i B.φ z 1

/-- Angular one-form. -/
def E (i : Fin 4) : Hy (V 4 → V 2) := fun z =>
  ang (pd i B.φ z) - B.dtau i z • bsh (B.hRaw z)

def basis : Hy (V 4 → Mat 2 2) := fun z => (of fun i => B.E (idx i) z)ᵀ

/-- Coefficient of the dZ one-form in `dY + Y dτ`. -/
def slope : Hy (V 4 → ℝ) := fun z => B.l * Real.exp (-(B.φ z 1))

theorem basis_col [UIdx] (z : V 4) (i : Fin 2) : (B.basis z).col i = B.E (idx i) z := rfl

/-! ## Properties at a point of full adjustment -/

structure Setup [UIdx] (z : V 4) : Prop where
  win : B.P.Window B.l z
  dom : B.ψ z ∈ stereoDom B.b
  cd : ContDiffAt ℝ 120 B.ψ z
  det : (jacmat B.ψ z).det ≠ 0
  vac : StripVac 185 B.P.g (B.ψ z)
  vel : pd 1 B.ψ z = B.c z • gradUp B.P.g y (B.ψ z)
  weight : B.P.weight (B.Y z) (z 1) = 1
  basis_det : (B.basis z).det ≠ 0

namespace Setup

variable [UIdx] {B} {z : V 4} (h : B.Setup z)
include h

theorem dn : DN (B.P.g (B.ψ z)) (B.ψ z) := h.vac.dn.self_of_nhds

theorem diff : DifferentiableAt ℝ B.ψ z := h.cd.differentiableAt (by decide)

theorem cdφ : ContDiffAt ℝ 120 B.φ z := (contDiffAt_toStereo h.dom).comp z h.cd

theorem diffφ : DifferentiableAt ℝ B.φ z := h.cdφ.differentiableAt (by decide)

theorem dom_near : ∀ᶠ w in 𝓝 z, B.ψ w ∈ stereoDom B.b :=
  h.cd.continuousAt.eventually ((isOpen_stereoDom _).mem_nhds h.dom)

theorem preserves : y ∘ B.ψ =ᶠ[𝓝 z] B.Y :=
  h.dom_near.mono fun _ hw => Params.y_adjust hw.1

theorem back : stereo B.b ∘ B.φ =ᶠ[𝓝 z] B.ψ :=
  h.dom_near.mono fun _ hw => stereo_toStereo hw

theorem back_here : stereo B.b (B.φ z) = B.ψ z := h.back.self_of_nhds

theorem yφ : yLoc ∘ B.φ =ᶠ[𝓝 z] B.Y :=
  .trans (.of_forall fun _ => (y_stereo B.b _).symm) ((h.back.fun_comp y).trans h.preserves)

theorem y_here : y (B.ψ z) = B.Y z := h.preserves.self_of_nhds

theorem jac : jacmat (stereo B.b) (B.φ z) * jacmat B.φ z = jacmat B.ψ z := by
  rw [← jacmat_comp (differentiableAt_stereo ..) h.diffφ,h.back.jacmat_eq]

theorem detφ : (jacmat B.φ z).det ≠ 0 :=
  right_ne_zero_of_mul (by rw [← det_mul,h.jac]; exact h.det)

theorem reg : Regular B.raw (B.φ z) :=
  .of_metric (by rw [h.back_here]; exact h.vac.cd)
    (by rw [h.back_here]; exact h.vac.dn)

theorem metric : IsMetricAt 119 B.K z :=
  (h.reg.metric.of_le (by decide)).pullback h.cdφ h.detφ

theorem diffK : DifferentiableAt ℝ B.K z :=
  h.metric.contDiffAt.differentiableAt (by decide)

theorem symm : (B.K z).IsSymm := h.metric.isSymm

theorem q_det : (B.q z).det ≠ 0 := h.reg.det

theorem pullψ : B.K z = pull (B.P.g (B.ψ z)) (jacmat B.ψ z) := by
  rw [← h.jac,pull_mul,← h.back_here]
  rfl

theorem pos : 0 < y (B.ψ z) := h.y_here.trans_gt h.win.recip_pos

theorem physical : IsMetricAt 2 (phys B.P.g) (B.ψ z) :=
  ⟨(((contDiffAt_y h.dom.1).inv h.pos.ne').pow 2).smul
      (h.vac.cd.of_le (by decide)),
    h.vac.dn.mono fun _ hx => hx.isSymm.smul _,
    (h.dn.toLorentz.smul (pow_pos (inv_pos.mpr h.pos) 2)).det_ne⟩

theorem interior [CurvatureAPI] : Sys.Interior B.raw (B.φ z) := by
  refine ⟨(y_pos.mp h.pos : 0 < B.ψ z 0), h.reg.cd.of_le (by decide), h.reg.eventually, ?_⟩
  have e : physLoc B.raw = pullback (stereo B.b) (phys B.P.g) := by
    funext x
    rw [pullback,phys,smul_pull,y_stereo]
    rfl
  have hi := (differentiableAt_stereo B.b (B.φ z)).continuousAt.eventually
    (h.back_here.symm ▸ (h.physical.eventually (by decide)).and h.vac.vacuum)
  filter_upwards [hi] with x hx
  rw [e,hx.1.ricci_pullback (contDiff_stereo _).contDiffAt (det_stereo_ne _ _),pullback,hx.2]
  simp [pull]

section
variable [Wedge.Chart]

theorem diff_pm : DifferentiableAt ℝ B.P.pm (B.map z) :=
  (h.win.cd_pm h.cd).differentiableAt (by decide)

theorem pm_here : B.P.pm (B.map z) = B.ψ z := h.win.pm_cart _

theorem diff_cartesian : DifferentiableAt ℝ B.cartesian (B.map z) :=
  (contDiffAt_pullback (h.pm_here.symm ▸ h.physical.contDiffAt)
    ((h.win.cd_pm h.cd).of_le (by decide))).differentiableAt (by decide)

theorem pull_cartesian : B.K z = B.Y z ^ 2 • pull (B.cartesian (B.map z)) (jacmat B.map z) := by
  have he : jacmat B.P.pm (B.map z) * jacmat B.map z = jacmat B.ψ z := h.win.jac h.diff_pm
  rw [h.pullψ,cartesian,pullback,h.pm_here,← pull_mul,he,phys,smul_pull,h.y_here,inv_pow,
    smul_inv_smul₀ (pow_ne_zero _ h.win.recip_pos.ne')]

end
end Setup

/-! ## Incoming differential identities -/

def dz : Fin 4 → ℝ := Pi.single 0 1

theorem dz_eq (i : Fin 4) : (Pi.single i 1 : V 4) 0 = dz i := by
  simp [dz, Pi.single_apply,eq_comm]

theorem dz0 : dz 0 = 1 := Pi.single_eq_same _ _
theorem dz1 : dz 1 = 0 := Pi.single_eq_of_ne (by decide) _
theorem dza (i : Fin 2) : dz (idx i) = 0 := Pi.single_eq_of_ne (idx_ne_zero i) _

theorem fderiv_Y [UIdx] (z v : V 4) : fderiv ℝ B.Y z v = B.l * v 0 := by
  unfold Y recip
  rw [((hasFDerivAt_apply 0 z).const_mul B.l).fderiv]
  rfl

namespace Setup

variable [UIdx] {B} {z : V 4} (h : B.Setup z)
include h

theorem u_bil (v : V 4) :
    bil (B.K z) (Pi.single 1 1) v = B.c z * (B.l * v 0) := by
  rw [h.pullψ,bil_pull,jacmat_mulVec,jacmat_mulVec,← pd,h.vel,bil_smul_left]
  change _ * (bil _ ((B.P.g _)⁻¹ *ᵥ dy (B.ψ z)) _) = _
  rw [h.dn.toLorentz.bil_raise_left,← fderiv_y,← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (differentiableAt_y h.dom.1) h.diff,h.preserves.fderiv_eq,fderiv_Y]

theorem u (j : Fin 4) : B.K z j 1 = B.l * dz j * B.c z := by
  rw [← bil_single (B.K z),bil_comm h.symm,h.u_bil,dz_eq,mul_comm]

variable [CurvatureAPI]

theorem hess : hessian B.K B.Y z = (-B.Y z) • B.S z := by
  have he : hessian B.raw yLoc (B.φ z) = (-B.Y z) • schouten B.raw (B.φ z) := by
    rw [h.interior.einstein.eq.eq_of_nhds,zero_smul,zero_sub,neg_smul,
      show yLoc (B.φ z) = _ from h.yφ.self_of_nhds]
  rw [K, ← hessian_congr .rfl h.yφ,h.interior.m1.hessian_pullback (h.cdφ.of_le (by decide))
    h.detφ Sys.cd_y,he,smul_pull]
  rfl

theorem christ (i j : Fin 4) :
    B.l * christApply B.K z (Pi.single i 1) (Pi.single j 1) 0 = B.Y z * B.S z i j := by
  let L : V 4 →L[ℝ] ℝ := B.l • ContinuousLinearMap.proj (R := ℝ) 0
  have e : bil (hessian B.K B.Y z) (Pi.single i 1) (Pi.single j 1) =
      -(B.l * christApply B.K z (Pi.single i 1) (Pi.single j 1) 0) :=
    bil_hessian_clm (g := B.K) (x := z) L _ _
  rw [h.hess,bil_single,Matrix.smul_apply,smul_eq_mul,neg_mul] at e
  exact neg_injective e.symm

/-- Evolution equation in `u` for the conformal metric. -/
theorem evolution (hn : ∀ᶠ x in 𝓝 z, B.Setup x) (i j : Fin 4) :
    pd 1 B.K z i j =
      (-2 * B.Y z * B.c z) * B.S z i j +
        (B.l * dz j * pd i B.c z + B.l * dz i * pd j B.c z) := by
  have hu (i j : Fin 4) : pd i B.K z j 1 = B.l * dz j * pd i B.c z := by
    have e : (fun x => B.K x j 1) =ᶠ[𝓝 z] fun x => B.l * dz j * B.c x :=
      hn.mono fun _ hx => hx.u j
    rw [← pd_matrix_elem h.diffK,e.pd_eq,pd_const_mul]
  have e := Sys.lower_christ h.symm h.metric.det_ne (Pi.single i 1) (Pi.single j 1) (Pi.single 1 1)
  rw [bil_comm h.symm,h.u_bil,h.christ,bil_single,bil_single,bil_single] at e
  unfold Sys.D at e
  rw [← pd,← pd,← pd, hu, hu] at e
  linarith only [e]

end Setup

/-! ## Algebra of the angular coframe -/

/-- Mixed metric components (angular against Z), after subtracting
the τ contribution. -/
def cross : Hy (V 4 → V 2) := fun z i =>
  B.K z (idx i) 0 - f (B.hRaw z) * (B.dtau (idx i) z * B.slope z)

namespace Setup

variable [UIdx] {B} {z : V 4} (h : B.Setup z)
include h

theorem slope_eq (i : Fin 4) :
    pd i B.φ z 0 + B.φ z 0 * pd i B.φ z 1 = B.slope z * dz i := by
  have hy : DifferentiableAt ℝ yLoc (B.φ z) :=
    (Sys.cd_y (r := 1)).differentiableAt one_ne_zero
  have he := Sys.Interior.dy (B.φ z) (pd i B.φ z)
  rw [Sys.D,pd, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp z hy h.diffφ,h.yφ.fderiv_eq,fderiv_Y,dz_eq,← pd] at he
  apply mul_left_cancel₀ (Sys.ex_ne (B.φ z))
  rw [← he,← mul_assoc,slope,Sys.ex,mul_comm B.l (Real.exp _),
    Real.exp_neg,mul_inv_cancel_left₀ (Real.exp_ne_zero _)]

theorem metric_formula (i j : Fin 4) :
    B.K z i j =
      f (B.hRaw z) *
        (B.dtau i z * (B.slope z * dz j) + B.slope z * dz i * B.dtau j z) +
      bil (B.q z) (B.E i z) (B.E j z) := by
  rw [K,pullback,pull_apply,h.reg.shape.bil_eq,form,← h.slope_eq,← h.slope_eq]
  rfl

theorem solve :
    B.E 0 z = (B.q z)⁻¹ *ᵥ ((B.basis z)⁻¹ᵀ *ᵥ B.cross z) := by
  have he : B.cross z = (B.basis z)ᵀ *ᵥ (B.q z *ᵥ B.E 0 z) := by
    funext i
    rw [cross,h.metric_formula,dz0,dza,mul_one,mul_zero,zero_mul,add_zero,
      add_sub_cancel_left]
    rfl
  rw [he,mulVec_mulVec (B.q z *ᵥ _), ← transpose_mul,
    mul_nonsing_inv _ h.basis_det.isUnit,transpose_one,one_mulVec,
    mulVec_mulVec,nonsing_inv_mul _ h.q_det.isUnit,one_mulVec]

theorem pull_screen : B.screen z = pull (B.q z) (B.basis z) := by
  ext i j
  rw [screen,Function.comp_apply,σ_eq,h.metric_formula,pull_apply,basis_col,basis_col]
  simp [dza]

theorem screen_det : (B.screen z).det ≠ 0 :=
  h.pull_screen.symm ▸ (pull_det_ne_iff.mpr ⟨h.q_det,h.basis_det⟩)

theorem split (i : Fin 4) :
    pd i B.φ z =
      B.dtau i z • Sys.T B.raw (B.φ z) +
      ((B.slope z * dz i) • Pi.single 0 1 + Sys.up (B.E i z)) := by
  ext j
  cases j using cases4 with
  | z => rw [← h.slope_eq]; simp [Sys.T,nvec_zero,Sys.up0,dtau]; ring
  | u => simp [Sys.T,nvec_one,Sys.up1,dtau]
  | a j =>
    simp [Sys.T,nvec,Sys.up,E,hRaw]
    rfl

omit h [UIdx] in
theorem contract (m : Mat 4 4) (hs : m.IsSymm) (a b : ℝ) (v w : V 2) :
    bil m (a • Pi.single 0 1 + Sys.up v) (b • Pi.single 0 1 + Sys.up w) =
      (a * b * m 0 0 + a * (ang (m 0) ⬝ᵥ w)) +
      (b * (ang (m 0) ⬝ᵥ v) + bil (σ m) v w) := by
  have h (u : V 2) : bil m (Pi.single 0 1) (Sys.up u) = ang (m 0) ⬝ᵥ u := by
    rw [bil_single_left,mulVec,dotProduct,sum4,Sys.up0,Sys.up1,
      mul_zero,mul_zero,zero_add,zero_add]
    rfl
  rw [bil_add_left,bil_add_right,bil_add_right,bil_smul_left,bil_smul_right,
    bil_single,bil_smul_left,h,bil_smul_right,bil_comm hs (Sys.up v),h,Sys.bil_up,mul_assoc]

variable [CurvatureAPI] [BianchiAPI]

theorem schouten_formula (i j : Fin 4) :
    B.S z i j =
      ((B.slope z * dz i) * (B.slope z * dz j) * Syy B.raw (B.φ z) +
        (B.slope z * dz i) * (Sya B.raw (B.φ z) ⬝ᵥ B.E j z)) +
      ((B.slope z * dz j) * (Sya B.raw (B.φ z) ⬝ᵥ B.E i z) +
        bil (Saa B.raw (B.φ z)) (B.E i z) (B.E j z)) := by
  have hn (v) : bil (schouten B.raw (B.φ z)) v (Sys.T B.raw (B.φ z)) = 0 := by
    rw [h.interior.t_eq,bil_smul_right,h.interior.s_N,mul_zero]
  rw [S,pullback,pull_apply]
  change bil _ (pd i _ _) (pd j _ _) = _
  rw [h.split i,bil_add_left,bil_smul_left,bil_comm h.interior.s_sym,hn,mul_zero,zero_add,
    h.split j,bil_add_right,bil_smul_right,hn,mul_zero,zero_add,contract _ h.interior.s_sym]
  rfl

theorem pull_S : σ (B.S z) = pull (Saa B.raw (B.φ z)) (B.basis z) := by
  ext i j
  rw [σ_eq,h.schouten_formula,pull_apply,basis_col,basis_col]
  simp [dza]

theorem trace : ((B.screen z)⁻¹ * σ (B.S z)).trace = trS B.raw (B.φ z) := by
  rw [h.pull_screen,h.pull_S,trace_pull _ _ h.basis_det]
  rfl

end Setup

/-! ## Identities at the seam -/

theorem tangent_rule {F : V 4 → V 4} {a : V 2 → V 2} {z : V 4} {t : ℝ}
    (hf : DifferentiableAt ℝ F z) (ha : DifferentiableAt ℝ a (ang z))
    (he : ∀ᶠ x in 𝓝 z, x 1 = z 1 → sp (F x) = tx t (a (ang x)))
    {i : Fin 4} (hi : i ≠ 1) :
    pd i F z 1 = 0 ∧
      ang (pd i F z) = fderiv ℝ a (ang z) (ang (Pi.single i 1)) := by
  let γ := fun s : ℝ => z + s • Pi.single i 1
  have hz : γ 0 = z := by simp [γ]
  have hd : HasDerivAt γ (Pi.single i 1) 0 := by
    simpa [γ] using ((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add z
  have hv := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hz.symm).sp
  have hw := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd.sp.sp (congrArg ang hz.symm)
  have ht : Tendsto γ (𝓝 0) (𝓝 z) := hz ▸ hd.continuousAt.tendsto
  have he' : sp (pd i F z) = tx 0 (fderiv ℝ a (ang z) (ang (Pi.single i 1))) :=
    hv.unique (((hasDerivAt_const _ t).tx hw).congr_of_eventuallyEq
      ((ht.eventually he).mono fun _ hs =>
        hs (by simp [γ,Pi.single_eq_of_ne hi.symm])))
  exact ⟨congrFun he' 0,congrArg sp he'⟩

theorem Setup.seam [Wedge.Chart] [UIdx] {B : Chart} {z : V 4} (h : B.Setup z)
    (hz : z 1 = B.P.seam) :
    sp (B.φ z) = tx B.P.τ (B.P.move B.b (ang z)) :=
  Params.adjust_seam_stereo hz _ h.weight

theorem seam_init [Wedge.Chart] [UIdx] {z : V 4}
    (hz : z 1 = B.P.seam)
    (hn : ∀ᶠ x in 𝓝 z, B.Setup x)
    (hm : DifferentiableAt ℝ (B.P.move B.b) (ang z)) :
    B.screen z = pull (B.q z) (jacmat (B.P.move B.b) (ang z)) ∧
      ∀ i : Fin 4, i ≠ 1 → B.K z i 0 = 0 := by
  have h := hn.self_of_nhds
  have he {i} (hi : i ≠ (1:Fin 4)) := tangent_rule h.diffφ hm
    (hn.mono fun _ hx he => hx.seam (he.trans hz)) hi
  have ht {i} (hi : i ≠ 1) : B.dtau i z = 0 := (he hi).1
  have hd {i} (hi : i ≠ 1) : B.E i z =
      fderiv ℝ (B.P.move B.b) (ang z) (ang (Pi.single i 1)) := by
    rw [E,ht hi,zero_smul,sub_zero,(he hi).2]
  constructor
  · rw [h.pull_screen]; congr 1
    ext j i
    change B.E (idx i) z j = _
    rw [hd (idx_ne_one i),anga]
    rfl
  · intro i hi
    rw [h.metric_formula,ht hi,ht zero_ne_one,zero_mul,mul_zero,
      add_zero,mul_zero,zero_add,hd zero_ne_one,ang0,map_zero,bil_zero_right]

/-! ## The limiting raw-stereo chart -/

def shadow := toStereo B.b ∘ B.P.stat 0 B.b
def face := B.P.loc₀ B.b ∘ B.shadow

variable {B}

namespace Lens
variable {z : Hy (V 4)} {z₀ : V 4} (h : B.Lens z z₀)
include h

theorem again {x : Hy (V 4)} (hx : Near (𝓝 z₀) x) : B.Lens x z₀ :=
  ⟨h.toShot.again hx,h.label,h.stereo⟩

theorem width [Wedge.Chart] : Ev (B.Y z ≤ B.P.width/4) :=
  h.tiny.near.ev (ge_mem_nhds (div_pos B.P.wide (by norm_num)))

variable [Wedge.Chart]

omit h in
theorem shadow_formula {x : V 4} (hx : B.P.Zoom 0 x) :
    sp (B.shadow x) = tx (Wedge.tA B.P.m (x 1)) (ang x) := by
  rw [shadow,Function.comp_apply,toStereo,sp_tx,(hx.strip B.b).zone.1.retFacts.t,
    hx.u_stat,hx.dir_stat,sph.proj_param]

theorem patch : B.P.Patch (B.shadow z₀) := by
  have hs := h.zoom.strip B.b
  refine ⟨hs.height,hs.label,?_⟩
  rw [shadow_formula h.zoom,sp_tx]; exact h.stereo

omit h in
theorem shadow_frame (i : Fin 2) {x : V 4} (hx : B.P.Zoom 0 x) :
    pd (idx i) B.shadow x 1 = 0 ∧ ang (pd (idx i) B.shadow x) = Pi.single i 1 := by
  have hd : DifferentiableAt ℝ B.shadow x :=
    ((contDiffAt_toStereo (hx.stereo_mem B.b)).comp x
      (hx.cd_stat B.b)).differentiableAt (by decide)
  have he := tangent_rule (t := Wedge.tA B.P.m (x 1)) hd differentiableAt_id
    (hx.eventually.mono fun _ hy h => by rw [shadow_formula hy,h]; rfl) (idx_ne_one i)
  rw [fderiv_id,anga] at he
  exact he

variable [Wedge.RefAPI] [FarAPI]

theorem view : B.P.View B.l B.φ B.shadow z z₀ :=
  let hs := h.adjust_scaled B.b
  ⟨hs.change (hs.jet.post (contDiffAt_toStereo (h.zoom.stereo_mem B.b)))
    (.of_forall (.of_forall fun _ => rfl)), h.patch⟩

theorem jet : NearJet 120 B.φ B.shadow z z₀ := h.view.sc.jet

theorem h_jet : NearJet 120 B.hRaw B.face z z₀ := h.view.jet_loc _

theorem q_jet : NearJet 120 B.q (σ ∘ B.face) z z₀ :=
  h.h_jet.post SkyChart.cd_σ.contDiffAt

theorem jet_E (i : Fin 4) :
    NearJet 119 (B.E i) (fun x =>
      ang (pd i B.shadow x) - pd i B.shadow x 1 • bsh (B.face x)) z z₀ :=
  let hd := h.jet.pd i (by decide : 119 + 1 ≤ 120)
  hd.pc_sp.pc_sp.sub ((hd.apply 1).smul ((h.h_jet.of_le (by decide)).post
    (Sys.cd_b contDiffAt_id (h.patch.reg₀ B.b).det)))

theorem basis_jet : NearJet 119 B.basis (fun _ => 1) z z₀ := by
  change NearJet 119 (fun x i j => B.E (idx j) x i)
    (fun _ i j => (1 : Mat 2 2) i j) z z₀
  refine .pi h.point fun i => .pi h.point fun j =>
    ((h.jet_E (idx j)).apply i).congr (.of_forall .rfl) ?_
  filter_upwards [h.zoom.eventually] with x hx
  obtain ⟨ht,ha⟩ := shadow_frame j hx
  rw [ht,zero_smul,sub_zero,ha,Pi.single_apply,one_apply]

theorem setup : Ev (B.Setup z) := by
  have hs := h.adjust_scaled B.b
  have hb : Ev ((B.basis z).det ≠ 0) :=
    h.basis_jet.near.ev (continuous_id.matrix_det.continuousAt.eventually_ne (by simp))
  filter_upwards [h.win,hs.jet.cd,h.det B.b,h.vac B.b,h.velocity B.b h.width h.color,
      h.width,h.color,hb,hs.jet.near.mem ((isOpen_stereoDom _).mem_nhds (h.zoom.stereo_mem B.b))]
    with i hi hc hd hv he hw hu hb hm
  exact ⟨hi,hm,hc,hd,hv,he,Params.weight_one hw hu.le,hb⟩

theorem local_setup : Ev (∀ᶠ x in 𝓝 z, B.Setup x) :=
  thicken h.point fun _ hx => (h.again hx).setup

theorem neighborhood : Ev (∀ᶠ x in 𝓝 z, ∀ᶠ v in 𝓝 x, B.Setup v) :=
  h.local_setup.mono fun hn => hn.eventually_nhds

end Lens

/-! ## Basic estimates in the scaled charts -/

variable {z : Hy (V 4)} {z₀ : V 4}

namespace Lens
variable (h : B.Lens z z₀)
include h

theorem coord (i : Fin 4) : Est B.s 120 0 z (fun x => x i) :=
  .regular (contDiff_apply ..).contDiffAt h.point

theorem y_est : Est B.s 120 4 z B.Y :=
  (Est.lam _).mul (h.coord 0)

variable [Wedge.Chart]

theorem c_est : Est B.s 120 0 z B.c := h.c_jet.est _

theorem c_dev : Est B.s 120 8 z (fun x => B.c x - 1) := by
  obtain ⟨a,ha,he⟩ := Wedge.Chart.c_lift B.P.mass h.zoom.belt.cut
  have hp := ((NearJet.id h.point).apply 1).prodMk h.tiny
  refine ((h.y_est.mul h.y_est).mul ((hp.post (ha.of_le (by decide))).est _)).congr
    ((hp.pc_eventually he).mono fun hu => hu.mono fun x hx => ?_)
  change B.c x = 1 + B.Y x ^ 2 * a (x 1,B.Y x) at hx
  dsimp only
  rw [hx,add_sub_cancel_left,pow_two]

theorem c_pd (i : Fin 4) : Est B.s 119 8 z (pd i B.c) :=
  (h.c_dev.pd i).congr (.of_forall (.of_forall fun _ => (pd_sub_const _).symm))

variable [Wedge.RefAPI] [FarAPI]

theorem lapse : Est B.s 119 0 z (fun x => f (B.hRaw x)) :=
  ((h.h_jet.post (Sys.cd_f contDiffAt_id)).est B.s).low

theorem dtau_est (i : Fin 4) : Est B.s 119 0 z (B.dtau i) :=
  ((h.jet.est _).pd i).entry 1

theorem slope_est : Est B.s 119 4 z B.slope :=
  ((Est.lam _).mul (((h.jet.apply 1).post contDiffAt_id.neg.exp).est B.s)).low

theorem E_est (i : Fin 4) : Est B.s 119 0 z (B.E i) :=
  (h.jet_E i).est _

theorem basis_est : Est B.s 119 0 z B.basis := h.basis_jet.est _

theorem basis_inv : Est B.s 119 0 z (fun x => (B.basis x)⁻¹) :=
  (h.basis_jet.post (contDiffAt_id.matrix_inv (by simp))).est _

theorem q_inv : Est B.s 119 0 z (fun x => (B.q x)⁻¹) :=
  ((h.q_jet.post (contDiffAt_id.matrix_inv (h.patch.reg₀ B.b).det)).est B.s).low

theorem yy : Est B.s 119 (-6) z (fun x => Syy B.raw (B.φ x)) :=
  (h.view.est_yy B.b).low

theorem ya : Est B.s 119 (-3) z (fun x => Sya B.raw (B.φ x)) :=
  (h.view.est_ya B.b).low

theorem aa : Est B.s 119 0 z (fun x => Saa B.raw (B.φ x)) :=
  (h.view.est_aa B.b).low

end Lens

/-! ## Transport with round-cut initial value -/

/-- Evaluate at seam. -/
abbrev seed (B : Chart) := putU B.P.seam

theorem label_seg (hz : |z₀ 1-B.P.seam| < 3/2) {u : ℝ}
    (hu : u ∈ uIcc B.P.seam (z₀ 1)) : |u-B.P.seam| < 3/2 :=
  (convex_ball B.P.seam (3/2)).ordConnected.uIcc_subset
    (Metric.mem_ball_self (by norm_num)) hz hu

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {d : ℤ} {f₁ f₂ : Hy (V 4 → F)}

namespace Lens
open Ultra.NearJet.Extensions
variable (h : B.Lens z z₀)
include h

theorem along {u : ℝ} (hu : u ∈ uIcc B.P.seam (z₀ 1)) :
    B.Lens (putU u z) (putU u z₀) :=
  let hb := label_seg h.label hu
  ⟨h.relabel (.const u) (hb.trans (by norm_num)), hb, h.stereo⟩

theorem seed_lens : B.Lens (B.seed z) (B.seed z₀) := h.along left_mem_uIcc

theorem seed_jet : NearJet 120 B.seed B.seed z z₀ :=
  (NearJet.fixed h.point).putU (.id h.point)

theorem transport [FiniteDimensional ℝ F]
    (hi : Est B.s k d z (fun x => f₁ (B.seed x)))
    (hd : ∀ {x : Hy (V 4)} {x₀ : V 4}, B.Lens x x₀ →
      Ev (ContDiffAt ℝ ((k+2:ℕ) : _) f₁ x) ∧ Est B.s (k+1) d x (pd 1 f₁)) :
    Est B.s k d z f₁ :=
  Est.transport h.point hi fun _ hu _ hx => hd ((h.along hu).again hx)

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI]

/-- For reading off estimates from identities. -/
theorem via (hf : Est B.s k d z f₂)
    (he : ∀ [UIdx] (x : V 4), B.Setup x → (∀ᶠ v in 𝓝 x, B.Setup v) → f₁ x = f₂ x) :
    Est B.s k d z f₁ :=
  hf.congr (h.neighborhood.mono fun hn => hn.mono fun x hx => he x hx.self_of_nhds hx)

theorem seed_view : B.P.View B.l (fun x => B.φ (B.seed x))
    (fun x => B.shadow (B.seed x)) z z₀ := by
  have hs := h.seed_lens.view.sc
  obtain ⟨_,_,ha,hp,he⟩ := hs.height
  exact ⟨⟨hs.pos, h.seed_jet.andThen hs.jet, _, _, h.seed_jet.andThen ha, hp,
    (h.seed_jet.cd.and he).mono fun h => h.1.continuousAt.eventually h.2⟩,
    h.seed_lens.patch⟩

omit [Wedge.Chart] [Wedge.RefAPI] [FarAPI] in
theorem ang_jet : NearJet 119 ang ang z z₀ :=
  cd_ang.contDiffAt.nearJet h.point

theorem initial :
    Ev (∀ᶠ x in 𝓝 z,
      sp (B.φ (B.seed x)) = tx B.P.τ (B.P.move B.b (ang x)) ∧
      B.screen (B.seed x) = pull (B.q (B.seed x)) (jacmat (B.P.move B.b) (ang x)) ∧
      ∀ i : Fin 4, i ≠ 1 → B.K (B.seed x) i 0 = 0) := by
  apply thicken h.point
  intro x hx
  have h' := h.again hx
  filter_upwards [h'.seed_lens.local_setup,(B.P.move_near B.b h'.ang_jet.near).1.cd]
    with i hn hm
  exact ⟨hn.self_of_nhds.seam rfl,B.seam_init rfl hn (hm.differentiableAt (by decide))⟩

theorem seed_screen :
    Est B.s 119 2 z (fun x => B.screen (B.seed x) - roundMetric (B.seed x)) :=
  (h.seed_view.seam_metric B.b h.ang_jet (h.initial.mono fun hn => hn.mono fun _ hx => hx.1)).congr
    (h.initial.mono fun hn => hn.mono fun _ hx => by
      dsimp only
      rw [hx.2.1]
      rfl)

/-- Transport of components with a Z index. -/
theorem transport_Z {i : Fin 4} (hi : i ≠ 1)
    (hv : ∀ {x : Hy (V 4)} {x₀ : V 4}, B.Lens x x₀ →
      Est B.s (k+1) d x (fun y => pd 1 B.K y i 0))
    (hk : ((k+2:ℕ) : ℕ∞ω) ≤ 119) :
    Est B.s k d z (fun y => B.K y i 0) := by
  refine h.transport (Est.zero.congr (h.initial.mono fun hn =>
    hn.mono fun _ hx => hx.2.2 i hi)) ?_
  intro x x₀ hx
  exact ⟨hx.setup.mono fun h => (h.metric.contDiffAt.of_le hk).matrix_elem _ _,
    hx.via (hv hx) (fun _ h _ => pd_matrix_elem h.diffK _ _)⟩

end Lens

/-! ## Gains by metric evolution -/

def factor (B : Chart) : Hy (V 4 → ℝ) := fun z => -2 * B.Y z * B.c z

section
variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI]

namespace Lens
variable (h : B.Lens z z₀)
include h

omit [Wedge.RefAPI] [FarAPI] in
theorem factor_est : Est B.s 120 4 z B.factor :=
  ((Est.fixed _).mul h.y_est).mul h.c_est

variable [CurvatureAPI]

theorem evo (i j : Fin 4)
    (hs : Est B.s k d z (fun x => B.S x i j))
    (hk : k ≤ 119) (hd : 4+d ≤ 12) :
    Est B.s k (4+d) z (fun x => pd 1 B.K x i j) := by
  have hder (i j : Fin 4) := (((Est.lam _).mul (.fixed (dz j))).mul (h.c_pd i)).low hk
  exact h.via (((h.factor_est.low (hk.trans (by decide))).mul hs).add
    (((hder i j).add (hder j i)).weak hd)) (fun _ hx hn => hx.evolution hn i j)

variable [BianchiAPI]

/-- In a Schouten slot one gains up to δ if the E coefficient
is also small in that slot. -/
theorem slots {i j : Fin 4} {a b : ℤ}
    (hi : Est B.s k a z (B.E i)) (hj : Est B.s k b z (B.E j))
    (hk : k ≤ 119 := by decide)
    (ha : a ≤ 1 := by decide) (hb : b ≤ 1 := by decide) :
    Est B.s k (a+b) z (fun x => B.S x i j) := by
  have hs (i : Fin 4) := (h.slope_est.low hk).mul (.fixed (dz i))
  have h1 := ((hs i).mul (hs j)).mul (h.yy.low hk)
  have h2 := (hs i).mul ((h.ya.low hk).dot hj)
  have h3 := (hs j).mul ((h.ya.low hk).dot hi)
  have h4 := hi.dot ((h.aa.low hk).mv hj)
  rw [zero_add] at h4
  refine h.via (((h1.weak ?_).add (h2.weak ?_)).add ((h3.weak ?_).add h4))
    (fun _ hx _ => hx.schouten_formula i j) <;> omega

theorem basic_der (i j : Fin 4) :
    Est B.s 119 4 z (fun x => pd 1 B.K x i j) :=
  h.evo i j (h.slots (h.E_est i) (h.E_est j)) le_rfl (by decide)

theorem mixed_coarse (i : Fin 2) :
    Est B.s 117 4 z (fun x => B.K x (idx i) 0) :=
  h.transport_Z (idx_ne_one i) (fun hx => (hx.basic_der ..).low) (by decide)

theorem E_z : Est B.s 117 4 z (B.E 0) := by
  have hc : Est B.s 117 4 z B.cross :=
    .pi fun i => (h.mixed_coarse i).sub
      (h.lapse.mul ((h.dtau_est _).mul h.slope_est)).low
  exact h.via ((h.q_inv.low).mv ((h.basis_inv.low).transpose.mv hc))
    (fun _ hx _ => hx.solve)

theorem mixed (i : Fin 2) : Est B.s 116 5 z (fun x => B.K x (idx i) 0) := by
  apply h.transport_Z (idx_ne_one i) _ (by decide)
  intro x x₀ hx
  exact hx.evo _ _ (d := 1)
    (hx.slots (b := 1) ((hx.E_est (idx i)).low) (hx.E_z.weak))
    (by decide) (by decide)

theorem zz : Est B.s 116 6 z (fun x => B.K x 0 0) := by
  apply h.transport_Z zero_ne_one _ (by decide)
  intro x x₀ hx
  exact hx.evo _ _ (d := 2)
    (hx.slots (a := 1) (b := 1) (hx.E_z.weak) (hx.E_z.weak))
    (by decide) (by decide)

end Lens

end

/-! ## Angular block and expansion -/

theorem pd_fixed {x : V 4} {f : V 4 → F} (hf : DifferentiableAt ℝ f x)
    (he : ∀ u, f (putU u x) = f x) :
    pd 1 f x = 0 := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq _ (der_putU x (x 1)) (putU_self x).symm
  exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (.of_forall he))

theorem round_diff (x : V 4) : DifferentiableAt ℝ roundMetric x :=
  round_cd.differentiable one_ne_zero _

theorem pd_round (x : V 4) : pd 1 roundMetric x = 0 :=
  pd_fixed (round_diff x) fun _ => rfl

namespace Setup
variable [UIdx] {x : V 4} (h : B.Setup x)
include h

theorem cd_screen : ContDiffAt ℝ 119 B.screen x :=
  SkyChart.cd_σ.contDiffAt.comp x h.metric.contDiffAt

theorem diff_screen : DifferentiableAt ℝ B.screen x :=
  h.cd_screen.differentiableAt (by decide)

theorem pd_screen : pd 1 B.screen x = σ (pd 1 B.K x) :=
  Sys.D_σ (h.metric.contDiffAt.of_le (by decide)) _

variable [CurvatureAPI]

theorem pd_screen_eq (hn : ∀ᶠ v in 𝓝 x, B.Setup v) :
    pd 1 B.screen x = B.factor x • σ (B.S x) := by
  rw [h.pd_screen]
  ext i j
  rw [Matrix.smul_apply,σ_eq,σ_eq,h.evolution hn,dza,dza,
    mul_zero,zero_mul,zero_mul,add_zero,add_zero]
  rfl

theorem expansion [BianchiAPI] (hn : ∀ᶠ v in 𝓝 x, B.Setup v) :
    ((B.screen x)⁻¹ * pd 1 B.screen x).trace = B.factor x * trS B.raw (B.φ x) := by
  rw [h.pd_screen_eq hn,mul_smul_comm,trace_smul,h.trace,smul_eq_mul]

end Setup

namespace Lens

variable (h : B.Lens z z₀)
include h

theorem round_est : Est B.s 117 0 z roundMetric := .regular round_cd.contDiffAt h.point

theorem round_inv : Est B.s 117 0 z (fun x => (roundMetric x)⁻¹) :=
  .regular (round_cd.contDiffAt.matrix_inv (round_det z₀)) h.point

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI]

theorem screen_inv : Est B.s 119 0 z (fun x => (B.screen x)⁻¹) :=
  h.via ((h.basis_inv.mm h.q_inv).mm h.basis_inv.transpose)
    (fun _ hx _ => by rw [hx.pull_screen,inv_pull])

variable [CurvatureAPI] [BianchiAPI]

theorem screen_pd : Est B.s 119 4 z (pd 1 B.screen) := by
  refine .matrix fun i j => h.via (h.basic_der (idx i) (idx j)) ?_
  intro _ x hx _
  rw [hx.pd_screen,σ_eq]

theorem screen_dev : Est B.s 117 2 z (fun x => B.screen x - roundMetric x) := by
  refine h.transport h.seed_screen.low ?_
  intro x x₀ hx
  refine ⟨hx.setup.mono fun h => h.cd_screen.sub round_cd.contDiffAt,
    hx.via (hx.screen_pd.low.weak) ?_⟩
  intro _ v hv _
  exact (pd_sub hv.diff_screen (round_diff v)).trans (by rw [pd_round,sub_zero])

theorem screen_est : Est B.s 117 0 z B.screen :=
  h.via (h.screen_dev.weak.add h.round_est) (fun _ _ _ => (sub_add_cancel ..).symm)

theorem round_difference :
    Est B.s 117 2 z (fun x => (roundMetric x)⁻¹ - (B.screen x)⁻¹) :=
  h.via ((h.round_inv.mm h.screen_dev).mm h.screen_inv.low)
    (fun x hx _ => by
      rw [mul_sub,sub_mul,mul_assoc,mul_nonsing_inv _ hx.screen_det.isUnit,
        nonsing_inv_mul _ (round_det x).isUnit,mul_one,one_mul])

theorem screen_trace : Est B.s 119 6 z (fun x =>
    ((B.screen x)⁻¹ * pd 1 B.screen x).trace + 2 * B.Y x) := by
  have he := h.factor_est.mul (h.view.est_trace B.b)
  have hd := ((Est.fixed (-2)).mul h.y_est).mul h.c_dev
  refine h.via ((he.add hd.weak).low) ?_
  intro _ v hv hn
  rw [hv.expansion hn,factor]
  ring

/-- Leading expansion; one can equally take the round trace
because we already know the angular metric to `O(δ²)`. -/
theorem round_trace : Est B.s 117 6 z (fun x =>
    ((roundMetric x)⁻¹ * pd 1 B.screen x).trace + 2 * B.Y x) :=
  h.via (((h.round_difference.mm h.screen_pd.low).trace).add h.screen_trace.low)
    (fun _ _ _ => by rw [sub_mul,trace_sub,← add_assoc,sub_add_cancel])

end Lens
end Chart
end

/-!
## Return to Cartesian components

Two steps:

* Work in the Cartesian null frame `frame`. Metric components
  read off from `K`. All but the angular block are particularly
  close to Minkowski. Time derivative trace: exploit the leading
  expansion to see cancellation.
* Transfer the resulting estimates back to Cartesian components.
  Here it matters that the frame does not depend on time (indeed,
  depends only on angular labels).
-/

namespace Chart

variable (B : Chart)

def devMap : Hy Field := LR.dev B.cartesian ∘ B.map
def frameDiff : Hy Field := fun x => pull (B.devMap x) (frame B.b x)
def angDiff : Hy (V 4 → Mat 2 2) := σ ∘ B.frameDiff

/-- `yu`; to first order, the rescaling of the screen is
multiplication by `1 + yu`. -/
def offsetR : Hy (V 4 → ℝ) := fun x => B.Y x * x 1

/-- Higher-order error when approximating `angDiff`. -/
def remainder : Hy (V 4 → Mat 2 2) := fun x =>
  B.angDiff x - ((B.screen x - roundMetric x) + B.offsetR x • roundMetric x)

namespace Setup

variable [Wedge.Chart] [UIdx] {B} {z : V 4} (h : B.Setup z)
include h

theorem entry (i j : Fin 4) :
    B.frameDiff z i j =
      (coeff B.l z i * coeff B.l z j) * B.K z i j -
        gram (roundMetric z) i j := by
  rw [frameDiff,devMap,Function.comp_apply,LR.dev,sub_pull,frame.gram_eq,
    Matrix.sub_apply,h.win.metric B.b h.pull_cartesian]

theorem symmetric : (B.frameDiff z).IsSymm := by
  have hp : (phys B.P.g (B.ψ z)).IsSymm := h.physical.isSymm
  have hg : (B.cartesian (B.map z)).IsSymm := by
    rw [cartesian,pullback,h.pm_here]; exact hp.pull _
  exact (hg.sub (isSymm_eta 4)).pull _

theorem out0 : B.frameDiff z 0 0 = z 0 * z 0 * B.K z 0 0 := by
  rw [h.entry,coeff0,neg_mul_neg,gram.row0]
  simp

theorem outA (i : Fin 2) :
    B.frameDiff z (idx i) 0 = (B.R z)⁻¹ * (-(z 0)) * B.K z (idx i) 0 := by
  rw [h.entry,coeffa,coeff0,gram.a0,sub_zero]

theorem in0 : B.frameDiff z 0 1 = -(B.c z - 1) := by
  have := h.win.pos.ne'
  have hl : B.l ≠ 0 := h.win.lp.ne'
  rw [h.entry,coeff0,coeff1,h.u,dz0,mul_one,gram.row0,Pi.single_eq_same,recip]
  field_simp
  ring

theorem in1 : B.frameDiff z 1 1 = 0 := by
  rw [h.entry,h.u,dz1,gram.row1]
  simp

theorem inA (i : Fin 2) : B.frameDiff z (idx i) 1 = 0 := by
  rw [h.entry,h.u,dza,gram.a1]
  simp

theorem angular : B.angDiff z =
    ((B.R z)⁻¹ * (B.R z)⁻¹) • B.screen z - roundMetric z := by
  ext i j
  rw [angDiff,Function.comp_apply,σ_eq,h.entry,coeffa,coeffa,gram.aa]
  rfl

theorem residual :
    B.remainder z =
      ((B.offsetR z * B.offsetR z) * (((3 - B.offsetR z) * (4:ℝ)⁻¹) *
        ((B.R z)⁻¹ * (B.R z)⁻¹))) • B.screen z +
      B.offsetR z • (B.screen z - roundMetric z) := by
  have he : B.offsetR z * B.offsetR z * (((3 - B.offsetR z) * (4:ℝ)⁻¹) *
      ((B.R z)⁻¹ * (B.R z)⁻¹)) = (B.R z)⁻¹ * (B.R z)⁻¹ - (1 + B.offsetR z) := by
    have hh : B.R z ≠ 0 := h.win.span_pos.ne'
    field_simp
    rw [show B.R z = 1 - B.offsetR z / 2 from rfl]
    ring
  rw [he,remainder,h.angular,sub_smul,add_smul,one_smul,smul_sub]
  abel

/-! ## Differentiation in the null frame -/

theorem diff_dev : DifferentiableAt ℝ (LR.dev B.cartesian) (B.map z) :=
  h.diff_cartesian.sub (differentiableAt_const _)

theorem diff_map : DifferentiableAt ℝ B.devMap z :=
  h.diff_dev.comp z ((h.win.cd_cart _).differentiableAt (by decide))

omit h [Wedge.Chart] [UIdx] in
theorem diff_frame : DifferentiableAt ℝ (frame B.b) z :=
  (frame.cd _).differentiable (by decide) _

theorem diff_frameDiff : DifferentiableAt ℝ B.frameDiff z :=
  (diff_frame.matrix_transpose.matrix_mul h.diff_map).matrix_mul diff_frame

theorem diff_angular : DifferentiableAt ℝ B.angDiff z :=
  (SkyChart.cd_σ.differentiable one_ne_zero _).comp z h.diff_frameDiff

theorem pd_frameDiff : pd 1 B.frameDiff z = pull (pd 1 B.devMap z) (frame B.b z) := by
  unfold frameDiff pull
  have hf := diff_frame (z := z) (B := B)
  rw [pd_matrix_mul (hf.matrix_transpose.matrix_mul h.diff_map) hf,
    pd_matrix_mul hf.matrix_transpose h.diff_map,pd_matrix_transpose hf,
    pd_fixed hf (fun _ => rfl)]
  simp

theorem pd_angular : pd 1 B.angDiff z = σ (pd 1 B.frameDiff z) := by
  ext i j
  rw [σ_eq,← pd_matrix_elem h.diff_angular,← pd_matrix_elem h.diff_frameDiff]
  rfl

omit h [Wedge.Chart] in
theorem offset_pd :
    DifferentiableAt ℝ B.offsetR z ∧ pd 1 B.offsetR z = B.Y z := by
  have hy : DifferentiableAt ℝ B.Y z := (cd_recip _).differentiable one_ne_zero z
  have hu := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) z
  refine ⟨hy.mul hu.differentiableAt,?_⟩
  have he := pd_mul (i := 1) hy hu.differentiableAt
  rw [pd_fixed hy (fun _ => rfl),hu.pd] at he
  simp at he
  exact he

theorem pd_remainder :
    pd 1 B.angDiff z = pd 1 B.screen z + B.Y z • roundMetric z + pd 1 B.remainder z := by
  obtain ⟨hd,he⟩ := offset_pd (B := B) (z := z)
  change _ = _ + pd 1 (B.angDiff -
    ((B.screen - roundMetric) + B.offsetR • roundMetric)) z
  have hc := h.diff_screen.sub (round_diff z)
  have hm := hd.smul (round_diff z)
  rw [pd_sub h.diff_angular (hc.add hm),pd_add hc hm,
    pd_sub h.diff_screen (round_diff _),pd_smul hd (round_diff _),
    pd_round,smul_zero,he,sub_zero,add_zero,add_sub_cancel]

end Setup

/-! ## Null-frame estimates -/

variable {B} {z : Hy (V 4)} {z₀ : V 4}

namespace Lens
variable (h : B.Lens z z₀)
include h

theorem offset_est : Est B.s 117 4 z B.offsetR :=
  (h.y_est.mul (h.coord 1)).low

theorem span_inv : Est B.s 117 0 z (fun x => (B.R x)⁻¹) :=
  ((h.jet_R.post (contDiffAt_id.inv one_ne_zero)).est B.s).low

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI] [CurvatureAPI] [BianchiAPI]

theorem remainder_est : Est B.s 117 6 z B.remainder := by
  have hu := ((Est.fixed 3).sub h.offset_est.weak).mul (.fixed (4:ℝ)⁻¹)
  have hr := ((h.offset_est.mul h.offset_est).mul
    (hu.mul (h.span_inv.mul h.span_inv))).smul h.screen_est
  exact h.via ((hr.weak).add (h.offset_est.smul h.screen_dev))
    (fun _ hx _ => hx.residual)

theorem angular_est : Est B.s 117 2 z B.angDiff :=
  h.via (h.remainder_est.weak.add
    (h.screen_dev.add (h.offset_est.smul h.round_est).weak))
    (fun _ _ _ => by rw [remainder,sub_add_cancel])

theorem angular_pd : Est B.s 116 4 z (pd 1 B.angDiff) :=
  h.via ((h.screen_pd.low.add ((h.y_est.low).smul h.round_est).low).add
    (h.remainder_est.pd 1).weak) (fun _ hx _ => hx.pd_remainder)

theorem angular_trace :
    Est B.s 116 6 z (fun x => ((roundMetric x)⁻¹ * pd 1 B.angDiff x).trace) :=
  h.via (h.round_trace.low.add ((h.round_inv.low).mm (h.remainder_est.pd 1)).trace)
    (fun x hx _ => by
      rw [hx.pd_remainder,mul_add,mul_add,trace_add,trace_add,mul_smul_comm,
          nonsing_inv_mul _ (round_det x).isUnit,trace_smul,trace_one]
      norm_num [mul_comm])

omit [CurvatureAPI] [BianchiAPI] in
theorem in_est (i : Fin 4) :
    Est B.s 116 5 z (fun x => B.frameDiff x i 1) := by
  cases i using cases4 with
  | z => exact h.via h.c_dev.neg.weak.low (fun _ hx _ => hx.in0)
  | u => exact h.via .zero (fun _ hx _ => hx.in1)
  | a i => exact h.via .zero (fun _ hx _ => hx.inA i)

theorem out_est (i : Fin 4) :
    Est B.s 116 5 z (fun x => B.frameDiff x i 0) := by
  cases i using cases4 with
  | z =>
    exact h.via ((((h.coord 0).mul (h.coord 0)).low).mul h.zz).weak
      (fun _ hx _ => hx.out0)
  | u => exact h.via (h.in_est 0) (fun _ hx _ => hx.symmetric.apply _ _)
  | a i =>
    exact h.via (((h.span_inv.mul (h.coord 0).neg.low).low).mul (h.mixed i))
      (fun _ hx _ => hx.outA i)

theorem frame_cases (i j : Fin 4) :
    Est B.s 116 5 z (fun x => B.frameDiff x i j) ∨
      ∃ a b : Fin 2, i = idx a ∧ j = idx b := by
  cases j using cases4 with
  | z => exact .inl (h.out_est i)
  | u => exact .inl (h.in_est i)
  | a j =>
    cases i using cases4 with
    | z => exact .inl (h.via (h.out_est _) (fun _ hx _ => hx.symmetric.apply _ _))
    | u => exact .inl (h.via (h.in_est _) (fun _ hx _ => hx.symmetric.apply _ _))
    | a i => exact .inr ⟨_,_,rfl,rfl⟩

theorem frame_est : Est B.s 116 2 z B.frameDiff := by
  refine .matrix fun i j => ?_
  rcases h.frame_cases i j with hr | ⟨a,b,rfl,rfl⟩
  · exact hr.weak
  · exact (h.angular_est.elem a b).low

omit [CurvatureAPI] [BianchiAPI] in
theorem pd_fast {i j : Fin 4} (hr : Est B.s 116 5 z (fun x => B.frameDiff x i j)) :
    Est B.s 115 5 z (fun x => pd 1 B.frameDiff x i j) :=
  h.via (hr.pd 1) (fun _ hx _ => (pd_matrix_elem hx.diff_frameDiff i j).symm)

theorem frame_pd : Est B.s 115 4 z (pd 1 B.frameDiff) := by
  refine .matrix fun i j => ?_
  rcases h.frame_cases i j with hr | ⟨a,b,rfl,rfl⟩
  · exact (h.pd_fast hr).weak
  · exact h.via (h.angular_pd.elem a b).low (fun _ hx _ => by rw [hx.pd_angular,σ_eq])

theorem dev_trace : Est B.s 115 5 z (fun x => (eta 4 * pd 1 B.devMap x).trace) :=
  h.via ((h.pd_fast (h.out_est 1)).neg.add
    ((h.pd_fast (h.in_est 0)).neg.add h.angular_trace.weak.low))
    (fun _ hx _ => by
      rw [frame.trace B.b _,hx.pd_angular,hx.pd_frameDiff])

end Lens

/-! ## Transfer to Cartesian coordinates -/

theorem unframe (b : Bool) (x : V 4) (G : Mat 4 4) :
    G = pull (pull G (frame b x)) (frame b x)⁻¹ := by
  rw [← pull_mul,mul_nonsing_inv _ (frame.det b x).isUnit]
  simp [pull]

theorem unframe_col (b : Bool) (x : V 4) (G : Mat 4 4) (i : Fin 4) :
    G *ᵥ (frame b x).col i = (frame b x)⁻¹ᵀ *ᵥ (pull G (frame b x)).col i := by
  change (G * frame b x).col i = ((frame b x)⁻¹ᵀ * pull G (frame b x)).col i
  rw [pull,← mul_assoc,← mul_assoc,← transpose_mul,
    mul_nonsing_inv _ (frame.det b x).isUnit,transpose_one,one_mul]

def correction (B : Chart) : Hy Field := fun x =>
  ((1/2) * (-(x 0) * B.Y x)) • pd 0 B.devMap x

theorem Setup.time [Wedge.Chart] [UIdx] {x : V 4} (h : B.Setup x) :
    pd 0 B.cartesian (B.map x) = B.correction x + pd 1 B.devMap x :=
  (pd_sub_const (eta 4)).symm.trans (h.win.partial_time _ h.diff_dev)

namespace Lens
variable (h : B.Lens z z₀)
include h

theorem frame_inv : Est B.s 116 0 z (fun x => (frame B.b x)⁻¹) :=
  .regular (((frame.cd_inv B.b).of_le (by decide)).contDiffAt) h.point

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI] [CurvatureAPI] [BianchiAPI]

theorem field_est : Est B.s 116 2 z B.devMap :=
  h.via ((h.frame_inv.transpose.mm h.frame_est).mm h.frame_inv)
    (fun _ _ _ => unframe ..)

theorem pd_est : Est B.s 115 4 z (pd 1 B.devMap) :=
  h.via (((h.frame_inv.transpose.low).mm h.frame_pd).mm h.frame_inv.low)
    (fun _ hx _ => by rw [hx.pd_frameDiff]; exact unframe ..)

theorem correction_est : Est B.s 115 6 z B.correction :=
  (((Est.fixed _).mul ((h.coord 0).neg.mul h.y_est)).low).smul (h.field_est.pd 0)

theorem time_est : Est B.s 115 4 z (fun x => pd 0 B.cartesian (B.map x)) :=
  h.via (h.correction_est.weak.add h.pd_est) (fun _ hx _ => hx.time)

theorem time_trace : Est B.s 115 5 z (fun x => (eta 4 * pd 0 B.cartesian (B.map x)).trace) :=
  h.via (((Est.fixed (eta 4)).mm h.correction_est).trace.weak.add h.dev_trace)
    (fun _ hx _ => by rw [hx.time,mul_add,trace_add])

theorem long_est : Est B.s 116 5 z (fun x => B.devMap x *ᵥ LR.L (B.map x)) := by
  have h₀ : Est B.s 116 5 z (fun x => (B.frameDiff x).col 0) := .pi h.out_est
  have h₁ : Est B.s 116 5 z (fun x => (B.frameDiff x).col 1) := .pi h.in_est
  have ha := (h.jet_ratio.post
    (((contDiffAt_const (c := (1:ℝ))).add contDiffAt_id).div_const 2)).est B.s
  have hb := (Est.fixed 1).sub (h.jet_ratio.est B.s)
  refine h.via (((ha.low).smul (h.frame_inv.transpose.mv h₀)).add
    ((hb.low).smul (h.frame_inv.transpose.mv h₁))) ?_
  intro _ x hx _
  rw [show LR.L (B.map x) = _ from hx.win.long B.b,
    mulVec_add,mulVec_smul,mulVec_smul,
    unframe_col _ _ _ 0,unframe_col _ _ _ 1]
  rfl

theorem final_est {q : Hy (V 4)} (hq : Ev (B.map z = q)) : Weak B.cartesian q :=
  h.weak hq h.field_est.low h.time_est.low h.long_est.low h.time_trace.low

end Lens
end Chart

/-! ## Conclusion -/

variable [Wedge.Chart] [Wedge.RefAPI] [FarAPI] [CurvatureAPI] [BianchiAPI]

theorem Params.adjusted (P : Params) : Adjusted P.m P.T P.g P.pm := by
  refine ⟨P.pm_ok, P.pm_tends, ?_⟩
  intro q ht hq
  obtain ⟨s,b,z,z₀,h,he⟩ := P.cover_late ht hq
  exact h.final_est he

public theorem makeCollarAPI : CollarAPI where
  adjust {m T g} h := by
    obtain ⟨C,ε,hε,hr⟩ := h.far
    let P : Params := ⟨m,T,g,C,ε,h.mass,h.time,h.room,hε,hr⟩
    exact ⟨P.pm,P.adjusted⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.Collar.makeCollarAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar
