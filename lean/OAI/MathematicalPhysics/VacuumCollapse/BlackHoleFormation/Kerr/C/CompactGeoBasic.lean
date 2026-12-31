module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CompactHigh
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Frame
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusParams

/-!
# Stationary geometry: preliminaries
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
sb_fix_matrix
open SmoothBranching.CEFE SmoothBranching.Ultra Filter

/-!
## Smoothness and orientation in the physical stationary frame

Here we relate our compact-region coframe convention to the explicit Kerr metric,
track joint parameter regularity for the commutants, and check time orientation via
a radial test vector in the Schwarzschild case.
-/

namespace Geo
open SmoothBranching
open scoped SmoothBranching.RealArith

/-!
### Basic facts about the physical metric

Positivity ranges and coframe algebra.
-/

section

variable {p z : V 4}

namespace Here

variable (h : Here p z)
include h

lemma band : x z ∈ Model.band := ⟨by rarith [h.hx], h.hx'⟩
lemma lt : x z < 2 := Model.band_lt h.band
lemma rpos : 0 < r z := inv_pos.mpr h.hx
lemma rx : r z * x z = 1 := inv_mul_cancel₀ h.hx.ne'
lemma σpos : 0 < sigma p z :=
  add_pos_of_pos_of_nonneg (pow_pos h.rpos _) (sq_nonneg _)
lemma mpos : 0 < Model.mass p := Model.mass_pos h.hp
lemma subpos : 0 < r z - Model.mass p := by
  rarith [h.rx, h.hx' * h.rpos, (Model.mass_mem h.hp).2]

/-- Monotonicity across the trapped set. -/
lemma f'_pos : 0 < f' p z := by
  have d : Δ p z < (r z - Model.mass p)^2 := by
    have m := (Model.mass_mem h.hp).1
    unfold Δ R
    rarith [m, m * m, Model.spinSq_lt h.hp]
  rw [f', sub_pos, div_lt_iff₀ (pow_pos h.subpos _)]
  rarith [d * h.mpos, h.subpos * (pow_pos h.subpos 2)]

lemma P_eq : Model.P p (x z) = x z ^ 4 * Δ p z := by
  unfold Model.P Model.D Model.A Δ R r
  have := h.hx
  field_simp

lemma q_eq : Model.q p z = x z ^ 2 * sigma p z := by
  unfold Model.q Model.c sigma r
  have := h.hx
  field_simp

end Here

namespace Ext

variable (h : Ext p z)
include h

lemma rootpos : 0 < root p z := Real.sqrt_pos_of_pos h.pos

lemma rootsq : root p z ^ 2 = Δ p z := Real.sq_sqrt h.pos.le

lemma κ_pos : 0 < κ p z := mul_pos h.rootpos h.f'_pos

lemma b_pos : 0 < b p z := div_pos h.κ_pos h.σpos

end Ext

section

variable (p z : V 4)

/-- Coframe on a vector. -/
def lift : V 4 →L[ℝ] V 4 := mvL (θ p z)

/-- Physical metric (both arguments in coordinates). -/
def g (v w : V 4) : ℝ := mdot (lift p z v) (lift p z w)

lemma lift_eq (v) : lift p z v = r z • Model.E p z v := by
  change ((x z)⁻¹ • (Model.raw p z).cof) *ᵥ v = _
  rw [Matrix.smul_mulVec, Model.cof_raw_mulVec]
  rfl

lemma g_comm (v w) : g p z v w = g p z w v := mdot_flip ..

lemma g_smul (v w) (a : ℝ) : g p z v (a • w) = a * g p z v w := by
  unfold g
  rw [← mdotL_apply, map_smul, map_smul, smul_eq_mul, mdotL_apply]

lemma g_add (v w u) : g p z v (w + u) = g p z v w + g p z v u := by
  unfold g
  rw [← mdotL_apply, map_add, map_add, mdotL_apply, mdotL_apply]

lemma g_sub (v w u) : g p z v (w - u) = g p z v w - g p z v u := by
  unfold g
  rw [← mdotL_apply, map_sub, map_sub, mdotL_apply, mdotL_apply]

end

namespace Here

variable (h : Here p z)
include h

lemma reg : Phy.Reg (Model.raw p z) :=
  ⟨Model.det_raw h.hp h.band, h.hx.ne'⟩

lemma vol_pos : 0 < vol (θ p z) := abs_pos.mpr h.reg.theta_det

lemma inv : θ p z * e p z = 1 := h.reg.inv

lemma e_lift (v) : e p z *ᵥ lift p z v = v := by
  rw [lift, mvL_apply, Matrix.mulVec_mulVec, mul_eq_one_comm.mp h.inv, Matrix.one_mulVec]

lemma surj : Function.Surjective (lift p z) := fun v => ⟨e p z *ᵥ v, by
  rw [lift, mvL_apply, Matrix.mulVec_mulVec, h.inv, Matrix.one_mulVec]⟩

lemma metric (u v) :
    g p z u v = r z ^ 2 * Model.gForm p z (Model.s p (x z)) (Model.b p (x z)) u v := by
  rw [g, lift_eq, lift_eq, ← mdotL_apply, map_smul, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul, mdotL_apply, Model.mdot_E h.hp h.band, Model.bil_g,
    ← mul_assoc, ← sq]

lemma grad_eq {df a : V 4} (ha : ∀ v, df ⬝ᵥ v = mdotL (lift p z v) a) :
    grad (e p z) df = a := by
  refine eq_of_mdot (h.surj.forall.mpr fun v => ?_)
  rw [mdot_flip, mdot_grad, h.e_lift, ha, mdotL_apply]

end Here

lemma Bi_eq (p z) : Bi p z = b p z • Li p z :=
  map_smul (lift p z) _ _

end

/-!
### Joint regularity
-/

section

/-- Joint smoothness. -/
abbrev CD (p z : V 4) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (φ : V 4 → V 4 → W) : Prop :=
  ContDiffAt ℝ ∞ (Function.uncurry φ) (p,z)

variable {p z : V 4}

lemma CD.fix {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : V 4 → V 4 → W} (h : CD p z φ) : ContDiffAt ℝ ∞ (φ p) z :=
  Model.Family.via_joint (contDiffAt_const (c := p)) contDiffAt_id h

namespace Here
open SmoothBranching.Extensions

variable (h : Here p z)
include h

lemma fam : Model.Safe Prod.fst Prod.snd (p,z) := Model.Safe.joint h.hp h.band

lemma cθ : CD p z θ :=
  (Phy.theta_cd h.reg).comp (f := Function.uncurry Model.raw) (p,z) h.fam.craw

lemma ce : CD p z e :=
  (Phy.frame_cd h.reg).comp (f := Function.uncurry Model.raw) (p,z) h.fam.craw

lemma cΓ : CD p z Γ :=
  (Phy.gamma_cd h.reg).comp (f := Function.uncurry Model.raw) (p,z) h.fam.craw

lemma clift : CD p z lift :=
  mvL.contDiff.comp_contDiffAt _ h.cθ

lemma cLi : CD p z Li :=
  h.clift.clm_apply contDiffAt_const

lemma cr : CD p z (fun _ => r) :=
  h.fam.cx.inv h.hx.ne'

lemma cR : CD p z R :=
  (h.cr.pow 2).add (Model.contDiff_spinSq.comp_contDiffAt _ contDiffAt_fst)

lemma cσ : CD p z sigma := (h.cr.pow 2).add (h.fam.cμ.pow 2)

lemma cΔ : CD p z Δ :=
  h.cR.sub ((contDiffAt_const.mul h.fam.cmass).mul h.cr)

lemma cf : CD p z f :=
  (((contDiffAt_const.mul h.cr).mul h.cΔ).div (h.cr.sub h.fam.cmass) h.subpos.ne').sub h.cR

lemma cf' : CD p z f' :=
  (contDiffAt_const.mul h.cr).sub (((contDiffAt_const.mul h.fam.cmass).mul h.cΔ).div
    ((h.cr.sub h.fam.cmass).pow 2) (pow_ne_zero _ h.subpos.ne'))

lemma cRv : CD p z (fun _ => Rv) :=
  contDiffAt_const.tx (((contDiffAt_const.sub h.fam.cx).smul contDiffAt_const).sub
    ((h.fam.cx.pow 2).neg.smul h.fam.cn))

lemma cJ : CD p z J :=
  contDiffAt_const.tx (((contDiffAt_const.sub h.fam.cx).smul h.fam.cv).sub
    ((contDiffAt_const (c := (0:ℝ))).smul h.fam.cn))

lemma cP : CD p z P :=
  (h.cR.smul contDiffAt_const).add h.cJ

lemma cY : CD p z Y :=
  (h.cf.smul contDiffAt_const).sub h.cJ

lemma cYi : CD p z Yi :=
  h.clift.clm_apply h.cY

lemma eventually : ∀ᶠ w in nhds z, Here p w :=
  (continuous_x.continuousAt.eventually (Ioo_mem_nhds h.hx h.hx')).mono fun _ hw =>
    ⟨h.hp, hw.1, hw.2⟩

end Here

namespace Ext

variable (h : Ext p z)
include h

lemma croot : CD p z root := h.cΔ.sqrt h.pos.ne'

lemma cκ : CD p z κ := h.croot.mul h.cf'

lemma cb : CD p z b := h.cκ.div h.cσ h.σpos.ne'

lemma cα : CD p z α := (h.cr.mul h.croot).div h.cσ h.σpos.ne'

lemma cX : CD p z X :=
  (h.croot.smul h.cRv).sub ((h.fam.cs.div h.croot h.rootpos.ne').smul h.cP)

lemma cXi : CD p z Xi :=
  h.clift.clm_apply h.cX

lemma cAi : CD p z Ai :=
  h.clift.clm_apply (((h.cr.sub h.fam.cmass).div (h.cσ.mul (h.croot.pow 3))
    (mul_ne_zero h.σpos.ne' (pow_ne_zero _ h.rootpos.ne'))).smul h.cP)

lemma cBi : CD p z Bi :=
  h.clift.clm_apply (h.cb.smul contDiffAt_const)

lemma eventually : ∀ᶠ w in nhds z, Ext p w := by
  filter_upwards [h.toHere.eventually, h.cΔ.fix.continuousAt.eventually (lt_mem_nhds h.pos)]
    with w hw hp
  exact ⟨hw, hp⟩

end Ext

/-! ### Stationarity -/

variable (p z) (t : ℝ)

lemma static_x : x (tx t (sp z)) = x z :=
  Model.x_eq (sp_tx ..)

lemma static_ang : ang (tx t (sp z)) = ang z :=
  Model.ang_eq (sp_tx ..)

lemma static_r : r (tx t (sp z)) = r z := by
  simp only [r, static_x]

lemma static_f : f p (tx t (sp z)) = f p z := by
  simp only [f, Δ, R, static_r]

lemma static_Rv : Rv (tx t (sp z)) = Rv z := by
  simp only [Rv, static_x, static_ang, dpolar]

lemma static_J : J p (tx t (sp z)) = J p z := by
  simp only [J, static_x, static_ang, dpolar, Model.v]

lemma static_raw : Model.raw p (tx t (sp z)) = Model.raw p z :=
  Model.raw_eq_of_sp_eq p (sp_tx ..)

lemma static_θ : θ p (tx t (sp z)) = θ p z := by
  simp only [θ, static_raw]

lemma static_e : e p (tx t (sp z)) = e p z := by
  simp only [e, static_raw]

lemma static_Γ : Γ p (tx t (sp z)) = Γ p z := by
  simp only [Γ, static_raw]

lemma static_Li : Li p (tx t (sp z)) = Li p z := by
  simp only [Li, static_θ]

lemma static_Xi : Xi p (tx t (sp z)) = Xi p z := by
  simp only [Xi, static_θ, X, root, Δ, P, R, static_x, static_r, static_Rv, static_J]

lemma static_Yi : Yi p (tx t (sp z)) = Yi p z := by
  simp only [Yi, static_θ, Y, static_f, static_J]

end

/-!
### Time orientation

In the Schwarzschild frame. We do this directly in internal
components, using the radial null basis from the coframe construction;
cf. also the model cone calculations in the Plus group.
-/

namespace Here

variable {z : V 4} (h : Here 0 z)
include h

/-- A radial internal vector. -/
private def negRad (z : V 4) (a b : ℝ) : V 4 :=
  -(x z • Model.resolve z a b 0)

private lemma negRad_dot (u : V 4) (a b : ℝ) :
    mdotL (lift 0 z u) (negRad z a b) =
      Model.α 0 z u * b + Model.β 0 z u * a := by
  rw [lift_eq, negRad, map_neg, map_smul, map_smul, smul_apply, mdotL_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm (x z), ← mul_assoc, h.rx]
  change -(1 * mdot (Model.resolve z _ _ _) _) = _
  rw [Model.mdot_resolve h.lt _ _ _ _ (Model.ang_dot_γ _ h.lt _) (dotProduct_zero _),
    dotProduct_zero, add_zero, one_mul, neg_neg]

private lemma timelike_grad {df : V 4} (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (he : ∀ u, df ⬝ᵥ u = Model.α 0 z u * b + Model.β 0 z u * a) :
    Timelike (-grad (e 0 z) df) := by
  rw [h.grad_eq (a := negRad z a b) (fun u => by rw [h.negRad_dot, he]), negRad, neg_neg]
  refine Timelike.smul ⟨?_, ?_⟩ h.hx
  · simp [Model.resolve, Model.N, Model.L]
    positivity
  · rw [Model.mdot_resolve h.lt _ _ _ _ (dotProduct_zero _) (dotProduct_zero _),
      dotProduct_zero, add_zero, neg_lt_zero]
    positivity

lemma timelike_t : Timelike (-grad (e 0 z) (e4 0)) := by
  refine h.timelike_grad 1 (Model.b 0 (x z)/2) one_pos
    (half_pos (Model.b_pos h.hp h.band)) fun u => ?_
  rw [e4, single_dotProduct, one_mul, ← Model.θ_zero z u, Model.θ_eq h.hp h.band,
    Model.q_zero]
  rarith

lemma timelike_x (hx : 1/2 < x z) : Timelike (-grad (e 0 z) (covX z)) := by
  have hs : Model.s 0 (x z) < -1 := by
    rw [Model.s_inner _ (by rarith [hx]), Model.P_zero]
    have d : 1 - 2*x z < 0 := by rarith [hx]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (pow_pos h.hx _) d)
  refine h.timelike_grad (-Model.f 0 (x z)) (Model.k 0 z) ?_ ?_ fun u => ?_
  · exact neg_pos.mpr (div_neg_of_neg_of_pos (by rarith [hs]) (Model.b_pos h.hp h.band))
  · rw [Model.k, Model.q_zero]; rarith [hs]
  · rw [covX_dot, Model.dx_eq h.hp h.band]
    rarith

private lemma dot_le {u : V 4} (ht : 0 ≤ u 0) :
    mdot (-grad (e 0 z) (e4 0)) (lift 0 z u) ≤ 0 := by
  rw [mdot_flip, ← mdotL_apply, map_neg, mdotL_apply, mdot_flip, mdot_grad, h.e_lift,
    e4, single_dotProduct, one_mul]
  exact neg_nonpos.mpr ht

lemma causal {u : V 4} (ht : 0 ≤ u 0) (hg : g 0 z u u ≤ 0) :
    Causal (lift 0 z u) :=
  Causal.of_mdot h.timelike_t hg (h.dot_le ht)

lemma timelike {u : V 4} (ht : 0 ≤ u 0) (hg : g 0 z u u < 0) :
    Timelike (lift 0 z u) :=
  Timelike.of_mdot h.timelike_t hg (h.dot_le ht)

end Here

/-!
## Polar coordinates and variations

Setup for computing the deformation tensors of explicit vector fields:
use Lie-differentiation of the metric as a quadratic on the tangent bundle,
and evaluate on arbitrary variations in polar coordinates. Also record the
elementary signs/ranges for the exterior commutants.
-/

/-!
### First variations

A directional-derivative helper for the stationary metric calculations.
-/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- First variation of a differentiable quantity. -/
structure Vary (z v : E) (f : E → F) (a : F) : Prop where
  diff : DifferentiableAt ℝ f z
  eq : fderiv ℝ f z v = a

namespace Vary

variable {z v : E} {u w : E → F} {a b : F} {f g : E → ℝ} {r s : ℝ}

lemma uniq (h : Vary z v u a) (h' : Vary z v u b) : a = b :=
  h.eq.symm.trans h'.eq

lemma change (h : Vary z v u a) (he : a = b) : Vary z v u b :=
  he ▸ h

lemma congr (h : Vary z v u a) (he : w =ᶠ[nhds z] u) : Vary z v w a :=
  ⟨h.diff.congr_of_eventuallyEq he, by rw [he.fderiv_eq, h.eq]⟩

lemma of_diff (v : E) (h : DifferentiableAt ℝ u z) :
    Vary z v u (fderiv ℝ u z v) :=
  ⟨h, rfl⟩

lemma const (a : F) : Vary z v (fun _ => a) 0 :=
  ⟨differentiableAt_const _, by rw [fderiv_fun_const]; rfl⟩

lemma add (hu : Vary z v u a) (hw : Vary z v w b) :
    Vary z v (fun y => u y + w y) (a + b) :=
  ⟨hu.diff.add hw.diff, by rw [fderiv_fun_add hu.diff hw.diff, ← hu.eq, ← hw.eq]; rfl⟩

lemma sub (hu : Vary z v u a) (hw : Vary z v w b) :
    Vary z v (fun y => u y - w y) (a - b) :=
  ⟨hu.diff.sub hw.diff, by rw [fderiv_fun_sub hu.diff hw.diff, ← hu.eq, ← hw.eq]; rfl⟩

lemma smul (hf : Vary z v f r) (hu : Vary z v u a) :
    Vary z v (fun y => f y • u y) (r • u z + f z • a) :=
  ⟨hf.diff.smul hu.diff, by
    rw [fderiv_fun_smul hf.diff hu.diff, ← hf.eq, ← hu.eq]
    exact add_comm _ _⟩

lemma mul (hf : Vary z v f r) (hg : Vary z v g s) :
    Vary z v (fun y => f y * g y) (r * g z + f z * s) :=
  hf.smul hg

lemma const_mul (hf : Vary z v f r) (a : ℝ) :
    Vary z v (fun y => a * f y) (a * r) :=
  ((const a).mul hf).change (by simp)

lemma sq (hf : Vary z v f r) :
    Vary z v (fun y => f y ^ 2) (2 * f z * r) := by
  simp only [pow_two]
  exact (hf.mul hf).change (by rarith)

lemma div_of (hf : Vary z v f r) (hg : Vary z v g s) (hn : g z ≠ 0)
    {t : ℝ} (ht : t * g z + f z / g z * s = r) :
    Vary z v (fun y => f y / g y) t := by
  let q := fun y => f y / g y
  have hq := of_diff v (z := z) (u := q) (by
    simp only [q, div_eq_mul_inv]
    exact hf.diff.mul (hg.diff.inv hn))
  have he := (hq.mul hg).uniq (hf.congr <|
    (hg.diff.continuousAt.eventually_ne hn).mono fun _ h => div_mul_cancel₀ _ h)
  exact hq.change <| mul_right_cancel₀ hn <| add_right_cancel (he.trans ht.symm)

lemma inv (hf : Vary z v f r) (hn : f z ≠ 0) :
    Vary z v (fun y => (f y)⁻¹) (-((f z)⁻¹ ^ 2) * r) := by
  simp only [← one_div]
  exact (const 1).div_of hf hn (by field_simp; rarith)

lemma ap {φ : E → F →L[ℝ] G} {c : F →L[ℝ] G}
    (h : Vary z v φ c) (hu : Vary z v u a) :
    Vary z v (fun y => φ y (u y)) (c (u z) + φ z a) :=
  ⟨h.diff.clm_apply hu.diff, by
    rw [fderiv_clm_apply h.diff hu.diff, ← h.eq, ← hu.eq]
    exact add_comm _ _⟩

lemma clm (hu : Vary z v u a) (c : F →L[ℝ] G) :
    Vary z v (fun y => c (u y)) (c a) :=
  ((const c).ap hu).change (zero_add _)

lemma dot {u w : E → V 3} {a b} (hu : Vary z v u a) (hw : Vary z v w b) :
    Vary z v (fun y => u y ⬝ᵥ w y) (a ⬝ᵥ w z + u z ⬝ᵥ b) := by
  let d : V 3 →L[ℝ] V 3 →L[ℝ] ℝ := toCB _ (show IsBilinearMap ℝ dotProduct from
    ⟨add_dotProduct, smul_dotProduct, dotProduct_add,
      fun _ _ _ => dotProduct_smul ..⟩)
  exact (hu.clm d).ap hw

lemma comp {φ : F → G} {c} (h : Vary (u z) a φ c) (hu : Vary z v u a) :
    Vary z v (fun y => φ (u y)) c :=
  ⟨h.diff.comp _ hu.diff, by rw [fderiv_fun_comp z h.diff hu.diff,
    ContinuousLinearMap.comp_apply, hu.eq, h.eq]⟩

lemma fst (z v : E × F) : Vary z v Prod.fst v.1 :=
  ⟨differentiableAt_fst, by rw [fderiv_fst]; rfl⟩

lemma snd (z v : E × F) : Vary z v Prod.snd v.2 :=
  ⟨differentiableAt_snd, by rw [fderiv_snd]; rfl⟩

end Vary
end

/-!
### Lie derivatives and strains

Lie differentiation as differentiation on the tangent bundle. Transference to the physical frame.
-/

section

abbrev TV := V 4 × V 4

/-- Lie derivative of a quantity defined on the tangent bundle. -/
abbrev IsLie (W : V 4 → V 4) (z v : V 4) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : TV → F) (a : F) : Prop :=
  Vary (z,v) (W z, fderiv ℝ W z v) φ a

def bracket (U W : V 4 → V 4) (z : V 4) : V 4 :=
  fderiv ℝ W z (U z) - fderiv ℝ U z (W z)

variable {p z v : V 4} {W U : V 4 → V 4}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : V 4 → F} {a : F}

lemma varyLie (W : V 4 → V 4) (v) (h : Vary z (W z) φ a) :
    IsLie W z v (fun q => φ q.1) a :=
  Vary.comp (u := Prod.fst) h (Vary.fst ..)

lemma lie_congr {f g : TV → F} (h : IsLie W z v f a)
    (he : ∀ᶠ w in nhds z, ∀ u, g (w,u) = f (w,u)) :
    IsLie W z v g a :=
  h.congr ((continuous_fst.continuousAt.eventually he).mono fun _ hw => hw _)

section

variable (h : ContDiffAt ℝ ∞ φ z) (hW : DifferentiableAt ℝ W z)
include h

private lemma diff : DifferentiableAt ℝ (fderiv ℝ φ) z :=
  (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

private lemma sym (u v) : fderiv ℝ (fderiv ℝ φ) z u v = fderiv ℝ (fderiv ℝ φ) z v u :=
  (h.isSymmSndFDerivAt (by simp)).eq u v

include hW

private lemma lie_aux (h' : Vary z v (fun y => fderiv ℝ φ y (W y)) a) :
    fderiv ℝ (fderiv ℝ φ) z v (W z) + fderiv ℝ φ z (fderiv ℝ W z v) = a :=
  ((Vary.of_diff v (diff h)).ap (Vary.of_diff v hW)).uniq h'

/-- `Lie_W dφ = d(Wφ)`. -/
lemma lie_d (h' : Vary z v (fun y => fderiv ℝ φ y (W y)) a) :
    IsLie W z v (fun q => fderiv ℝ φ q.1 q.2) a :=
  ((varyLie W v (Vary.of_diff _ (diff h))).ap (Vary.snd ..)).change
    ((congrArg (· + _) (sym h _ v)).trans (lie_aux h hW h'))

lemma bracket_d (hU : DifferentiableAt ℝ U z)
    (ha : Vary z (U z) (fun y => fderiv ℝ φ y (W y)) a)
    {b} (hb : Vary z (W z) (fun y => fderiv ℝ φ y (U y)) b) :
    fderiv ℝ φ z (bracket U W z) = a - b := by
  rw [bracket, map_sub, ← lie_aux h hW ha, ← lie_aux h hU hb, sym h, add_sub_add_left_eq_sub]

end

/-- Metric as a quadratic. -/
def metricQ (p : V 4) (q : TV) : ℝ := g p q.1 q.2 q.2

/-- Internal covariant derivative of a lifted field. -/
def nablaLift (p z : V 4) (W : V 4 → V 4) : Frm (V 4) :=
  nabla p z (fun y => lift p y (W y))

lemma eval_pd [FiniteDimensional ℝ F] (φ : V 4 → F) (z v) :
    evalFrm v (fun i => pd i φ z) = fderiv ℝ φ z v :=
  (fderiv_apply_eq_sum_pd φ z v).symm

namespace Here

variable (h : Here p z)
include h

private lemma varyθ (v) :
    Vary z v (θ p) (evalFrm v (fun i => pd i (θ p) z)) := by
  rw [eval_pd]
  exact Vary.of_diff v (h.cθ.fix.differentiableAt (by simp))

lemma liftData (hW : DifferentiableAt ℝ W z) :
    LiftData (θ p z) (fun i => pd i (θ p) z) (W z) (fun i => pd i W z)
      (lift p z (W z)) (fun i => pd i (fun y => lift p y (W y)) z) := by
  refine ⟨rfl, fun i => ?_⟩
  have t := h.varyθ (e4 i)
  rw [evalFrm_e4] at t
  exact ((t.clm mvL).ap (Vary.of_diff _ hW)).eq

lemma lift_bracket (ht : Tor p z) (hU : DifferentiableAt ℝ U z) (hW : DifferentiableAt ℝ W z) :
    evalFrm (lift p z (U z)) (nablaLift p z W) -
    evalFrm (lift p z (W z)) (nablaLift p z U) =
      lift p z (bracket U W z) := by
  rw [bracket, ← eval_pd, ← eval_pd]
  have hh := (h.liftData hU).bracket (h.liftData hW) h.inv ht
  unfold nablaLift nabla
  rw [hh]
  rw [lift, mvL_apply]

lemma lie_metric (ht : Tor p z) (hW : DifferentiableAt ℝ W z) (v) :
    IsLie W z v (metricQ p)
      (2 * mdot (lift p z v) (evalFrm (lift p z v) (nablaLift p z W))) := by
  have d := ((varyLie W v (h.varyθ _)).clm mvL).ap (Vary.snd ..)
  refine ((d.clm mdotL).ap d).change ?_
  rw [mdotL_apply, mdotL_apply, mdot_flip, ← two_mul]
  congr 1
  have e := (h.liftData hW).deform h.inv ht v
  rw [eval_pd W] at e
  exact e.symm

/-- Identify the strain in the orthonormal frame from a metric variation. -/
lemma strain_eq (ht : Tor p z) (hW : DifferentiableAt ℝ W z) {D : Frm (V 4)}
    (hs : ∀ v, IsLie W z v (metricQ p)
      (2 * mdotL (lift p z v) (evalFrm (lift p z v) D))) :
    symPart (nablaLift p z W) = symPart D :=
  symPart_ext (h.surj.forall.mpr fun v =>
    mul_left_cancel₀ two_ne_zero ((h.lie_metric ht hW v).uniq (hs v)))

end Here

/-- Quadratic of a simple product of two coordinate vectors lifted. -/
lemma rank_eq (p z u v w) :
    mdotL (lift p z u) (evalFrm (lift p z u) (rankOne (lift p z v) (lift p z w))) =
      g p z u v * g p z u w := by
  rw [evalFrm_rankOne, map_smul, smul_eq_mul, mdot_flip]
  rfl

end

/-!
### Polar components of the coordinate fields
-/

section

/-- Stationary time coordinate. -/
def clk : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0

/-- Radial differential. -/
def dr := fderiv ℝ r

/-- Sphere differential, ambient-vector-valued. -/
def dn := fderiv ℝ ang

/-- Angular velocity cross product. -/
def rot (p : V 4) : V 3 →L[ℝ] V 3 :=
  (crossProduct (Model.spin p)).toContinuousLinearMap

variable {p z : V 4}

lemma rot_dot (p u w) : rot p u ⬝ᵥ w = -(u ⬝ᵥ rot p w) := by
  change (Model.spin p ⨯₃ u) ⬝ᵥ w = -(u ⬝ᵥ (Model.spin p ⨯₃ w))
  symm
  rw [neg_eq_iff_eq_neg, triple_product_permutation, triple_product_permutation,
    ← cross_anticomm (Model.spin p) u, dotProduct_neg, dotProduct_comm]

lemma rot_perp (p u) : rot p u ⬝ᵥ u = 0 := by
  rw [dotProduct_comm]
  exact dot_cross_self ..

lemma clk_apply (v) : clk v = v 0 := rfl

lemma clk_L : clk L = 1 := by simp [clk_apply, L, e4]

lemma clk_Rv (z) : clk (Rv z) = 0 := rfl

lemma clk_J (p z) : clk (J p z) = 0 := rfl

lemma clk_P (p z) : clk (P p z) = R p z := by
  rw [P, map_add, map_smul, clk_L, clk_J, add_zero, smul_eq_mul, mul_one]

namespace Here

variable (h : Here p z)
include h

lemma varX (u) : Vary z u x (fderiv ℝ x z u) :=
  Vary.of_diff u ((contDiffAt_x (k := ∞) h.lt).differentiableAt (by simp))

lemma varR (u) : Vary z u r (dr z u) :=
  Vary.of_diff u (h.cr.fix.differentiableAt (by simp))

lemma varAng (u) : Vary z u ang (dn z u) :=
  Vary.of_diff u ((contDiffAt_ang (k := ∞) h.lt).differentiableAt (by simp))

lemma varV (u) : Vary z u (Model.v p) (rot p (dn z u)) :=
  (h.varAng u).clm (rot p)

lemma dr_eq (u) : dr z u = -(r z ^ 2) * fderiv ℝ x z u :=
  ((h.varX u).inv h.hx.ne').eq

lemma dx_eq (u) : fderiv ℝ x z u = -(x z ^ 2) * dr z u := by
  rw [h.dr_eq, r]
  have := h.hx
  field_simp

lemma polar {u v : V 4} (ht : clk u = clk v) (hr : dr z u = dr z v)
    (hn : dn z u = dn z v) : u = v :=
  polar_ext h.lt ht (by rw [h.dx_eq, h.dx_eq v, hr]) hn

lemma dx_L : fderiv ℝ x z L = 0 := pd_zero_x h.lt
lemma dn_L : dn z L = 0 := pd_zero_ang h.lt
lemma dr_L : dr z L = 0 := by rw [h.dr_eq, h.dx_L, mul_zero]

lemma dn_Rv : dn z (Rv z) = 0 := fderiv_ang_dpolar h.lt (dotProduct_zero _) _ _

lemma dr_Rv : dr z (Rv z) = 1 := by
  rw [h.dr_eq, Rv, fderiv_x_dpolar h.lt (dotProduct_zero _), neg_mul_neg,
    ← mul_pow, h.rx, one_pow]

lemma dn_J : dn z (J p z) = Model.v p z :=
  fderiv_ang_dpolar h.lt (Model.ang_dot_v ..) _ _

lemma dr_J : dr z (J p z) = 0 := by
  rw [h.dr_eq, J, fderiv_x_dpolar h.lt (Model.ang_dot_v ..), mul_zero]

lemma dn_P : dn z (P p z) = Model.v p z := by
  rw [P, map_add, map_smul, h.dn_L, h.dn_J, smul_zero, zero_add]

lemma dr_P : dr z (P p z) = 0 := by
  rw [P, map_add, map_smul, h.dr_L, h.dr_J, smul_zero, zero_add]

lemma dr_X : dr z (X p z) = root p z := by
  rw [X, map_sub, map_smul, map_smul, h.dr_Rv, h.dr_P, smul_zero, sub_zero,
    smul_eq_mul, mul_one]

lemma v_sq : Model.v p z ⬝ᵥ Model.v p z = R p z - sigma p z := by
  rw [Model.v_sq h.lt, R, sigma]
  rarith

end Here

lemma lie_clk {W : V 4 → V 4} (hW : DifferentiableAt ℝ W z) {u a}
    (ha : Vary z u (fun y => clk (W y)) a) :
    IsLie W z u (fun q => clk q.2) a :=
  ((Vary.snd ..).clm clk).change (((Vary.of_diff u hW).clm clk).uniq ha)

lemma bracket_clk {W U : V 4 → V 4}
    (hW : DifferentiableAt ℝ W z) (hU : DifferentiableAt ℝ U z) {a b}
    (ha : Vary z (U z) (fun y => clk (W y)) a)
    (hb : Vary z (W z) (fun y => clk (U y)) b) :
    clk (bracket U W z) = a - b := by
  rw [bracket, map_sub, ((Vary.of_diff _ hW).clm clk).uniq ha,
    ((Vary.of_diff _ hU).clm clk).uniq hb]

namespace Here

variable (h : Here p z) {W : V 4 → V 4} (hW : DifferentiableAt ℝ W z)
include h hW

lemma lie_dr {u a} (ha : Vary z u (fun y => dr y (W y)) a) :
    IsLie W z u (fun q => dr q.1 q.2) a :=
  lie_d h.cr.fix hW ha

lemma lie_dn {u a} (ha : Vary z u (fun y => dn y (W y)) a) :
    IsLie W z u (fun q => dn q.1 q.2) a :=
  lie_d (contDiffAt_ang h.lt) hW ha

end Here
end

/-!
### Signs in the Schwarzschild exterior
-/

variable {z : V 4}

lemma J_zero (z) : J 0 z = 0 := by simp [J, dpolar]

lemma Yi_zero (z) : Yi 0 z = f 0 z • Li 0 z := by
  change lift 0 z (Y 0 z) = _ • lift 0 z L
  rw [Y, J_zero, sub_zero, map_smul]

lemma ext_zero (hx : 0 < x z) (hx' : x z < 1/2) : Ext 0 z := by
  have h : Here 0 z := ⟨Model.zero_small, hx, by rarith [hx']⟩
  have hr : 2 < r z := by rarith [hx' * h.rpos, h.rx]
  refine ⟨h, ?_⟩
  rw [Δ, R, Model.mass_zero, Model.spinSq_zero]
  rarith [hr * h.rpos]

namespace Ext

variable (h : Ext 0 z)
include h

lemma timelike_L : Timelike (Li 0 z) := by
  refine h.timelike (show 0 ≤ clk L by rw [clk_L]; exact zero_le_one) ?_
  have n : fderiv ℝ ang z L = 0 := h.dn_L
  rw [h.metric]
  have negP : -Model.P 0 (x z) < 0 := by
    rw [h.P_eq]; exact neg_lt_zero.mpr (mul_pos (pow_pos h.hx _) h.pos)
  have c : L 0 = 1 := clk_L
  refine mul_neg_of_pos_of_neg (pow_pos h.rpos _) ?_
  simpa [Model.gForm, h.dx_L, n, c] using negP

lemma timelike_A : Timelike (Ai 0 z) := by
  change Timelike (lift 0 z (A 0 z))
  rw [A, P, R, J_zero, Model.spinSq_zero, add_zero, add_zero, map_smul, map_smul]
  exact (h.timelike_L.smul (pow_pos h.rpos _)).smul
    (div_pos h.subpos (mul_pos h.σpos (pow_pos h.rootpos _)))

lemma timelike_B : Timelike (Bi 0 z) := by
  rw [Bi_eq]
  exact h.timelike_L.smul h.b_pos

lemma f_trap : f 0 z = 0 ↔ x z = 1/3 := by
  have hp := h.subpos.ne'
  rw [Model.mass_zero] at hp
  have e : f 0 z = r z ^ 2 * (r z - 3) / (r z - 1) := by
    rw [f, Δ, R, Model.mass_zero, Model.spinSq_zero]
    field_simp
    rarith
  rw [e, div_eq_zero_iff, or_iff_left hp, mul_eq_zero, or_iff_right (pow_ne_zero _ h.rpos.ne'),
    sub_eq_zero, r, one_div, inv_eq_iff_eq_inv]

lemma Xi_trans : covX z ⬝ᵥ (e 0 z *ᵥ Xi 0 z) < 0 := by
  change covX z ⬝ᵥ (e 0 z *ᵥ lift 0 z (X 0 z)) < 0
  rw [h.e_lift, covX_dot, h.dx_eq, h.dr_X]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos h.hx _)) h.rootpos

end Ext
end Geo

namespace Scene

lemma GeoOK.outside {s : Scene} {p : Probe s.d.zone} (h : s.GeoOK p)
    (he : p.rad < 1/2) : Geo.Ext 0 p.pole :=
  Geo.ext_zero h.here.hx (p.x_pole.symm ▸ he)

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.C
