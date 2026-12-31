module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.FrameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateProofs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Star.Real

/-!
# Propagation of physicality for the far-strip system

Local argument following [V] Q2.3. The profile system accepts every
sufficiently regular physical (double-null vacuum) solution in an adapted
frame. Conversely on the physical locus we read back both metric and frame
from slots of the state. Physicality propagates across a cut as follows:

* Redevelop the lower-side solution locally through the cut. We work
  in coordinates adapted to it for the local Einstein redevelopment
  and optical extensions, then invert the restored DN coordinates and
  match the parallel screen frame.
* At the cut, use local uniqueness for the symmetric profile system.

We check quantitatively that `CutMargin` suffices, for a margin coefficient
uniform over compact ranges of metric, independently of higher jets,
frame choice and non-metric fields in the system.

Finally, given abstract pack estimates (`InputOK`, `OutputOK`), combine
with the PDE solver (`SolveAPI`) to obtain the candidate solution on a patch
and the uniqueness lemma (`PatchAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
section
open _root_.Matrix _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## Redevelopment of the DN metric -/

section

variable {x : V 4}

/-- Extend a solution of the transport equation by flowing to the cut. -/
lemma transport_ext {k : ℕ} (hk : 1 ≤ k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : V 4 → V 4} {A : V 4 → E}
    (hv : ContDiffAt ℝ k v x) (hv0 : v x 0 ≠ 0)
    (hA : ContDiffAt ℝ k A x)
    (hold : ∀ᶠ y in 𝓝 x, y 0 < x 0 → fderiv ℝ A y (v y) = 0) :
    ∃ B, ContDiffAt ℝ k B x ∧
      (∀ᶠ y in 𝓝 x, y 0 < x 0 → B y = A y) ∧
      ∀ᶠ y in 𝓝 x, fderiv ℝ B y (v y) = 0 := by
  let u y := (v y 0)⁻¹ • v y
  have hv' := (contDiffAt_apply ℝ _ 0 _).comp x hv
  have hu : ContDiffAt ℝ k u x := (hv'.inv hv0).smul hv
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hk0 := (zero_lt_one.trans_le hk').ne'
  obtain ⟨W, hW, ho, hx⟩ := mem_nhds_iff.mp (show _ ∈ 𝓝 x from
    (hu.eventually (by simp)).and ((hA.eventually (by simp)).and
      ((hv'.continuousAt.eventually_ne hv0).and hold)))
  let D := (fun p : ℝ × V 3 => tx p.1 p.2) ⁻¹' W
  let w (p : ℝ × V 3) := sp (u (tx p.1 p.2))
  let P := ode D w
  have hw : ContDiffOn ℝ k w D := fun p hp =>
    (((hW hp).1.comp p (contDiffAt_fst.tx contDiffAt_snd)).sp).contDiffWithinAt
  have hD : IsOpen D := ho.preimage (continuous_fst.tx continuous_snd)
  have hg : P.Good := ode_good_of_contDiffOn hD (hw.of_le hk')
  let γ (y : V 4) t := tx t (P.flow (y 0) (sp y) t)
  let path (y : V 4) := P.life (y 0) (sp y)
  have hγ0 y : γ y (y 0) = y := by simp only [γ, P.flow_self, tx_sp]
  have hγW {y t} (hl : t ∈ path y) : γ y t ∈ W := hg.finish hl
  have hl0 {y} (hy : y ∈ W) : y 0 ∈ path y :=
    hg.lives_refl (show tx (y 0) (sp y) ∈ W by rwa [tx_sp])
  have hmap : ContDiffAt ℝ k (fun y : V 4 => (y 0, sp y, x 0)) x :=
    (contDiffAt_apply ..).prodMk (contDiffAt_id.sp.prodMk contDiffAt_const)
  have hl : ∀ᶠ y in 𝓝 x, x 0 ∈ path y :=
    hmap.continuousAt (hg.isOpen_flowSet.mem_nhds (hl0 hx))
  have hd {y t} (ht : t ∈ path y) : HasDerivAt (γ y) (u (γ y t)) t := by
    have h0 : u (γ y t) 0 = 1 := inv_mul_cancel₀ (hW (hγW ht)).2.2.1
    rw [← tx_sp (u (γ y t)), h0]
    exact (hasDerivAt_id ..).tx (hg.hasDerivAt ht)
  let B y := A (γ y (x 0))
  have hB : ContDiffAt ℝ k B x :=
    (show ContDiffAt ℝ k A (γ x (x 0)) from (hW (hγW (hl0 hx))).2.1).comp x
      (contDiffAt_const.tx ((hg.contDiffAt_flowMap (hl0 hx) hk' (by simp)
        (fun _ h => hw.contDiffAt (hD.mem_nhds (hg.finish (hg.uIcc_life (hl0 hx) h))))).comp (g := P.flowMap) x hmap))
  refine ⟨B, hB, ?_, ?_⟩
  · filter_upwards [hl] with y hl hlt
    have hder {t} (ht : t ∈ Icc (y 0) (x 0)) := by
      have hl' := hg.uIcc_life hl (Icc_subset_uIcc ht)
      exact ((hW (hγW hl')).2.1.differentiableAt hk0).hasFDerivAt.comp_hasDerivAt t (hd hl')
    have he : (A ∘ γ y) (x 0) = (A ∘ γ y) (y 0) := by
      refine constant_of_has_deriv_right_zero
        (fun t ht => (hder ht).continuousAt.continuousWithinAt) ?_ _ (right_mem_Icc.mpr hlt.le)
      intro t ht
      have ht' := Ico_subset_Icc_self ht
      have hz := (hW (hγW (hg.uIcc_life hl (Icc_subset_uIcc ht')))).2.2.2 ht.2
      simpa only [u, map_smul, hz, smul_zero] using
        (hder ht').hasDerivWithinAt (s := Ici t)
    exact he.trans (congrArg A (hγ0 y))
  · filter_upwards [hl, hB.eventually (by simp), ho.mem_nhds hx] with y hl hb hy
    have he : B ∘ γ y =ᶠ[𝓝 (y 0)] fun _ => B y := by
      filter_upwards [(hg.isOpen_life _ _).mem_nhds (hl0 hy)] with t ht
      dsimp only [Function.comp_apply, B, γ]
      rw [tx_zero, sp_tx, hg.flow_flow ht hl]
    have hd' : HasDerivAt (B ∘ γ y)
        (fderiv ℝ B (γ y (y 0)) (u (γ y (y 0)))) (y 0) :=
      ((show ContDiffAt ℝ k B (γ y (y 0)) by rwa [hγ0]).differentiableAt hk0).hasFDerivAt
        |>.comp_hasDerivAt _ (hd (hl0 hy))
    rw [hγ0] at hd'
    have hz := hd'.unique ((hasDerivAt_const ..).congr_of_eventuallyEq he)
    rw [show v y = v y 0 • u y from (smul_inv_smul₀ (hW hy).2.2.1 _).symm, map_smul, hz, smul_zero]

public lemma lower_germ {τ : V 4 → ℝ} {a : ℝ} {P : V 4 → Prop}
    (hτ : ∀ᶠ y in 𝓝 x, ContinuousAt τ y)
    (h : ∀ᶠ y in 𝓝 x, τ y < a → P y) :
    ∀ᶠ y in 𝓝 x, τ y < a → ∀ᶠ z in 𝓝 y, P z := by
  filter_upwards [hτ, h.eventually_nhds] with y hτ h hy
  exact h.mp ((hτ.eventually (gt_mem_nhds hy)).mono fun _ hlt hp => hp hlt)

public lemma lower_frequently {τ : V 4 → ℝ} (hx : pd 0 τ x ≠ 0) :
    ∃ᶠ y in 𝓝 x, τ y < τ x := by
  intro h
  have hm : IsLocalMin τ x := h.mono fun _ hy => le_of_not_gt hy
  exact hx (by rw [pd, hm.fderiv_eq_zero, _root_.zero_apply])

public lemma lower_eq {τ : V 4 → ℝ} (hx : pd 0 τ x ≠ 0)
    {E : Type*} [TopologicalSpace E] [T2Space E] {f g : V 4 → E}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, τ y < τ x → f y = g y) :
    f x = g x :=
  tendsto_nhds_unique_of_frequently_eq hf hg ((lower_frequently hx).mp h)

public lemma lower_eq_cut {τ : V 4 → ℝ} (hτ : ContDiffAt ℝ 1 τ x) (hx : pd 0 τ x ≠ 0)
    {E : Type*} [TopologicalSpace E] [T2Space E] {f g : V 4 → E}
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (h : ∀ᶠ y in 𝓝 x, τ y < τ x → f y = g y) :
    ∀ᶠ y in 𝓝 x, τ y = τ x → f y = g y := by
  filter_upwards [(hτ.pd (m := 0) 0 (by simp)).continuousAt.eventually_ne hx,
    hf, hg, h.eventually_nhds] with y hy hf hg h he
  exact lower_eq hy hf hg (by rwa [he])

lemma coord_inverse {k : ℕ∞ω} (hk : 1 ≤ k)
    {F : V 4 → V 4} (hF : ContDiffAt ℝ k F x)
    (hi : ∀ v, fderiv ℝ F x v = 0 → v = 0) :
    ∃ G, ContDiffAt ℝ k G (F x) ∧
      (∀ᶠ y in 𝓝 x, G (F y) = y) ∧
      (∀ᶠ y in 𝓝 (F x), F (G y) = y) ∧
      ∀ᶠ y in 𝓝 (F x), (jacmat G y).det ≠ 0 := by
  have hd : (jac (flat 4) (flat 4) F x).det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    rw [jac_flat_mulVec] at he
    exact hv (hi v he)
  obtain ⟨e, hx, rfl, he⟩ := (cdAt_flat_iff.mpr hF).local_inverse' hk hd
  change OpenPartialHomeomorph (V 4) (V 4) at e
  have hg := cdAt_flat_iff.mp he
  have hl := (e.open_source.eventually_mem hx).mono fun _ => e.left_inv
  have hr := (e.open_target.eventually_mem (e.map_source hx)).mono fun _ => e.right_inv
  refine ⟨_, hg, hl, hr, ?_⟩
  have hm : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [ContinuousAt, e.left_inv hx] using hg.continuousAt
  filter_upwards [hr.eventually_nhds, (hg.of_le hk).eventually (by simp),
    hm.eventually ((hF.of_le hk).eventually (by simp))] with y he hg hF
  intro hd
  obtain ⟨v, hv, he'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [jacmat_mulVec] at he'
  have hc := ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp y
    (hg.differentiableAt one_ne_zero).hasFDerivAt).unique
      ((hasFDerivAt_id ..).congr_of_eventuallyEq he)
  exact hv (by
    have hz := congrArg (fun L : V 4 →L[ℝ] V 4 => L v) hc.symm
    simpa [he'] using hz)

def cut (H : V 4 → ℝ) (y : V 4) := tx (H y) (sp y)

lemma cut_inj {H : V 4 → ℝ} (hH : DifferentiableAt ℝ H x)
    (hp : pd 0 H x ≠ 0) (v : V 4) (hv : fderiv ℝ (cut H) x v = 0) : v = 0 := by
  have he := (txCLE 3).hasFDerivAt.comp x
    (hH.hasFDerivAt.prodMk (spCLM 3).hasFDerivAt)
  change HasFDerivAt (cut H) _ x at he
  have h : (fderiv ℝ H x v, sp v) = 0 := by
    apply (txCLE 3).injective
    rw [map_zero]
    rw [he.fderiv] at hv
    exact hv
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h
  have he : v = v 0 • Pi.single 0 1 := by
    ext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp
    exact congrFun h2 j
  rw [he, map_smul] at h1
  rw [he, (smul_eq_zero.mp h1).resolve_right hp, zero_smul]

@[expose] public def cov (F : V 4 → ℝ) (x : V 4) : V 4 := fun i => pd i F x

lemma cov_dot (F : V 4 → ℝ) (x v : V 4) : cov F x ⬝ᵥ v = fderiv ℝ F x v := by
  rw [dotProduct_comm]
  exact (fderiv_apply_eq_sum_pd ..).symm

lemma cov_comp {F : V 4 → ℝ} {G : V 4 → V 4}
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    cov (F ∘ G) x = (jacmat G x)ᵀ *ᵥ cov F (G x) := by
  ext i
  have hv (v : V 4) : cov (F ∘ G) x ⬝ᵥ v = ((jacmat G x)ᵀ *ᵥ cov F (G x)) ⬝ᵥ v := by
    rw [mulVec_transpose, ← dotProduct_mulVec, jacmat_mulVec, cov_dot, cov_dot,
      fderiv_comp x hF hG]
    rfl
  simpa using hv (Pi.single i 1)

@[expose] public def pair (g : Mat 4 4) (F G : V 4 → ℝ) (x : V 4) :=
  bil g⁻¹ (cov F x) (cov G x)

def vec (g : Mat 4 4) (F : V 4 → ℝ) (x : V 4) :=
  g⁻¹ *ᵥ cov F x

lemma pair_vec (g) (F G) (x) :
    pair g F G x = fderiv ℝ F x (vec g G x) :=
  cov_dot ..

lemma pair_pull {T U : V 4 → ℝ} {G : V 4 → V 4}
    (g : V 4 → Mat 4 4)
    (hT : DifferentiableAt ℝ T (G x))
    (hU : DifferentiableAt ℝ U (G x))
    (hG : DifferentiableAt ℝ G x) (hd : (jacmat G x).det ≠ 0) :
    pair (Coord.pullback G g x) (T ∘ G) (U ∘ G) x =
      pair (g (G x)) T U (G x) := by
  unfold pair
  rw [cov_comp hT hG, cov_comp hU hG]
  exact bil_inv_pull _ hd _ _

lemma pair_comm {g : Mat 4 4} (hg : Lorentz g)
    (F G : V 4 → ℝ) (x) :
    pair g F G x = pair g G F x :=
  bil_comm hg.isSymm.inv ..

lemma bil_vec {g : Mat 4 4} (hg : Lorentz g)
    (F : V 4 → ℝ) (x v : V 4) :
    bil g (vec g F x) v = fderiv ℝ F x v :=
  (bil_raise_left hg.isSymm hg.det_ne _ _).trans (cov_dot ..)

def T (x : V 4) := x 1

def A (i : Fin 2) (x : V 4) := x i.succ.succ

lemma diffT (x v) : fderiv ℝ T x v = v 1 := by
  rw [show fderiv ℝ T x = _ from (hasFDerivAt_apply ..).fderiv]
  rfl

lemma diffA (i x v) : fderiv ℝ (A i) x v = v i.succ.succ := by
  rw [show fderiv ℝ (A i) x = _ from (hasFDerivAt_apply ..).fderiv]
  rfl

lemma diffYLoc (x v) :
    fderiv ℝ yLoc x v = Real.exp (x 1) * (v 0 + x 0 * v 1) := by
  have h := (((hasFDerivAt_apply (𝕜 := ℝ) 1 x).exp).mul (hasFDerivAt_apply 0 x)).fderiv
  change fderiv ℝ yLoc x = _ at h
  rw [h]
  simp
  ring

/-- Two optical functions and two labels constant along the rays of
the first function, satisfying also the nondegeneracy between the optical
functions. A scalar condition, natural under diffeomorphisms. -/
structure Gauge (g : Mat 4 4) (x : V 4)
    (u v : V 4 → ℝ) (a : Fin 2 → V 4 → ℝ) : Prop where
  tt : pair g u u x = 0
  rr : pair g v v x = 0
  rt : 0 < pair g v u x
  at_ (i : Fin 2) : pair g (a i) u x = 0

lemma null_pair {g : Mat 4 4} (h : Shape g (x 0)) :
    Gauge g x T yLoc A := by
  have hL := h.lorentz
  have hT (F : V 4 → ℝ) :
      f g * pair g F T x = fderiv ℝ F x (Pi.single 0 1) := by
    rw [pair_comm hL, pair_vec, diffT, ← h.bil_Y, hL.bil_comm, bil_vec hL]
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left h.f_pos.ne'
    simpa [diffT] using hT T
  · apply (mul_eq_zero.mp ?_).resolve_left h.f_pos.ne'
    rw [pair_vec, diffYLoc, mul_left_comm, ← h.bil_nvec, hL.bil_comm, bil_vec hL, diffYLoc]
    simp [nvec_zero, nvec_one]
  · apply pos_of_mul_pos_right _ h.f_pos.le
    rw [hT, diffYLoc]
    simpa using Real.exp_pos (x 1)
  · intro i
    apply (mul_eq_zero.mp ?_).resolve_left h.f_pos.ne'
    simpa [diffA] using hT (A i)

lemma shape_of_null {g : Mat 4 4} (hL : Lorentz g) (h : Gauge g x T yLoc A) :
    Shape g (x 0) := by
  let a := (pair g yLoc T x)⁻¹
  have ha : 0 < a := inv_pos.mpr h.rt
  let F := a * Real.exp (x 1)
  have hF : 0 < F := mul_pos ha (Real.exp_pos _)
  have ha' : a * pair g yLoc T x = 1 := inv_mul_cancel₀ h.rt.ne'
  have ht := h.tt
  rw [pair_vec, diffT] at ht
  have he : F • vec g T x = Pi.single 0 1 := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [pair_vec, diffYLoc, ht, mul_zero, add_zero, ← mul_assoc] at ha'
      simpa using ha'
    · simpa using mul_eq_zero_of_right F ht
    · have hk := h.at_ k
      rw [pair_vec, diffA] at hk
      simp [hk]
  let v := a • vec g yLoc x
  have hv1 : v 1 = 1 := by
    rw [pair_comm hL, pair_vec, diffT] at ha'
    exact ha'
  have hv0 : v 0 = -x 0 := by
    have hz : fderiv ℝ yLoc x v = 0 := by
      rw [show v = a • _ from rfl, map_smul, ← pair_vec, h.rr, smul_zero]
    rw [diffYLoc, hv1, mul_one, mul_eq_zero, add_eq_zero_iff_eq_neg] at hz
    exact hz.resolve_left (Real.exp_ne_zero _)
  have hv : nvec (x 0) (sp (sp v)) = v := by
    rw [nvec, ← hv0, ← hv1]
    exact (congrArg (tx (v 0)) (tx_sp (sp v))).trans (tx_sp v)
  refine (shape_of_pair (b := sp (sp v)) hL hF (fun w => ?_) (fun w => ?_)).1
  · rw [← he, bil_smul_left, bil_vec hL, diffT]
  · rw [hv, show v = a • _ from rfl, bil_smul_left, bil_vec hL, diffYLoc, ← mul_assoc]

variable {k : ℕ∞ω} {m : Mat 4 4} {g : V 4 → Mat 4 4}
variable {u v u' v' : V 4 → ℝ} {a a' : Fin 2 → V 4 → ℝ}

lemma cov_congr (hu : u =ᶠ[𝓝 x] u') : cov u x = cov u' x := funext fun _ => hu.pd_eq

lemma pair_congr (m : Mat 4 4) (hu : u =ᶠ[𝓝 x] u') (hv : v =ᶠ[𝓝 x] v') :
    pair m u v x = pair m u' v' x := by
  rw [pair, pair, cov_congr hu, cov_congr hv]

lemma pair_smul (m) (c : ℝ) (u v) (x) : pair (c • m) u v x = c⁻¹ * pair m u v x := by
  rw [pair, pair, mat_inv_real_smul, smul_bil]

lemma Gauge.congr (h : Gauge m x u v a)
    (hu : u =ᶠ[𝓝 x] u') (hv : v =ᶠ[𝓝 x] v') (ha : ∀ i, a i =ᶠ[𝓝 x] a' i) :
    Gauge m x u' v' a' := by
  constructor
  · rw [← pair_congr m hu hu, h.tt]
  · rw [← pair_congr m hv hv, h.rr]
  · rw [← pair_congr m hv hu]
    exact h.rt
  · intro i
    rw [← pair_congr m (ha i) hu, h.at_]

lemma Gauge.smul (h : Gauge m x u v a) {c : ℝ} (hc : 0 < c) :
    Gauge (c • m) x u v a := by
  constructor
  · rw [pair_smul, h.tt, mul_zero]
  · rw [pair_smul, h.rr, mul_zero]
  · rw [pair_smul]
    exact mul_pos (inv_pos.mpr hc) h.rt
  · intro i
    rw [pair_smul, h.at_, mul_zero]

lemma Gauge.pull {F : V 4 → V 4} (h : Gauge (g (F x)) (F x) u v a)
    (hu : DifferentiableAt ℝ u (F x)) (hv : DifferentiableAt ℝ v (F x))
    (ha : ∀ i, DifferentiableAt ℝ (a i) (F x)) (hF : DifferentiableAt ℝ F x)
    (hd : (jacmat F x).det ≠ 0) :
    Gauge (Coord.pullback F g x) x (u ∘ F) (v ∘ F) (fun i => a i ∘ F) := by
  constructor
  · rw [pair_pull _ hu hu hF hd, h.tt]
  · rw [pair_pull _ hv hv hF hd, h.rr]
  · rw [pair_pull _ hv hu hF hd]
    exact h.rt
  · intro i
    rw [pair_pull _ (ha i) hu hF hd, h.at_]

lemma cd_cov (hu : ContDiffAt ℝ (k+1) u x) : ContDiffAt ℝ k (cov u) x :=
  contDiffAt_pi.mpr fun i => hu.pd i le_rfl

lemma cd_vec (hg : ContDiffAt ℝ k g x) (hd : (g x).det ≠ 0)
    (hu : ContDiffAt ℝ (k+1) u x) :
    ContDiffAt ℝ k (fun y => vec (g y) u y) x :=
  (hg.matrix_inv hd).matrix_mulVec (cd_cov hu)

lemma cont_pair (hg : ContDiffAt ℝ 0 g x) (hd : (g x).det ≠ 0)
    (hu : ContDiffAt ℝ 1 u x) (hv : ContDiffAt ℝ 1 v x) :
    ContinuousAt (fun y => pair (g y) u v y) x :=
  (cd_cov (k := 0) hu).continuousAt.dotProduct (cd_vec hg hd hv).continuousAt

lemma vec_transverse (hs : Sliced m) (hu : pair m u u x = 0) (hp : 0 < pair m v u x) :
    vec m u x 0 ≠ 0 := by
  intro hz
  have h : bil m (vec m u x) (vec m u x) = 0 := by
    rw [bil_vec hs.toLorentz, ← pair_vec, hu]
  rw [pair_vec, hs.spacelikeTime _ h.le hz, map_zero] at hp
  exact hp.false

def Y (x : V 4) := x 0

lemma cov_Y (x : V 4) : cov Y x = Pi.single 0 1 := by
  ext i
  change pd i (fun y : V 4 => id y 0) x = _
  rw [pd_apply differentiableAt_id, pd_id]
  simp [Pi.single_apply, eq_comm]

lemma pd_Y_ne (x : V 4) : pd 0 Y x ≠ 0 := by
  change cov Y x 0 ≠ 0
  simp [cov_Y]

lemma lower_germ_Y {P : V 4 → Prop}
    (h : ∀ᶠ y in 𝓝 x, y 0 < x 0 → P y) :
    ∀ᶠ y in 𝓝 x, y 0 < x 0 → ∀ᶠ z in 𝓝 y, P z :=
  lower_germ (Eventually.of_forall fun _ => (continuous_apply 0).continuousAt) h

/-- Optical extension input, in coordinates adapted to the cut. -/
public class Optical : Prop where
  extend {g : V 4 → Mat 4 4} {x : V 4} {u : V 4 → ℝ}
      (hg : ContDiffAt ℝ 20 g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
      (hu : ContDiffAt ℝ 20 u x) (hgrad : cov u x ≠ 0)
      (ho : ∀ᶠ y in 𝓝 x, y 0 < x 0 → pair (g y) u u y = 0) :
      ∃ u', ContDiffAt ℝ 19 u' x ∧
        ∀ᶠ y in 𝓝 x, pair (g y) u' u' y = 0 ∧ (y 0 < x 0 → u' y = u y)

/-- Vacuum redevelopment input, in coordinates adapted to the cut. -/
public class RedevAPI : Prop where
  redevelop {g : V 4 → Mat 4 4} {x : V 4} (hg : ContDiffAt ℝ 50 g x)
      (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
      (hr : ∀ᶠ y in 𝓝 x, y 0 < x 0 → Coord.ricci g y = 0) :
      ∃ g', ContDiffAt ℝ 20 g' x ∧ ∀ᶠ y in 𝓝 x, Sliced (g' y) ∧
        Coord.ricci g' y = 0 ∧ (y 0 ≤ x 0 → g' y = g y)

/-- Restore gauge functions through the cut: extend both optical
functions, then extend each label by transport. -/
lemma gauge_extension [Optical]
    (hg : ContDiffAt ℝ 20 g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hu : ContDiffAt ℝ 20 u x) (hv : ContDiffAt ℝ 20 v x)
    (ha : ∀ i, ContDiffAt ℝ 20 (a i) x)
    (hold : ∀ᶠ y in 𝓝 x, y 0 ≤ x 0 → Gauge (g y) y u v a) :
    ∃ u' v' a', ContDiffAt ℝ 18 u' x ∧ ContDiffAt ℝ 18 v' x ∧
      (∀ i, ContDiffAt ℝ 18 (a' i) x) ∧
      ∀ᶠ y in 𝓝 x, Gauge (g y) y u' v' a' ∧
        (y 0 < x 0 → u' y = u y ∧ v' y = v y ∧ ∀ i, a' i y = a i y) := by
  have hsl := hs.self_of_nhds
  have hd := hsl.det_ne
  have hp := (hold.self_of_nhds le_rfl).rt
  have hnu : cov u x ≠ 0 := by intro h; simp [pair, bil, h] at hp
  have hnv : cov v x ≠ 0 := by intro h; simp [pair, bil, h] at hp
  obtain ⟨u', hu', heu⟩ := Optical.extend hg hs hu hnu (hold.mono fun _ h hy => (h hy.le).tt)
  obtain ⟨v', hv', hev⟩ := Optical.extend hg hs hv hnv (hold.mono fun _ h hy => (h hy.le).rr)
  have heu' := lower_germ_Y (heu.mono fun _ h => h.2)
  have hev' := lower_germ_Y (hev.mono fun _ h => h.2)
  have hg0 := hg.of_le (show (0 : ℕ∞ω) ≤ 20 by decide)
  have hc := cont_pair hg0 hd (hv.of_le (by decide)) (hu.of_le (by decide))
  have hc' := cont_pair hg0 hd (hv'.of_le (by decide)) (hu'.of_le (by decide))
  have hp' : 0 < pair (g x) v' u' x := by
    refine hp.trans_eq (lower_eq (pd_Y_ne x) hc' hc ?_).symm
    filter_upwards [hev', heu'] with y hv hu hy
    exact pair_congr _ (hv hy) (hu hy)
  have hz := vec_transverse hsl heu.self_of_nhds.1 hp'
  have hw : ContDiffAt ℝ 18 (fun y => vec (g y) u' y) x :=
    cd_vec (hg.of_le (by decide)) hd hu'
  have ht (i) : ∀ᶠ y in 𝓝 x, y 0 < x 0 → fderiv ℝ (a i) y (vec (g y) u' y) = 0 := by
    filter_upwards [hold, heu'] with y h hu hy
    rw [← pair_vec]
    exact (pair_congr _ EventuallyEq.rfl (hu hy)).trans ((h hy.le).at_ _)
  choose a' hd' he' ht' using fun i =>
    transport_ext (k := 18) (by decide) hw hz ((ha i).of_le (by decide)) (ht i)
  refine ⟨u', v', a', hu'.of_le (by decide), hv'.of_le (by decide), hd', ?_⟩
  filter_upwards [heu, hev, hc'.eventually (lt_mem_nhds hp'),
    eventually_all.mpr he', eventually_all.mpr ht'] with y hu hv hp he ht
  exact ⟨⟨hu.1, hv.1, hp, fun i => (pair_vec ..).trans (ht i)⟩,
     fun hy => ⟨hu.2 hy, hv.2 hy, fun i => he i hy⟩⟩

/-- The coordinates yield a valid set of gauge functions. -/
def Adapted (m : Mat 4 4) (D : V 4 → V 4) (y : V 4) :=
  Gauge m y (T ∘ D) (yLoc ∘ D) (fun i => A i ∘ D)

lemma cdT : ContDiff ℝ k T := contDiff_apply ..
lemma cdA (i) : ContDiff ℝ k (A i) := contDiff_apply ..
lemma cdYLoc : ContDiff ℝ k yLoc :=
  (contDiff_apply ..).exp.mul (contDiff_apply ..)

variable {D : V 4 → V 4}

lemma adapt_extension [Optical]
    (hg : ContDiffAt ℝ 20 g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hD : ContDiffAt ℝ 20 D x)
    (hold : ∀ᶠ y in 𝓝 x, y 0 ≤ x 0 → Adapted (g y) D y) :
    ∃ D', ContDiffAt ℝ 18 D' x ∧ ∀ᶠ y in 𝓝 x, Adapted (g y) D' y ∧
      (y 0 < x 0 → D' y = D y) := by
  obtain ⟨u, v, a, hu, hv, ha, h⟩ := gauge_extension hg hs
    (cdT.contDiffAt.comp x hD) (cdYLoc.contDiffAt.comp x hD)
    (fun i => (cdA i).contDiffAt.comp x hD) hold
  let D' y := tx (Real.exp (-u y) * v y) (tx (u y) (fun i => a i y))
  have hd : ContDiffAt ℝ 18 D' x := (hu.neg.exp.mul hv).tx (hu.tx (contDiffAt_pi.mpr ha))
  have hv' : yLoc ∘ D' = v := by
    funext y
    change Real.exp (u y) * (Real.exp (-u y) * v y) = _
    rw [Real.exp_neg, mul_inv_cancel_left₀ (Real.exp_ne_zero _)]
  have ha' : (fun i => A i ∘ D') = a := by
    funext i y
    simp [A, D']
  refine ⟨D', hd, ?_⟩
  filter_upwards [h] with y hy
  refine ⟨?_, fun hl => ?_⟩
  · rw [Adapted, hv', ha']
    exact hy.1
  · obtain ⟨htu, hrv, he⟩ := hy.2 hl
    have ha'' : (fun i => a i y) = sp (sp (D y)) := funext he
    dsimp only [D']
    rw [ha'', htu, hrv, Function.comp_apply, Function.comp_apply]
    have ht : tx (T (D y)) (sp (sp (D y))) = sp (D y) := tx_sp (sp (D y))
    rw [ht, Real.exp_neg, yLoc, T, inv_mul_cancel_left₀ (Real.exp_ne_zero _), tx_sp]

lemma adapted_pull (h : Gauge (g (D x)) (D x) T yLoc A)
    (hD : DifferentiableAt ℝ D x) (hd : (jacmat D x).det ≠ 0) :
    Adapted (Coord.pullback D g x) D x :=
  h.pull (cdT.differentiable one_ne_zero _) (cdYLoc.differentiable one_ne_zero _)
    (fun i => (cdA i).differentiable one_ne_zero _) hD hd

lemma gauge_pull_inverse {c : V 4 → V 4} (h : Adapted (g (c x)) D (c x))
    (hD : DifferentiableAt ℝ D (c x)) (hc : DifferentiableAt ℝ c x)
    (hd : (jacmat c x).det ≠ 0) (he : D ∘ c =ᶠ[𝓝 x] id) :
    Gauge (Coord.pullback c g x) x T yLoc A := by
  unfold Adapted at h
  have hp := h.pull ((cdT.differentiable one_ne_zero _).comp _ hD)
    ((cdYLoc.differentiable one_ne_zero _).comp _ hD)
    (fun i => ((cdA i).differentiable one_ne_zero _).comp _ hD) hc hd
  exact hp.congr (he.fun_comp T) (he.fun_comp yLoc) (fun i => he.fun_comp (A i))

structure Sound (g : V 4 → Mat 4 4) (x : V 4) : Prop where
  lor : Lorentz (g x)
  vac : Coord.ricci g x = 0
  gauge : Gauge (g x) x T yLoc A

lemma ricci_pull_zero [CurvatureAPI] {c : V 4 → V 4}
    (hg : ContDiffAt ℝ 2 g (c x)) (hl : ∀ᶠ y in 𝓝 (c x), Lorentz (g y))
    (hv : Coord.ricci g (c x) = 0) (hc : ContDiffAt ℝ 3 c x)
    (hd : (jacmat c x).det ≠ 0) :
    Coord.ricci (Coord.pullback c g) x = 0 := by
  have hm : Coord.IsMetricAt 2 g (c x) :=
    ⟨hg, hl.mono fun _ h => h.isSymm, hl.self_of_nhds.det_ne⟩
  rw [hm.ricci_pullback hc hd, Coord.pullback, hv]
  simp [pull]

variable {H : V 4 → ℝ}

/-- Preparation: in coordinates adapted to the cut, extend the vacuum metric
and then extend the gauge. -/
lemma extend_after_cut [CurvatureAPI] [Optical] [RedevAPI]
    (hg : ContDiffAt ℝ 50 g x) (hl : ∀ᶠ z in 𝓝 x, Lorentz (g z))
    (ha : ∀ᶠ z in 𝓝 x, Gauge (g z) z T yLoc A)
    (hH : ContDiffAt ℝ ∞ H x)
    (hdH : pd 0 H x ≠ 0) (ht : pair (g x) H H x < 0)
    (hr : ∀ᶠ z in 𝓝 x, H z < H x → Coord.ricci g z = 0) :
    ∃ D D' g', ContDiffAt ℝ 51 D (cut H x) ∧
      (D ∘ cut H =ᶠ[𝓝 x] id) ∧ (jacmat D (cut H x)).det ≠ 0 ∧
      ContDiffAt ℝ 18 D' (cut H x) ∧
      ContDiffAt ℝ 20 g' (cut H x) ∧
      ∀ᶠ y in 𝓝 (cut H x), Lorentz (g' y) ∧ Coord.ricci g' y = 0 ∧
        Adapted (g' y) D' y ∧
        (y 0 < H x → g' y = Coord.pullback D g y ∧ D' y = D y) := by
  let b := cut H x
  have hc : ContDiffAt ℝ 51 (cut H) x :=
    (hH.of_le (by decide)).tx contDiff_sp.contDiffAt
  obtain ⟨D, hD, he, hi, hd⟩ := coord_inverse (by decide) hc
    (cut_inj (hH.differentiableAt (by decide)) hdH)
  have hb : D b = x := he.self_of_nhds
  have hm : Tendsto D (𝓝 b) (𝓝 x) := hb ▸ (show Tendsto D (𝓝 b) (𝓝 (D b)) from hD.continuousAt)
  have hd0 : (jacmat D b).det ≠ 0 := hd.self_of_nhds
  have hy : H ∘ D =ᶠ[𝓝 b] Y := hi.mono fun _ h => congrFun h 0
  let g₀ := Coord.pullback D g
  have hg0 : ContDiffAt ℝ 50 g₀ b :=
    Coord.contDiffAt_pullback (by rwa [hb]) hD
  have hl0 : ∀ᶠ y in 𝓝 b, Lorentz (g₀ y) :=
    ((hm.eventually hl).and hd).mono fun _ h => h.1.pull h.2
  have hs : Sliced (g₀ b) := by
    have hdH' : DifferentiableAt ℝ H (D b) := hb.symm ▸ hH.differentiableAt (by decide)
    have hn : pair (g₀ b) Y Y b < 0 := by
      rw [← pair_congr _ hy hy, pair_pull _ hdH' hdH' (hD.differentiableAt (by decide)) hd0, hb]
      exact ht
    refine ⟨hl0.self_of_nhds, ?_⟩
    simpa [pair, cov_Y, bil] using hn
  have hs0 : ∀ᶠ y in 𝓝 b, Sliced (g₀ y) := by
    filter_upwards [hg0.continuousAt.eventually hs.eventually_symm, hl0] with y hy hl
    exact hy hl.isSymm
  have hcD := hD.eventually (by decide)
  have hr0 : ∀ᶠ y in 𝓝 b, y 0 < b 0 → Coord.ricci g₀ y = 0 := by
    filter_upwards [hm.eventually (hg.eventually (by decide)), hm.eventually hl.eventually_nhds,
      hm.eventually hr, hcD, hd, hy] with y hg hl hr hD hd hy hlt
    have heq : H (D y) = y 0 := hy
    exact ricci_pull_zero (hg.of_le (by decide)) hl (hr (heq.trans_lt hlt))
      (hD.of_le (by decide)) hd
  obtain ⟨g', hg', h'⟩ := RedevAPI.redevelop hg0 hs0 hr0
  have ha' : ∀ᶠ y in 𝓝 b, y 0 ≤ b 0 → Adapted (g' y) D y := by
    filter_upwards [h', hm.eventually ha, hcD, hd] with y hy ha hD hd hle
    rw [hy.2.2 hle]
    exact adapted_pull ha (hD.differentiableAt (by decide)) hd
  obtain ⟨D', hD', h''⟩ := adapt_extension hg' (h'.mono fun _ h => h.1) (hD.of_le (by decide)) ha'
  refine ⟨D, D', g', hD, he, hd0, hD', hg', ?_⟩
  filter_upwards [h', h''] with y hy hy'
  exact ⟨hy.1.toLorentz, hy.2.1, hy'.1, fun h => ⟨hy.2.2 h.le, hy'.2 h⟩⟩

/-- Return to the DN chart using the extended labels. The resulting metric
is vacuum and gauge-adapted. -/
lemma redevelop_gauge [CurvatureAPI] [Optical] [RedevAPI]
    (hg : ContDiffAt ℝ 50 g x) (hl : ∀ᶠ z in 𝓝 x, Lorentz (g z))
    (ha : ∀ᶠ z in 𝓝 x, Gauge (g z) z T yLoc A)
    (hH : ContDiffAt ℝ ∞ H x)
    (hdH : pd 0 H x ≠ 0) (ht : pair (g x) H H x < 0)
    (hr : ∀ᶠ z in 𝓝 x, H z < H x → Coord.ricci g z = 0) :
    ∃ g₂, ContDiffAt ℝ 17 g₂ x ∧
      ∀ᶠ z in 𝓝 x, Sound g₂ z ∧ (H z < H x → g₂ z = g z) := by
  let c := cut H
  let b := c x
  have hc : ContDiffAt ℝ 51 c x :=
    (hH.of_le (by decide)).tx contDiff_sp.contDiffAt
  have hm : Tendsto c (𝓝 x) (𝓝 b) := hc.continuousAt

  obtain ⟨D, D', g', hD, he, hd, hD', hg', hext⟩ := extend_after_cut hg hl ha hH hdH ht hr
  have he' : ∀ᶠ y in 𝓝 b, y 0 < b 0 → D' y = D y :=
    hext.mono fun _ h hy => (h.2.2.2 hy).2
  have hb : D' b = x :=
    (lower_eq (pd_Y_ne b) hD'.continuousAt hD.continuousAt he').trans he.self_of_nhds
  have hinj (v : V 4) (hv : fderiv ℝ D' b v = 0) : v = 0 := by
    have hfd : fderiv ℝ D' b = fderiv ℝ D b :=
      lower_eq (pd_Y_ne b)
        (hD'.fderiv_right (show (0 : ℕ∞ω)+1 ≤ 18 by decide)).continuousAt
        (hD.fderiv_right (show (0 : ℕ∞ω)+1 ≤ 51 by decide)).continuousAt
        ((lower_germ_Y he').mono fun y h hy =>
          (show D' =ᶠ[𝓝 y] D from h hy).fderiv_eq)
    apply mulVec_injective_iff_det_ne.mpr hd
    change jacmat D b *ᵥ v = jacmat D b *ᵥ 0
    rw [mulVec_zero, jacmat_mulVec, ← hfd, hv]
  replace hD' : ContDiffAt ℝ 18 D' b := hD'
  obtain ⟨c', hc', hi, hi', hd'⟩ := coord_inverse (by decide) hD' hinj
  rw [hb] at hc' hi' hd'
  have hb' : c' x = b := (congrArg c' hb.symm).trans hi.self_of_nhds
  have hm' : Tendsto c' (𝓝 x) (𝓝 b) := by rw [← hb']; exact hc'.continuousAt

  let g₂ := Coord.pullback c' g'
  have hc₂ : ContDiffAt ℝ 17 g₂ x :=
    Coord.contDiffAt_pullback (by rw [hb']; exact hg'.of_le (by decide)) hc'
  refine ⟨g₂, hc₂, Eventually.and ?_ ?_⟩
  · have hl' : ∀ᶠ y in 𝓝 b, Lorentz (g' y) := hext.mono fun _ h => h.1
    filter_upwards [hd', hc'.eventually (by decide), hi'.eventually_nhds, hm'.eventually hext,
      hm'.eventually (hg'.eventually (by decide)), hm'.eventually hl'.eventually_nhds,
      hm'.eventually (hD'.eventually (by decide))] with z hd hc hi he hg hl hD
    exact ⟨he.1.pull hd,
      ricci_pull_zero (hg.of_le (by decide)) hl he.2.1 (hc.of_le (by decide)) hd,
      gauge_pull_inverse he.2.2.1 (hD.differentiableAt (by decide))
        (hc.differentiableAt (by decide)) hd hi⟩
  · have eq : ∀ᶠ z in 𝓝 x, H z < H x → c' z = c z := by
      filter_upwards [he, hm.eventually hi, hm.eventually he'] with z he hi he' hz
      exact (congrArg c' ((he' hz).trans he).symm).trans hi
    have hcont : ∀ᶠ z in 𝓝 x, ContinuousAt H z :=
      ((hH.of_le (show (0 : ℕ∞ω) ≤ ∞ by decide)).eventually (by decide)).mono
        fun _ h => h.continuousAt
    filter_upwards [lower_germ hcont eq, hm.eventually hext, hm.eventually (hD.eventually (by decide)),
      hc.eventually (by decide), he.eventually_nhds] with z heq hext hD hc he hz
    have e₁ : c' =ᶠ[𝓝 z] c := heq hz
    have e₂ : D ∘ c =ᶠ[𝓝 z] id := he
    calc
      g₂ z = Coord.pullback c g' z := (Coord.pullback_congr e₁ g').self_of_nhds
      _ = Coord.pullback c (Coord.pullback D g) z :=
        congrArg (fun m => pull m (jacmat c z)) (hext.2.2.2 hz).1
      _ = Coord.pullback (D ∘ c) g z :=
        (Coord.pullback_comp (hD.differentiableAt (by decide)) (hc.differentiableAt (by decide)) g).symm
      _ = Coord.pullback id g z := (Coord.pullback_congr e₂ g).self_of_nhds
      _ = g z := congrFun (Coord.pullback_id g) z

/-- Redevelop through a spacelike cut, preserving DN coordinates. -/
public theorem redevelop_dn [CurvatureAPI] [Optical] [RedevAPI]
    {K : V 4 → Mat 4 4}
    (hx : 0 < x 0) (hk : ContDiffAt ℝ 50 K x)
    (hs : ∀ᶠ z in 𝓝 x, Shape (K z) (z 0))
    (hH : ContDiffAt ℝ ∞ H x)
    (hdH : pd 0 H x ≠ 0)
    (ht : bil (K x)⁻¹ (cov H x) (cov H x) < 0)
    (hr : ∀ᶠ z in 𝓝 x, H z < H x → Coord.ricci (physLoc K) z = 0) :
    ∃ K', ContDiffAt ℝ 17 K' x ∧
      ∀ᶠ z in 𝓝 x, Shape (K' z) (z 0) ∧
        Coord.ricci (physLoc K') z = 0 ∧ (H z < H x → K' z = K z) := by
  have hR : yLoc x ≠ 0 := (mul_pos (Real.exp_pos _) hx).ne'
  have hn := cdYLoc.contDiffAt (n := 50) (x := x)
  have he := hn.continuousAt.eventually_ne hR
  have hg : ContDiffAt ℝ 50 (physLoc K) x :=
    ((hn.inv hR).pow 2).smul hk
  have hl : ∀ᶠ z in 𝓝 x, Lorentz (physLoc K z) := by
    filter_upwards [hs, he] with z hs hz
    exact hs.lorentz.smul (sq_pos_of_ne_zero (inv_ne_zero hz))
  have ha : ∀ᶠ z in 𝓝 x, Gauge (physLoc K z) z T yLoc A := by
    filter_upwards [hs, he] with z hs hz
    exact (null_pair hs).smul (sq_pos_of_ne_zero (inv_ne_zero hz))
  have ht' : pair (physLoc K x) H H x < 0 := by
    rw [physLoc, pair_smul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (sq_pos_of_ne_zero (inv_ne_zero hR))) ht
  obtain ⟨g', hg', h⟩ := redevelop_gauge hg hl ha hH hdH ht' hr
  let K' z := yLoc z ^ 2 • g' z
  have hk' : ContDiffAt ℝ 17 K' x :=
    (cdYLoc.contDiffAt.pow 2).smul hg'
  have he' : physLoc K' =ᶠ[𝓝 x] g' := by
    filter_upwards [he] with z hz
    rw [physLoc, inv_pow]
    exact inv_smul_smul₀ (pow_ne_zero _ hz) _
  refine ⟨K', hk', ?_⟩
  filter_upwards [he, h, he'.eventually_nhds] with z hz hs he'
  have hp := sq_pos_of_ne_zero hz
  refine ⟨shape_of_null (hs.1.lor.smul hp) (hs.1.gauge.smul hp),
    (Coord.ricci_congr he').trans hs.1.vac, fun hlt => ?_⟩
  dsimp only [K']
  rw [hs.2 hlt, physLoc, inv_pow]
  exact smul_inv_smul₀ hp.ne' _

lemma temporal_formula (h : Shape m (x 0)) (H : V 4 → ℝ) :
    f m * bil m⁻¹ (cov H x) (cov H x) =
      2 * pd 0 H x * fderiv ℝ H x (nvec (x 0) (bsh m)) +
      f m * bil (σ m)⁻¹ (angGrad H x) (angGrad H x) := by
  let v := m⁻¹ *ᵥ cov H x
  have hv (w : V 4) : bil m w v = fderiv ℝ H x w :=
    (bil_raise_right h.lorentz.det_ne ..).trans (cov_dot ..)
  have ho : f m * v 1 = pd 0 H x := by rw [← h.bil_Y, hv, pd]
  have hi : f m * (v 0 + x 0 * v 1) = fderiv ℝ H x (nvec (x 0) (bsh m)) := by
    rw [← h.bil_nvec, hv]

  have he : σ m *ᵥ (sp (sp v) - v 1 • bsh m) = angGrad H x := by
    ext i
    have htest := hv (tx 0 (tx 0 (Pi.single i 1)))
    rw [h.bil_eq, form, tx_one, tx_zero, sp_tx, sp_tx, tx_single_succ, tx_single_succ] at htest
    simpa [angGrad, pd, bil_single_left] using htest
  have hs : sp (sp v) - v 1 • bsh m = (σ m)⁻¹ *ᵥ angGrad H x := by
    rw [← he, inv_mulVec_mulVec₀ h.posDef.det_ne]
  rw [← bil_raise h.isSymm h.lorentz.det_ne]
  change f m * bil m v v = _
  rw [h.bil_eq, form, hs, bil_raise h.posDef.isSymm h.posDef.det_ne, ← ho, ← hi]
  ring

public lemma scale_ball {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ∃ w ∈ Metric.closedBall (0 : E) 1, ‖v‖ • w = v := by
  by_cases h : v = 0
  · exact ⟨0, by simp, by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨‖v‖⁻¹ • v, ?_, smul_inv_smul₀ hn _⟩
  simp [norm_smul, hn]

variable {S : Set (Mat 4 4)}

lemma screen_bound (hs : IsCompact S) (hd : ∀ m ∈ S, (σ m).det ≠ 0) :
    ∃ C : ℝ, ∀ m ∈ S, ∀ v : V 2, f m * bil (σ m)⁻¹ v v ≤ C * ‖v‖ ^ 2 := by
  let F (p : Mat 4 4 × V 2) := f p.1 * bil (σ p.1)⁻¹ p.2 p.2
  have hc : ContinuousOn F (S ×ˢ Metric.closedBall 0 1) := by
    intro p hp
    have hi : ContinuousAt (fun p => σ p.1) p :=
      continuousAt_fst.matrix_submatrix _ _
    exact ((continuousAt_fst.matrix_elem 0 1).mul
      ((hi.matrix_inv (hd _ hp.1)).bil continuousAt_snd continuousAt_snd)).continuousWithinAt
  obtain ⟨C, hC⟩ := (hs.prod (isCompact_closedBall ..)).bddAbove_image hc
  refine ⟨C, fun m hm v => ?_⟩
  obtain ⟨w, hw, he⟩ := scale_ball v
  have h : f m * bil (σ m)⁻¹ w w ≤ C :=
    hC (mem_image_of_mem F (show (m,w) ∈ S ×ˢ Metric.closedBall 0 1 from ⟨hm,hw⟩))
  calc
    f m * bil (σ m)⁻¹ v v = f m * bil (σ m)⁻¹ (‖v‖ • w) (‖v‖ • w) := by rw [he]
    _ ≤ C * ‖v‖ ^ 2 := by
      rw [bil_smul_smul, mul_left_comm, mul_comm C]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma margin_ineq {r C y q a b c : ℝ} (hr : 0 ≤ r) (hc : C ≤ 2 * r^2)
    (hy : 0 < y) (hq : 0 ≤ q)
    (ha : r * √y * q < -y * a) (hb : r * √y * q < b)
    (hle : c ≤ C * q^2) :
    a < 0 ∧ 2 * a * b + c < 0 := by
  have hn : 0 ≤ r * √y * q := by positivity
  have ha' := hn.trans_lt ha
  have h : (r * √y * q)^2 < -y * a * b := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right ha.le hn).trans_lt
      (mul_lt_mul_of_pos_left hb ha')
  rw [mul_pow, mul_pow, Real.sq_sqrt hy.le] at h
  have h' : c ≤ 2 * r^2 * q^2 :=
    hle.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  constructor
  · by_contra! hn'
    exact ha'.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) hn')
  · apply (mul_lt_mul_iff_right₀ hy).mp
    linarith only [h, mul_le_mul_of_nonneg_left h' hy.le]

/-- For sufficiently large margin coefficient, the margin guarantees a
spacelike cut with the correct sign of the transverse derivative. -/
public theorem temporal_margin (hs : IsCompact S) (hd : ∀ m ∈ S, (σ m).det ≠ 0) :
    ∀ᶠ r : ℝ in atTop, ∀ m ∈ S, ∀ (z : V 4) (H : V 4 → ℝ), 0 < z 0 →
      Shape m (z 0) → CutMargin r m H z →
      pd 0 H z < 0 ∧ bil m⁻¹ (cov H z) (cov H z) < 0 := by
  obtain ⟨C, hC⟩ := screen_bound hs hd
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop (1 : ℝ)] with r hr hr' m hm z H hz hs h
  have hr'' : C ≤ 2 * r^2 := by nlinarith only [hr, hr']
  obtain ⟨h₁,h₂⟩ := margin_ineq (zero_le_one.trans hr') hr'' hz
    (norm_nonneg _) h.out h.inc (hC m hm _)
  rw [← temporal_formula hs] at h₂
  exact ⟨h₁, neg_of_mul_neg_right h₂ hs.f_pos.le⟩

end

/-! ## Rotation correction of a screen frame -/

@[expose] public section

variable {m : Mat 4 4} {e : Mat 2 2}

variable {k : ℕ∞ω}

theorem cd_sigma : ContDiff ℝ k σ :=
  contDiff_matrix.mpr fun i j =>
    contDiff_id.matrix_elem i.succ.succ j.succ.succ

/-- A canonical orthonormal frame. -/
def canonical (m : Mat 4 4) : Mat 2 2 :=
  (cholesky (σ m))ᵀ⁻¹

theorem cd_canonical (hm : (σ m).PosDef) : ContDiffAt ℝ k canonical m :=
  ((contDiffAt_cholesky hm).comp m cd_sigma.contDiffAt).matrix_transpose.matrix_inv
    (by change (cholesky (σ m))ᵀ.det ≠ 0
        rw [det_transpose]
        exact (isUnit_det_cholesky hm).ne_zero)

theorem ortho_canonical (hm : (σ m).PosDef) : Ortho m (canonical m) := by
  unfold Ortho
  have h := isUnit_det_cholesky hm
  rw [← cholesky_spec hm, canonical, transpose_nonsing_inv, transpose_transpose, ← mul_assoc,
      nonsing_inv_mul _ (by rwa [det_transpose]), one_mul, mul_nonsing_inv _ h]

/-- Identifying orthonormal frames for different metrics. -/
def adjust (p : Mat 4 4 × Mat 2 2 × Mat 4 4) : Mat 2 2 :=
  p.2.1 * (cholesky (σ p.1))ᵀ * canonical p.2.2

variable {m' : Mat 4 4}

theorem cd_adjust (hm : (σ m).PosDef) (hm' : (σ m').PosDef) (e : Mat 2 2) :
    ContDiffAt ℝ k adjust (m, e, m') := by
  have hx : ContDiffAt ℝ k (canonical ∘ fun y => y.2.2) (m, e, m') :=
    (cd_canonical hm').comp _ contDiffAt_snd.snd
  have hy : ContDiffAt ℝ k (cholesky ∘ (σ ∘ Prod.fst)) (m, e, m') :=
    (contDiffAt_cholesky hm).comp (f := σ ∘ Prod.fst) (m, e, m') (cd_sigma.contDiffAt.comp _ contDiffAt_fst)
  exact (contDiffAt_snd.fst.matrix_mul hy.matrix_transpose).matrix_mul hx

theorem adjust_self (hm : (σ m).PosDef) (e : Mat 2 2) : adjust (m, e, m) = e := by
  simp only [adjust, canonical]
  rw [mul_assoc, mul_nonsing_inv _ (by rw [det_transpose]; exact isUnit_det_cholesky hm), mul_one]

lemma ortho_mul {U : Mat 2 2} (h : Ortho m e) (hU : U * Uᵀ = 1) : Ortho m (U * e) := by
  unfold Ortho at *
  rw [transpose_mul, mul_assoc U, ← mul_assoc, mul_assoc U, h, mul_one, hU]

theorem ortho_adjust (hm : (σ m).PosDef) (hm' : (σ m').PosDef) (h : Ortho m e) :
    Ortho m' (adjust (m, e, m')) := by
  apply ortho_mul (U := e * (cholesky (σ m))ᵀ) (ortho_canonical hm')
  rw [transpose_mul, transpose_transpose, ← mul_assoc, mul_assoc e, cholesky_spec hm]
  exact h

section Rotation

def J : Mat 2 2 := !![0,-1;1,0]

def rot (θ : ℝ) : Mat 2 2 := Real.cos θ • (1 : Mat 2 2) + Real.sin θ • J

theorem rot_zero : rot 0 = 1 := by simp [rot]

theorem rot_mul_transpose (θ : ℝ) : rot θ * (rot θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, rot, J, one_apply] <;>
    linarith only [Real.sin_sq_add_cos_sq θ]

theorem cd_rot : ContDiff ℝ k rot :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma J_sq : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, J, one_apply]

lemma hasDerivAt_rot (θ : ℝ) : HasDerivAt rot (rot θ * J) θ := by
  have h : rot θ * J = -Real.sin θ • (1 : Mat 2 2) + Real.cos θ • J := by
    rw [rot, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, J_sq, smul_neg, neg_smul, add_comm]
  rw [h]
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

lemma pd_rot {θ : V 4 → ℝ} {z : V 4} (hθ : DifferentiableAt ℝ θ z) :
    pd 0 (rot ∘ θ) z = pd 0 θ z • (rot (θ z) * J) := by
  unfold pd
  rw [((hasDerivAt_rot (θ z)).hasFDerivAt.comp z hθ.hasFDerivAt).fderiv]
  rfl

def skew (A : Mat 2 2) : ℝ := (A 0 1 - A 1 0)/2

lemma skew_identity (A : Mat 2 2) :
    skew A • J = (-1/2 : ℝ) • (A - Aᵀ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, skew] <;> ring

lemma skew_aux (A B : Mat 2 2) (h : A + B + Aᵀ = 0) :
    skew A • J + A = (-1/2 : ℝ) • B := by
  rw [skew_identity]
  ext i j
  have h' := congrArg (fun M => M i j) h
  simp at h' ⊢
  linarith only [h']

end Rotation

def spinFn (p : Mat 4 4 × Mat 2 2 × Mat 2 2) :=
  skew (p.2.2 * σ p.1 * p.2.1ᵀ)

/-- The skew part of `E_Y σ Eᵀ`. For orthonormal `E`, the frame
is parallel iff this is zero (`spin_identity`). We can make it zero by
rotating (`parallel_rot`). -/
def spin (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) :=
  spinFn (K z, E z, pd 0 E z)

theorem cd_spinFn : ContDiff ℝ k spinFn :=
  have hs : ContDiff ℝ k skew :=
    ((contDiff_id.matrix_elem 0 1).sub (contDiff_id.matrix_elem 1 0)).div_const _
  hs.comp ((contDiff_snd.snd.matrix_mul (cd_sigma.comp contDiff_fst)).matrix_mul
    contDiff_snd.fst.matrix_transpose)

variable {K K' : V 4 → Mat 4 4} {E E' : V 4 → Mat 2 2} {z : V 4}

theorem spin_congr (hk : K z = K' z) (he : E =ᶠ[𝓝 z] E') :
    spin K E z = spin K' E' z := by
  rw [spin, spin, hk, he.self_of_nhds, he.pd_eq]

theorem cd_spin (hk : ContDiffAt ℝ k K z) (he : ContDiffAt ℝ (k+1) E z) :
    ContDiffAt ℝ k (spin K E) z :=
  cd_spinFn.contDiffAt.comp z (hk.prodMk
    ((he.of_le (le_self_add ..)).prodMk (he.pd _ le_rfl)))

lemma spin_identity (hk : DifferentiableAt ℝ K z) (he : DifferentiableAt ℝ E z)
    (ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w)) :
    spin K E z • J * E z + pd 0 E z =
      (-1/2 : ℝ) • (E z * pd 0 (σ ∘ K) z * (σ (K z))⁻¹) := by
  let s := σ ∘ K
  have ds : DifferentiableAt ℝ s z := (cd_sigma.differentiable one_ne_zero _).comp z hk
  have hoo := ho.self_of_nhds
  have hs : (s z)ᵀ = s z := by
    change (σ (K z))ᵀ = _
    change _ = σ (K z)
    rw [hoo.sigma, transpose_nonsing_inv, transpose_mul, transpose_transpose]
  replace ho : (fun w => E w * s w * (E w)ᵀ) =ᶠ[𝓝 z] fun _ => 1 := ho
  have h := ho.pd_eq (i := 0)
  rw [pd_const, pd_matrix_mul (he.matrix_mul ds) he.matrix_transpose, pd_matrix_transpose he,
      pd_matrix_mul he ds, add_mul] at h
  have h' : spin K E z • J + pd 0 E z * s z * (E z)ᵀ =
      (-1/2 : ℝ) • (E z * pd 0 s z * (E z)ᵀ) :=
    skew_aux (pd 0 E z * s z * (E z)ᵀ) _ (by
      rw [transpose_mul, transpose_mul, transpose_transpose, hs, ← mul_assoc (E z)]
      exact h)
  have h'' : s z * ((E z)ᵀ * E z) = 1 := mul_eq_one_comm.mp hoo.mul_one
  have hh := congrArg (· * E z) h'
  rw [add_mul, smul_mul_assoc (-1/2 : ℝ), mul_assoc (pd 0 E z * s z), mul_assoc (pd 0 E z), h'',
      mul_one, mul_assoc (E z * pd 0 s z)] at hh
  rw [hoo.inv_sigma]
  exact hh

theorem spin_zero (hk : DifferentiableAt ℝ K z) (he : DifferentiableAt ℝ E z)
    (ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w)) (hp : Parallel K E z) :
    spin K E z = 0 := by
  have h := spin_identity hk he ho
  rw [← hp, add_eq_right] at h
  have hoo : E z * (σ (K z) * (E z)ᵀ) = 1 := by rw [← mul_assoc]; exact ho.self_of_nhds
  have h' := congrArg (· * (σ (K z) * (E z)ᵀ)) h
  rw [mul_assoc, hoo, mul_one, zero_mul] at h'
  simpa [J] using congrArg (fun M => M 1 0) h'

lemma parallel_rot {θ : V 4 → ℝ} (hk : DifferentiableAt ℝ K z)
    (he : DifferentiableAt ℝ E z) (ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w))
    (dθ : DifferentiableAt ℝ θ z) (hθ : pd 0 θ z = spin K E z) :
    Parallel K (fun w => rot (θ w) * E w) z := by
  have dr : DifferentiableAt ℝ (rot ∘ θ) z := (cd_rot.differentiable one_ne_zero _).comp z dθ
  change Parallel K (fun w => (rot ∘ θ) w * E w) z
  unfold Parallel
  rw [pd_matrix_mul dr he, pd_rot dθ, hθ, Function.comp_apply, ← mul_smul_comm, mul_assoc,
      ← mul_add, spin_identity hk he ho, mul_smul_comm]
  simp only [Function.comp_apply, mul_assoc]

section Integral

open MeasureTheory

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def segmentArg (a : ℝ) (z : V 4) (s : ℝ) : V 4 :=
  tx (a + (z 0 - a)*s) (sp z)

/-- Average on a Y segment. -/
def avgY (a : ℝ) (u : V 4 → F) (z : V 4) :=
  ∫ s in Icc (0 : ℝ) 1, u (segmentArg a z s)

def integralY (a : ℝ) (u : V 4 → F) (z : V 4) :=
  (z 0 - a) • avgY a u z

theorem integralY_eq (a : ℝ) (u : V 4 → F) (z : V 4) :
    integralY a u z = ∫ y in a..z 0, u (tx y (sp z)) := by
  have h := intervalIntegral.smul_integral_comp_add_mul
    (a := 0) (b := 1) (fun y => u (tx y (sp z))) (z 0 - a) a
  rw [mul_zero, add_zero, mul_one, add_sub_cancel, intervalIntegral.integral_of_le zero_le_one] at h
  rw [integralY, avgY, integral_Icc_eq_integral_Ioc]
  exact h

theorem integralY_congr {a : ℝ} {u v : V 4 → F}
    (h : ∀ y ∈ uIcc a (z 0), u (tx y (sp z)) = v (tx y (sp z))) :
    integralY a u z = integralY a v z := by
  rw [integralY_eq, integralY_eq]
  exact intervalIntegral.integral_congr fun y => h y

theorem cd_segmentArg (a : ℝ) :
    ContDiff ℝ k (fun p : V 4 × ℝ => segmentArg a p.1 p.2) :=
  (contDiff_const.add
    ((((contDiff_apply ..).comp contDiff_fst).sub contDiff_const).mul contDiff_snd)).tx
      (contDiff_sp.comp contDiff_fst)

variable {a : ℝ} {u : V 4 → F}

theorem seg_mem (a b : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) :
    a + (b - a)*s ∈ uIcc a b := by
  rcases hs with ⟨hs,hs'⟩
  rcases le_total a b with h|h
  · rw [uIcc_of_le h]
    constructor <;> nlinarith
  · rw [uIcc_of_ge h]
    constructor <;> nlinarith

lemma cd_avg_integrand
    (hu : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ k u (tx y (sp z))) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ k (fun p : V 4 × ℝ => u (segmentArg a p.1 p.2)) (z, s) := by
  intro s hs
  change ContDiffAt ℝ k (u ∘ fun p => segmentArg a p.1 p.2) (z, s)
  apply ContDiffAt.comp _ _ (cd_segmentArg a).contDiffAt
  exact hu _ (seg_mem a (z 0) hs)

theorem cd_avgY (hk : k ≠ ω) (hu : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ k u (tx y (sp z))) :
    ContDiffAt ℝ k (avgY a u) z :=
  contDiffAt_setIntegral_compact isCompact_Icc (cd_avg_integrand hu) hk

theorem cd_integralY (hk : k ≠ ω)
    (hu : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ k u (tx y (sp z))) :
    ContDiffAt ℝ k (integralY a u) z :=
  ((contDiff_apply ..).contDiffAt.sub contDiffAt_const).smul (cd_avgY hk hu)

variable [CompleteSpace F]

theorem integralY_pd (hu : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ 1 u (tx y (sp z))) :
    integralY a (pd 0 u) z = u z - u (tx a (sp z)) := by
  have hc : ContinuousOn (fun y => pd 0 u (tx y (sp z))) (uIcc a (z 0)) := fun y hy =>
    (((hu y hy).pd 0 (m := 0) (by simp)).continuousAt.comp (f := fun y => tx y (sp z))
      (continuousAt_id.tx continuousAt_const)).continuousWithinAt
  rw [integralY_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hasDerivAt_tx_left ((hu y hy).differentiableAt one_ne_zero))
    hc.intervalIntegrable, tx_sp]

theorem pd_integralY (hu : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ 1 u (tx y (sp z))) :
    pd 0 (integralY a u) z = u z := by
  let v := fun y => u (tx y (sp z))
  have hv : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ 1 v y := fun y hy =>
    (hu y hy).comp y (contDiffAt_id.tx contDiffAt_const)
  have hc : ContinuousOn v (uIcc a (z 0)) := fun y hy => (hv y hy).continuousAt.continuousWithinAt
  have hd := hv (z 0) right_mem_uIcc
  obtain ⟨s, hs, ho, hz⟩ := mem_nhds_iff.mp (hd.eventually (by decide))
  have hm : StronglyMeasurableAtFilter v (𝓝 (z 0)) volume :=
    ContinuousAt.stronglyMeasurableAtFilter ho (fun y hy =>
      (show ContDiffAt ℝ 1 v y from hs hy).continuousAt) _ hz
  have h1 := intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable hm hd.continuousAt
  have h2 := hasDerivAt_tx_left
    (show DifferentiableAt ℝ (integralY a u) (tx (z 0) (sp z)) by
      rw [tx_sp]
      exact (cd_integralY (by decide) hu).differentiableAt one_ne_zero)
  have e : (fun y => integralY a u (tx y (sp z))) = fun y => ∫ p in a..y, v p := by
    funext y
    rw [integralY_eq, sp_tx]
    rfl
  rw [e, tx_sp] at h2
  simpa [v, tx_sp] using h2.unique h1

end Integral

/-- Rotate an orthonormal frame into a parallel frame along Y.
The rotation is the identity on Y = a. -/
def correct (a : ℝ) (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) : Mat 2 2 :=
  rot (integralY a (spin K E) z) * E z

variable {a : ℝ}

theorem ortho_correct (a : ℝ) (h : Ortho (K z) (E z)) :
    Ortho (K z) (correct a K E z) :=
  ortho_mul h (rot_mul_transpose _)

theorem correct_self (h : z 0 = a) :
    correct a K E z = E z := by
  rw [correct, integralY, h, sub_self, zero_smul, rot_zero, one_mul]

theorem correct_congr
    (hk : ∀ y ∈ uIcc a (z 0), K (tx y (sp z)) = K' (tx y (sp z)))
    (he : ∀ y ∈ uIcc a (z 0), E =ᶠ[𝓝 (tx y (sp z))] E') :
    correct a K E z = correct a K' E' z := by
  have h := (he _ right_mem_uIcc).self_of_nhds
  rw [tx_sp] at h
  rw [correct, correct, h, integralY_congr (fun y hy => spin_congr (hk y hy) (he y hy))]

theorem correct_of_zero
    (h : ∀ y ∈ uIcc a (z 0), spin K E (tx y (sp z)) = 0) :
    correct a K E z = E z := by
  rw [correct, integralY_congr (v := fun _ => 0) h, integralY_eq]
  simp [rot_zero]

theorem cd_correct (hn : k ≠ ω)
    (hk : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ k K (tx y (sp z)))
    (he : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ (k+1) E (tx y (sp z))) :
    ContDiffAt ℝ k (correct a K E) z := by
  have hd := he _ right_mem_uIcc
  rw [tx_sp] at hd
  have hi := cd_integralY hn (fun y hy => cd_spin (hk y hy) (he y hy))
  exact (cd_rot.contDiffAt.comp z hi).matrix_mul (hd.of_le (le_self_add ..))

theorem parallel_correct
    (hk : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ 1 K (tx y (sp z)))
    (he : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ 2 E (tx y (sp z)))
    (ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w)) :
    Parallel K (correct a K E) z := by
  have h1 := hk _ right_mem_uIcc
  have h2 := he _ right_mem_uIcc
  rw [tx_sp] at h1 h2
  have ht : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ 1 (spin K E) (tx y (sp z)) :=
    fun y hy => cd_spin (hk y hy) (he y hy)
  exact parallel_rot (h1.differentiableAt one_ne_zero) (h2.differentiableAt (by decide)) ho
    ((cd_integralY (by decide) ht).differentiableAt one_ne_zero) (pd_integralY ht)

/-! ## Matching frames through a cut -/

lemma anchor_near {P : V 4 → Prop} (hp : ∀ᶠ w in 𝓝 z, P w) :
    ∀ᶠ a in 𝓝 (z 0), ∀ᶠ w in 𝓝 z, ∀ y ∈ uIcc a (w 0), P (tx y (sp w)) := by
  have hm : Tendsto (fun p : ℝ × V 3 => tx p.1 p.2) (𝓝 (z 0, sp z)) (𝓝 z) := by
    simpa only [ContinuousAt, tx_sp] using
      ((continuous_fst.tx continuous_snd).continuousAt (x := (z 0, sp z)))
  obtain ⟨s, hs, t, ht, h⟩ := mem_nhds_prod_iff.mp (hm.eventually hp)
  obtain ⟨l,u,hz,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hi := isOpen_Ioo.mem_nhds hz
  filter_upwards [hi] with a ha
  filter_upwards [(continuous_apply 0).continuousAt hi, continuous_sp.continuousAt ht]
    with w hw hw' y hy
  exact h (show (y, sp w) ∈ s ×ˢ t from ⟨hsub (ordConnected_Ioo.uIcc_subset ha hw hy), hw'⟩)

variable {H : V 4 → ℝ}

/-- For a sufficiently close anchor value of Y, larger than that of the
basepoint, the Y segments from the lower region to the anchor stay in the
lower region. -/
lemma anchor_below {P : V 4 → Prop}
    (hH : ContDiffAt ℝ 1 H z) (hn : pd 0 H z < 0)
    (hp : ∀ᶠ w in 𝓝 z, H w < H z → P w) :
    ∀ᶠ a in 𝓝[>] (z 0), ∀ᶠ w in 𝓝 z, H w < H z →
      ∀ y ∈ uIcc a (w 0), P (tx y (sp w)) := by
  have hh := anchor_near (hp.and ((hH.eventually (by decide)).and
    ((hH.pd 0 (m := 0) le_rfl).continuousAt.eventually (gt_mem_nhds hn))))
  filter_upwards [self_mem_nhdsWithin, hh.filter_mono nhdsWithin_le_nhds] with a ha h
  filter_upwards [h, (continuous_apply 0).continuousAt.eventually
    (gt_mem_nhds (show z 0 < a from ha))] with w h hw hlt y hy
  have hd (t : ℝ) (ht : t ∈ uIcc a (w 0)) :=
    hasDerivAt_tx_left ((h t ht).2.1.differentiableAt one_ne_zero)
  have hm := antitoneOn_of_hasDerivWithinAt_nonpos (convex_uIcc a (w 0))
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (f' := fun t => pd 0 H (tx t (sp w)))
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (h t (interior_subset ht)).2.2.le)
  have hwy : w 0 ≤ y := ((uIcc_of_ge hw.le) ▸ hy : y ∈ Icc (w 0) a).1
  have hle : H (tx y (sp w)) ≤ H (tx (w 0) (sp w)) := hm right_mem_uIcc hy hwy
  rw [tx_sp] at hle
  exact (h y hy).1 (hle.trans_lt hlt)

lemma frame_anchor (hk : LocalVac 6 K z) (he : ContDiffAt ℝ 6 E z)
    (ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w)) :
    ∀ᶠ a in 𝓝 (z 0), Framed 5 K (correct a K E) z := by
  filter_upwards [anchor_near ((hk.cd.eventually (by decide)).and (he.eventually (by decide)))] with a h
  refine ⟨hk.of_le (by decide), ?_, ho.mono fun _ => ortho_correct a, ?_⟩
  · exact cd_correct (by decide)
      (fun y hy => (h.self_of_nhds y hy).1.of_le (by decide))
      (fun y hy => (h.self_of_nhds y hy).2)
  · filter_upwards [h, ho.eventually_nhds] with w h ho
    exact parallel_correct
      (fun y hy => (h y hy).1.of_le (by decide))
      (fun y hy => (h y hy).2.of_le (by decide)) ho

lemma canonical_anchor (hk : LocalVac 6 K z) :
    ∀ᶠ a in 𝓝 (z 0), Framed 5 K (correct a K (canonical ∘ K)) z :=
  frame_anchor hk ((cd_canonical hk.shape.self_of_nhds.posDef).comp z hk.cd)
    (hk.shape.mono fun _ h => ortho_canonical h.posDef)

/-- Choose compatible frames to compare two physical solutions
agreeing to the past of the cut. -/
theorem frame_pair (hk : LocalVac 6 K z) (hk' : LocalVac 6 K' z)
    (hH : ContDiffAt ℝ 1 H z) (hn : pd 0 H z < 0)
    (he : ∀ᶠ w in 𝓝 z, H w < H z → K w = K' w) :
    ∃ E E', Framed 5 K E z ∧ Framed 5 K' E' z ∧
      ∀ᶠ w in 𝓝 z, H w < H z → E w = E' w := by
  have hc := (hH.eventually (by decide)).mono fun _ h => h.continuousAt
  have he' : ∀ᶠ w in 𝓝 z, H w < H z → K =ᶠ[𝓝 w] K' := lower_germ hc he
  obtain ⟨a, ha, h, h'⟩ := ((anchor_below hH hn he').and
    (((canonical_anchor hk).and (canonical_anchor hk')).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, _, h, h', ha.mono fun _ ha hw =>
    correct_congr (fun y hy => (ha hw y hy).self_of_nhds)
      (fun y hy => (ha hw y hy).fun_comp canonical)⟩

/-- Make a preframe for a new metric from a frame for the old. -/
def preframe (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (K' : V 4 → Mat 4 4)
    (z : V 4) :=
  adjust (K z, E z, K' z)

theorem cd_preframe (hk : ContDiffAt ℝ k K z) (he : ContDiffAt ℝ k E z)
    (hk' : ContDiffAt ℝ k K' z)
    (hs : (σ (K z)).PosDef) (hs' : (σ (K' z)).PosDef) :
    ContDiffAt ℝ k (preframe K E K') z :=
  (cd_adjust hs hs' (E z)).comp z (hk.prodMk (he.prodMk hk'))

theorem preframe_self (hs : (σ (K z)).PosDef) (h : K z = K' z) :
    preframe K E K' z = E z := by
  rw [preframe, ← h]
  exact adjust_self hs _

theorem preframe_anchor (hk : ContDiffAt ℝ 6 K z) (he : ContDiffAt ℝ 6 E z)
    (hk' : LocalVac 6 K' z)
    (hs : ∀ᶠ w in 𝓝 z, Shape (K w) (w 0))
    (ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w)) :
    ∀ᶠ a in 𝓝 (z 0), Framed 5 K' (correct a K' (preframe K E K')) z := by
  refine frame_anchor hk' (cd_preframe hk he hk'.cd
    hs.self_of_nhds.posDef hk'.shape.self_of_nhds.posDef) ?_
  filter_upwards [hs, hk'.shape, ho] with w h h' ho
  exact ortho_adjust h.posDef h'.posDef ho

/-- Extend through a spacelike cut, matching metric and parallel frame
on the lower side. -/
theorem frame_extend [CurvatureAPI] [Optical] [RedevAPI]
    (hz : 0 < z 0) (hk : ContDiffAt ℝ 50 K z) (he : ContDiffAt ℝ 6 E z)
    (hs : ∀ᶠ w in 𝓝 z, Shape (K w) (w 0))
    (ho : ∀ᶠ w in 𝓝 z, Ortho (K w) (E w))
    (hH : ContDiffAt ℝ ∞ H z) (hn : pd 0 H z < 0)
    (ht : bil (K z)⁻¹ (cov H z) (cov H z) < 0)
    (hr : ∀ᶠ w in 𝓝 z, H w < H z → Coord.ricci (physLoc K) w = 0)
    (hp : ∀ᶠ w in 𝓝 z, H w < H z → Parallel K E w) :
    ∃ K' E', Framed 5 K' E' z ∧
      ∀ᶠ w in 𝓝 z, H w < H z → K w = K' w ∧ E w = E' w := by
  obtain ⟨K', hk', h⟩ := redevelop_dn hz hk hs hH hn.ne ht hr
  have hv : LocalVac 6 K' z :=
    ⟨hk'.of_le (by decide), h.mono fun _ h => h.1, h.mono fun _ h => h.2.1⟩
  have ha := preframe_anchor (hk.of_le (by decide)) he hv hs ho
  have h₁ : ∀ᶠ w in 𝓝 z, H w < H z → preframe K E K' w = E w := by
    filter_upwards [h, hs] with w h hs hw
    exact preframe_self hs.posDef (h.2.2 hw).symm
  have hh : ContDiffAt ℝ 1 H z := hH.of_le (by decide)
  have hc := (hh.eventually (by decide)).mono fun _ h => h.continuousAt
  have h₂ : ∀ᶠ w in 𝓝 z, H w < H z → spin K' (preframe K E K') w = 0 := by
    filter_upwards [h, lower_germ hc h₁, ho.eventually_nhds, hp,
      hk.eventually (by decide), he.eventually (by decide)] with w h heq ho hp hk he hw
    rw [spin_congr (h.2.2 hw) (heq hw)]
    exact spin_zero (hk.differentiableAt (by decide)) (he.differentiableAt (by decide)) ho (hp hw)
  obtain ⟨a,hb,ha⟩ := ((anchor_below hh hn h₂).and (ha.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, _, ha, ?_⟩
  filter_upwards [h, hb, h₁] with w h hb heq hw
  exact ⟨(h.2.2 hw).symm, ((correct_of_zero (hb hw)).trans (heq hw)).symm⟩

end

end

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable {ι : Type} [Fintype ι] (P : Profile ι) {d : Bool}

local notation "State" => (ι → ℝ)
local notation "Op" => State →L[ℝ] State

/-! ## Symmetry and local uniqueness -/

def inc : Op :=
  .pi fun i => if P.incoming i then .proj i else 0

def mat (M : ι → State) : Op :=
  .pi fun i => ∑ j, M i j • ContinuousLinearMap.proj j

lemma mat_apply (M : ι → State) (v : State) (i) :
    mat M v i = ∑ j, M i j * v j := by
  simp [mat]

def matMap : (ι → State) →L[ℝ] Op :=
  LinearMap.toContinuousLinearMap {
    toFun := mat
    map_add' := by
      intro x y
      ext v i
      simp only [mat_apply, Pi.add_apply, add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      ext v i
      simp [mat_apply, mul_assoc, Finset.mul_sum]
  }

def angOp (a : Fin 2) (x : State) : Op := mat (P.A a x)

def principal : Fin 4 → V 4 × State → Op :=
  Fin.cases (fun q => (-2 * q.1 0) • ContinuousLinearMap.id ℝ _)
    (Fin.cases (fun _ => (2 : ℝ) • inc P) fun a q =>
      (2 * q.2 (P.bIx a)) • inc P - η (q.1 0) ^ 8 • angOp P a q.2)

def B : State →L[ℝ] State →L[ℝ] ℝ :=
  ∑ i, P.weight i •
    ((ContinuousLinearMap.proj i : State →L[ℝ] ℝ).smulRight (ContinuousLinearMap.proj i))

lemma B_apply (v w : State) : B P v w = ∑ i, P.weight i * (v i * w i) := by
  simp [B]

lemma inc_apply (v : State) (i) : inc P v i = if P.incoming i then v i else 0 := by
  cases h : P.incoming i <;> simp [inc, h]

lemma equation {X : V 4 → State} {z} (h : P.At X z) :
    ∑ i, principal P i (z, X z) (pd i X z) = P.src (η (z 0)) (X z) := by
  funext i
  have h := h i
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [principal, Fin.cases_zero, Fin.cases_succ, Pi.add_apply, smul_apply,
    Pi.smul_apply, ContinuousLinearMap.id_apply, Finset.sum_apply,
    sub_apply, Pi.sub_apply, smul_eq_mul, angOp, mat_apply, inc_apply,
    Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc (2:ℝ)]
  split at h <;> rename_i hi
  · simp only [ite_eq_left hi, ← add_sub_assoc, ← mul_add]
    exact sub_eq_iff_eq_add.mpr (h.trans (add_comm ..))
  · simp only [ite_eq_right hi, mul_zero, Finset.sum_const_zero, ← add_sub_assoc, add_zero]
    rw [add_zero] at h
    exact (sub_eq_iff_eq_add.mpr (h.trans (add_comm ..)))

variable {P} {X : V 4 → ι → ℝ} {z : V 4} {H : V 4 → ℝ}

lemma energy (hg : P.Good d) : PDE.IsEnergy (B P) := by
  constructor
  · intro v w
    rw [B_apply, B_apply]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (mul_comm ..)
  · intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [B_apply]
    exact Finset.sum_pos'
      (fun i _ => mul_nonneg (hg.weight_pos i).le (mul_self_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hg.weight_pos i) (mul_self_pos.mpr hi)⟩

lemma sym_A (hg : P.Good d) (a x) : PDE.IsSym (B P) (angOp P a x) := by
  intro v w
  simp only [B_apply, angOp, mat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← mul_assoc, hg.sym]
  ring

lemma sym (hg : P.Good d) (q) : ∀ i, PDE.IsSym (B P) (principal P i q) := by
  have hi : PDE.IsSym (B P) (inc P) := by
    intro v w
    simp only [B_apply, inc_apply]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  refine Fin.cases (fun v w => ?_) (Fin.cases (fun v w => ?_) fun a v w => ?_) <;>
    simp only [principal, Fin.cases_zero, Fin.cases_succ, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, sub_apply, map_sub, hi v w, sym_A hg _ _ v w]

lemma smooth_A (hg : P.Good d) (a) : ContDiff ℝ ∞ (angOp P a) :=
  (matMap (ι := ι)).contDiff.comp (hg.smooth_A a)

lemma smooth_principal (hg : P.Good d) {q : V 4 × State} (hz : 0 < q.1 0) :
    ∀ i, ContDiffAt ℝ 1 (principal P i) q := by
  have h0 : ContDiffAt ℝ 1 (fun q => q.1 0) q :=
    (contDiff_apply ..).contDiffAt.comp q contDiffAt_fst
  refine Fin.cases ?_ (Fin.cases ?_ fun a => ?_) <;>
    simp only [principal, Fin.cases_zero, Fin.cases_succ]
  · exact (contDiffAt_const.mul h0).smul contDiffAt_const
  · exact contDiffAt_const
  · have hs : ContDiffAt ℝ 1 (fun q => q.2 (P.bIx a)) q :=
      (contDiff_apply ..).contDiffAt.comp q contDiffAt_snd
    exact ((contDiffAt_const.mul hs).smul contDiffAt_const).sub
      ((((contDiffAt_η hz).comp q h0).pow 8).smul
        (((smooth_A hg a).of_le (by decide)).contDiffAt.comp q contDiffAt_snd))

@[expose] public def Solution (P : Profile ι) (X : V 4 → State) (z : V 4) :=
  ContDiffAt ℝ 1 X z ∧ ∀ᶠ w in 𝓝 z, P.At X w

def positive (P : Profile ι) (H : V 4 → ℝ) (z : V 4) (x : State) :=
  ∀ v, v ≠ 0 → 0 < ∑ i, pd i H z * B P (principal P i (z,x) v) v

lemma unique_cut (hg : P.Good d) (hz : 0 < z 0)
    (hH : ContDiffAt ℝ 1 H z) {X' : V 4 → State}
    (h : Solution P X z) (h' : Solution P X' z) (hp : positive P H z (X z))
    (he : ∀ᶠ w in 𝓝 z, H w = H z → X w = X' w) :
    X =ᶠ[𝓝 z] X' := by
  have h0 : ContDiffAt ℝ 1 (fun q => η (q.1 0)) (z, X z) :=
    ContDiffAt.comp _ (f := fun q : V 4 × State => q.1 0) (contDiffAt_η hz)
      ((contDiff_apply ..).contDiffAt.comp _ contDiffAt_fst)
  have hs : ContDiffAt ℝ 1 (fun q => P.src (η (q.1 0)) q.2) (z, X z) :=
    (hg.smooth_src.of_le (by decide)).contDiffAt.comp _ (h0.prodMk contDiffAt_snd)
  exact PDE.sym_unique_germ_of_energy (B := fun _ => B P)
    hH h.1 h'.1 (smooth_principal hg hz) hs contDiffAt_const
    (Eventually.of_forall fun _ => ⟨energy hg, sym hg _⟩) hp
    (h.2.mono fun _ => equation P) (h'.2.mono fun _ => equation P) he

/-! ## Principal positivity -/

lemma positive_gate (hg : P.Good d) (hz : 0 < z 0) (x) :
    positive P (fun z => -z 0) z x := by
  intro v hv
  have hp : ∀ i, pd i (fun z => -z 0) z = if i = 0 then -1 else 0 := by
    intro i
    change pd i (-(fun z => z 0)) z = _
    rw [pd_neg, pd_proj]
    by_cases h : i = 0 <;> simp [h, @eq_comm _ 0 i]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq' Finset.univ, Finset.mem_univ,
    ite_true, principal, Fin.cases_zero, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul]
  rw [neg_one_mul, ← neg_mul, ← neg_mul, neg_neg]
  exact mul_pos (by positivity) ((energy hg).2 v hv)

def cross (P : Profile ι) (x : State) (α : V 2) (v : State) :=
  ∑ a, α a * B P (angOp P a x v) v

lemma inc_energy (hg : P.Good d) (v) :
    B P (inc P v) v ∈ Icc 0 (B P v v) := by
  simp only [B_apply, inc_apply]
  constructor
  · refine Finset.sum_nonneg fun i _ => mul_nonneg (hg.weight_pos i).le ?_
    split
    · exact mul_self_nonneg _
    · simp
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hg.weight_pos i).le
    split
    · exact le_rfl
    · rw [zero_mul]; exact mul_self_nonneg _

lemma symbol (P : Profile ι) (hz : 0 < z 0) (H : V 4 → ℝ)
    (x v : State) (b : V 2) (hb : ∀ a, x (P.bIx a) = b a) :
    ∑ i, pd i H z * B P (principal P i (z,x) v) v =
      2 * (-(z 0) * pd 0 H z) * (B P v v - B P (inc P v) v) +
      2 * (fderiv ℝ H z (nvec (z 0) b)) * B P (inc P v) v -
      √(z 0) * cross P x (angGrad H z) v := by
  rw [fderiv_apply_eq_sum_pd]
  have hang (a : Fin 2) :
      pd a.succ.succ H z * B P (principal P a.succ.succ (z,x) v) v =
      2 * (nvec (z 0) b a.succ.succ * pd a.succ.succ H z) * B P (inc P v) v -
        √(z 0) * (angGrad H z a * B P (angOp P a x v) v) := by
    simp only [principal, Fin.cases_succ, smul_apply, sub_apply, map_smul, map_sub,
      smul_eq_mul, hb, η_pow_eight hz, nvec, tx_succ, angGrad]
    ring
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hang, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  conv_rhs =>
    arg 1
    arg 2
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [principal, Fin.cases_zero, Fin.cases_succ, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, cross, nvec, tx_zero, tx_succ]
  ring

open Metric

lemma cross_bound (hg : P.Good d) {T : Set State} (hk : IsCompact T) :
    ∃ C : ℝ, ∀ x ∈ T, ∀ (α : V 2) (v : State),
      cross P x α v ≤ C * ‖α‖ * B P v v := by
  let S := T ×ˢ closedBall (0 : V 2) 1 ×ˢ sphere (0 : State) 1
  have hc : Continuous (fun p : State × V 2 × State => cross P p.1 p.2.1 p.2.2) := by
    refine continuous_finsetSum _ fun a _ => ((continuous_apply a).comp continuous_snd.fst).mul ?_
    exact ((B P).continuous.comp (((smooth_A hg a).continuous.comp continuous_fst).clm_apply
      continuous_snd.snd)).clm_apply continuous_snd.snd
  have hp (p) (h : p ∈ S) : 0 < B P p.2.2 p.2.2 :=
    (energy hg).2 _ (norm_pos_iff.mp (zero_lt_one.trans_eq (mem_sphere_zero_iff_norm.mp h.2.2).symm))
  obtain ⟨C,hC⟩ := (hk.prod ((isCompact_closedBall ..).prod (isCompact_sphere ..))).bddAbove_image
    (hc.continuousOn.div
      (((B P).continuous.comp continuous_snd.snd).clm_apply continuous_snd.snd).continuousOn
      fun p h => (hp p h).ne')
  refine ⟨C, fun x hx α v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [cross]
  obtain ⟨β,hβ,he⟩ := scale_ball α
  let w := ‖v‖⁻¹ • v
  have he' : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  have hs : (x,β,w) ∈ S := ⟨hx,hβ,by simp [w, norm_smul, hv]⟩
  have h : cross P x β w ≤ C * B P w w :=
    (div_le_iff₀ (hp _ hs)).mp (hC ⟨_,hs,rfl⟩)
  calc
    cross P x α v = cross P x (‖α‖ • β) (‖v‖ • w) := by rw [he, he']
    _ = ‖α‖ * ‖v‖^2 * cross P x β w := by
      simp only [cross, Finset.mul_sum, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ‖α‖ * ‖v‖^2 * (C * B P w w) := by gcongr
    _ = C * ‖α‖ * B P (‖v‖ • w) (‖v‖ • w) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [he']

variable {S : Set (Mat 4 4)}

lemma ortho_entry {m : Mat 4 4} {E : Mat 2 2} (h : Ortho m E) (a i) :
    |E a i| ≤ √‖(σ m)⁻¹‖ := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, h.inv_sigma, sq]
  calc
    _ ≤ (Eᵀ * E) i i := Finset.single_le_sum (f := fun j => E j i * E j i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
    _ ≤ _ := (le_abs_self _).trans (Matrix.norm_entry_le_entrywise_sup_norm (i := i) (j := i) (Eᵀ * E))

lemma cross_uniform (hg : P.Good d) (hs : IsCompact S)
    (hd : ∀ m ∈ S, 0 < (σ m).det ∧ 0 < f m) :
    ∃ C : ℝ, ∀ m ∈ S, ∀ E, Ortho m E → ∀ x, P.Records x m E →
      ∀ α v, cross P x α v ≤ C * ‖α‖ * B P v v := by
  let size (m : Mat 4 4) := max (√‖(σ m)⁻¹‖) |Real.log (f m)|
  have hc : ContinuousOn size S := by
    intro m hm
    have hi : ContDiffAt ℝ 1 σ m := contDiffAt_matrix.mpr fun i j =>
      contDiffAt_id.matrix_elem i.succ.succ j.succ.succ
    have hf : ContinuousAt f m := (entryL 0 1).continuous.continuousAt
    exact ContinuousAt.continuousWithinAt (((hi.matrix_inv (hd m hm).1.ne').continuousAt.norm.sqrt).max
      (hf.log (hd m hm).2.ne').abs)
  obtain ⟨L,hL⟩ := hs.bddAbove_image hc
  obtain ⟨C,hC⟩ := cross_bound hg (isCompact_closedBall 0 L)
  refine ⟨C, fun m hm E ho x hx α v => ?_⟩
  have hm' : size m ≤ L := hL ⟨_,hm,rfl⟩
  obtain ⟨he,hf⟩ := max_le_iff.mp hm'
  have h0 : 0 ≤ L := (Real.sqrt_nonneg _).trans he
  let y : State := fun j => if |x j| ≤ L then x j else 0
  have hy : y ∈ closedBall 0 L := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
    intro j
    unfold y
    split
    · exact ‹|x j| ≤ L›
    · rwa [norm_zero]
  have heq : ∀ a, P.A a x = P.A a y := by
    apply hg.congr
    · intro a i
      exact (ite_eq_left (by rw [hx.frame]; exact (ortho_entry ho _ _).trans he)).symm
    · exact (ite_eq_left (by rw [hx.lapse]; exact hf)).symm
  simpa only [cross, angOp, ← heq] using hC y hy α v

lemma positive_aux {C R p q y b t r s : ℝ} (hC : C ≤ 2 * R)
    (hy : 0 ≤ y) (hq : 0 ≤ q) (hb : 0 < b) (ht : t ∈ Icc 0 b)
    (hp : p ≤ C * q * b) (hr : R * y * q < r) (hs : R * y * q < s) :
    0 < 2 * r * (b - t) + 2 * s * t - y * p := by
  have hm := lt_min hr hs
  rw [sub_pos]
  calc
    y * p ≤ y * (C * q * b) := by gcongr
    _ ≤ y * (2 * R * q * b) := by gcongr
    _ = 2 * (R * y * q) * b := by ring
    _ < 2 * min r s * b := by gcongr
    _ = 2 * min r s * (b - t) + 2 * min r s * t := by ring
    _ ≤ _ := by
      obtain ⟨ht,ht'⟩ := ht
      gcongr
      · exact min_le_left ..
      · exact min_le_right ..

/-- The margin condition ensures both spacelikeness and symbol positivity. -/
public def Speed (P : Profile ι) (S : Set (Mat 4 4)) (R : ℝ) :=
  ∀ {m z H}, m ∈ S → 0 < z 0 → Shape m (z 0) → CutMargin R m H z →
    pd 0 H z < 0 ∧ bil m⁻¹ (cov H z) (cov H z) < 0 ∧
      ∀ {E x}, Ortho m E → P.Records x m E → positive P H z x

public lemma speed (hg : P.Good d) (hs : IsCompact S)
    (hd : ∀ m ∈ S, 0 < (σ m).det ∧ 0 < f m) :
    ∀ᶠ R in atTop, Speed P S R := by
  obtain ⟨C,hC⟩ := cross_uniform hg hs hd
  filter_upwards [temporal_margin hs (fun m hm => (hd m hm).1.ne'),
    eventually_ge_atTop (C/2)] with R ht hR m z H hm hz sh h
  obtain ⟨hn,ht⟩ := ht m hm z H hz sh h
  refine ⟨hn,ht, fun {E x} ho hx v hv => ?_⟩
  rw [symbol P hz H x v _ hx.shift]
  exact positive_aux (by linarith only [hR]) (Real.sqrt_nonneg _) (norm_nonneg _)
    ((energy hg).2 v hv) (inc_energy hg _) (hC m hm E ho x hx _ v) h.out h.inc

/-! ## Reading off a metric -/

open _root_.Matrix

def mk (Y F : ℝ) (s : Mat 2 2) (b : V 2) : Mat 4 4 :=
  Matrix.of fun i j => form Y F s b (Pi.single i 1) (Pi.single j 1)

lemma mk_smooth {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {x : α} {k : ℕ∞ω}
    {Y F : α → ℝ} {s : α → Mat 2 2} {b : α → V 2}
    (hY : ContDiffAt ℝ k Y x) (hF : ContDiffAt ℝ k F x)
    (hs : ContDiffAt ℝ k s x) (hb : ContDiffAt ℝ k b x) :
    ContDiffAt ℝ k (fun z => mk (Y z) (F z) (s z) (b z)) x := by
  have hi (v : V 4) : ContDiffAt ℝ k (fun z => sp (sp v) - v 1 • b z) x :=
    contDiffAt_const.sub (hb.const_smul (v 1))
  have hj (v : V 4) : ContDiffAt ℝ k (fun z => v 0 + Y z * v 1) x :=
    contDiffAt_const.add (hY.mul contDiffAt_const)
  have hh (v w : V 4) : ContDiffAt ℝ k (fun z => form (Y z) (F z) (s z) (b z) v w) x :=
    (hF.mul ((contDiffAt_const.mul (hj w)).add ((hj v).mul contDiffAt_const))).add
      ((hi v).dotProduct (hs.matrix_mulVec (hi w)))
  exact contDiffAt_matrix.mpr fun _ _ => hh _ _

lemma bil_mk (Y F : ℝ) (s : Mat 2 2) (b : V 2) :
    ∀ v w, bil (mk Y F s b) v w = form Y F s b v w := by
  let e : V 4 := Pi.single 1 1
  let dy : V 4 := Pi.single 0 1 + Y • e
  let angOp : Mat 2 4 := Matrix.of fun i => Pi.single i.succ.succ 1 - b i • e
  let m := F • (vecMulVec e dy + vecMulVec dy e) + pull s angOp
  have ha (v) : angOp *ᵥ v = sp (sp v) - v 1 • b := by
    ext i
    change (Pi.single i.succ.succ 1 - b i • e) ⬝ᵥ v = _
    rw [sub_dotProduct, smul_dotProduct]
    simp [e, sp_apply, mul_comm]
  have hm (v w) : bil m v w = form Y F s b v w := by
    rw [form, add_bil, smul_bil, add_bil, bil_vecMulVec, bil_vecMulVec, bil_pull, ha, ha]
    simp [dy, e, add_dotProduct, smul_dotProduct]
  have he : mk Y F s b = m := by
    ext i j
    exact (hm _ _).symm.trans (bil_single ..)
  rw [he]
  exact hm

@[expose] public def frame (P : Profile ι) (x : State) : Mat 2 2 :=
  Matrix.of fun a i => x (P.EIx a i)

@[expose] public def shift (P : Profile ι) (x : State) : V 2 := fun i => x (P.bIx i)

public def decode (P : Profile ι) (q : ℝ × State) : Mat 4 4 :=
  mk q.1 (Real.exp (q.2 P.FIx)) ((frame P q.2)ᵀ * frame P q.2)⁻¹ (shift P q.2)

variable {k : ℕ∞ω}

public lemma frame_smooth (P : Profile ι) : ContDiff ℝ k (frame P) :=
  contDiff_matrix.mpr fun _ _ => contDiff_apply ..

public lemma decode_smooth {q : ℝ × State} (h : (frame P q.2).det ≠ 0) :
    ContDiffAt ℝ k (decode P) q := by
  have he := (frame_smooth (k := k) P).contDiffAt.comp q contDiffAt_snd
  apply mk_smooth contDiffAt_fst
  · exact ((contDiff_apply ..).contDiffAt.comp q contDiffAt_snd).exp
  · refine (he.matrix_transpose.matrix_mul he).matrix_inv ?_
    rw [det_mul, det_transpose]
    exact mul_ne_zero h h
  · exact contDiffAt_pi.mpr fun _ => (contDiff_apply ..).contDiffAt.comp q contDiffAt_snd

variable {Y : ℝ} {x : ι → ℝ} {m : Mat 4 4} {e : Mat 2 2}

omit [Fintype ι] in
public lemma read (hs : Shape m Y) (ho : Ortho m e) (hr : P.Records x m e) :
    decode P (Y,x) = m ∧ frame P x = e := by
  have he : frame P x = e := Matrix.ext hr.frame
  have hb : shift P x = bsh m := funext hr.shift
  refine ⟨bil_ext fun v w => ?_, he⟩
  simp only [decode, bil_mk, he, hb, ← ho.sigma, hr.lapse, Real.exp_log hs.f_pos]
  exact (hs.bil_eq ..).symm

lemma gram (hd : e.det ≠ 0) :
    ((eᵀ * e)⁻¹).PosDef ∧ e * (eᵀ * e)⁻¹ * eᵀ = 1 := by
  have hp : (eᵀ * e).PosDef := by
    simpa [pull] using PosDef.one.pull_of_det_ne hd
  refine ⟨hp.inv, ?_⟩
  rw [Matrix.mul_inv_rev, ← mul_assoc, mat_mul_inv hd, one_mul]
  exact mat_inv_mul (by rwa [det_transpose])

omit [Fintype ι] in
public lemma decoded (P : Profile ι) (Y : ℝ) (h : (frame P x).det ≠ 0) :
    Shape (decode P (Y,x)) Y ∧ Ortho (decode P (Y,x)) (frame P x) ∧
      P.Records x (decode P (Y,x)) (frame P x) := by
  have hm (v w) : bil (decode P (Y,x)) v w =
      form Y (Real.exp (x P.FIx)) ((frame P x)ᵀ * frame P x)⁻¹ (shift P x) v w :=
    bil_mk ..
  obtain ⟨hs,hf,hσ,hb⟩ := shape_of_form (Real.exp_pos _) (gram h).1 hm
  exact ⟨hs, by rw [Ortho, hσ]; exact (gram h).2, fun _ _ => rfl,
    fun i => congrFun hb.symm i, by rw [hf, Real.log_exp]⟩

@[expose] public def metric (P : Profile ι) (X : V 4 → State) (z : V 4) :=
  decode P (z 0, X z)

public lemma metric_cd (hc : ContDiffAt ℝ k X z) (hd : (frame P (X z)).det ≠ 0) :
    ContDiffAt ℝ k (metric P X) z :=
  (decode_smooth (q := (z 0,X z)) hd).comp z (f := fun z => (z 0,X z))
    ((contDiff_apply ..).contDiffAt.prodMk hc)

/-! ## Through a cut -/

variable {K K' : V 4 → Mat 4 4} {E E' : V 4 → Mat 2 2} {pack : Packing ι} {R : ℝ}

lemma near_pos (hz : 0 < z 0) : ∀ᶠ w in 𝓝 z, 0 < w 0 :=
  (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hz)

public lemma pack_sol (hs : P.Supports pack) (hz : 0 < z 0) (hv : Framed 5 K E z) :
    Solution P (pack K E) z :=
  ⟨(hs.physical hz hv).1, ((near_pos hz).and hv.eventually).mono fun _ h =>
    (hs.physical h.1 h.2).2.1⟩

public lemma pack_read (hs : P.Supports pack) (hz : 0 < z 0) (hv : Framed 5 K E z) :
    metric P (pack K E) z = K z ∧ frame P (pack K E z) = E z :=
  read hv.shape.self_of_nhds hv.ortho.self_of_nhds (hs.physical hz hv).2.2

lemma unique_lower (hg : P.Good d) (hR : Speed P S R)
    (hz : 0 < z 0) (hm : m ∈ S) (hsh : Shape m (z 0))
    (ho : Ortho m e) (hr : P.Records (X z) m e) (hc : CutMargin R m H z)
    {X' : V 4 → State} (h : Solution P X z) (h' : Solution P X' z)
    (he : ∀ᶠ w in 𝓝 z, H w < H z → X w = X' w) :
    X =ᶠ[𝓝 z] X' := by
  obtain ⟨hn, -, hp⟩ := hR hm hz hsh hc
  have hH : ContDiffAt ℝ 1 H z := hc.cd.of_le (by decide)
  exact unique_cut hg hz hH h h' (hp ho hr) (lower_eq_cut hH hn.ne
    ((h.1.eventually (by decide)).mono fun _ h => h.continuousAt)
    ((h'.1.eventually (by decide)).mono fun _ h => h.continuousAt) he)

lemma lower_pack (hs : P.Supports pack) (hH : ContDiffAt ℝ 1 H z)
    (he : ∀ᶠ w in 𝓝 z, H w < H z → K w = K' w ∧ E w = E' w) :
    ∀ᶠ w in 𝓝 z, H w < H z → pack K E w = pack K' E' w := by
  have hc := (hH.eventually (by decide)).mono fun _ h => h.continuousAt
  filter_upwards [lower_germ hc he] with w h hw
  exact hs.congr ((h hw).mono fun _ h => h.1) ((h hw).mono fun _ h => h.2)

/-- Unique continuation of physical solutions through a cut. -/
public theorem unique (hg : P.Good d) (hs : P.Supports pack) (hR : Speed P S R)
    (hz : 0 < z 0) (hk : LocalVac 6 K z) (hk' : LocalVac 6 K' z) (hm : K z ∈ S)
    (hc : CutMargin R (K z) H z)
    (he : ∀ᶠ w in 𝓝 z, H w < H z → K w = K' w) :
    K =ᶠ[𝓝 z] K' := by
  have hsh := hk.shape.self_of_nhds
  have hH : ContDiffAt ℝ 1 H z := hc.cd.of_le (by decide)
  obtain ⟨E,E',hv,hv',he'⟩ := frame_pair hk hk' hH (hR hm hz hsh hc).1 he
  have hu : pack K E =ᶠ[𝓝 z] pack K' E' :=
    unique_lower hg hR hz hm hsh hv.ortho.self_of_nhds (hs.physical hz hv).2.2 hc
      (pack_sol hs hz hv) (pack_sol hs hz hv') (lower_pack hs hH <|
        (he.and he').mono fun _ h hw => ⟨h.1 hw,h.2 hw⟩)
  filter_upwards [near_pos hz, hv.eventually, hv'.eventually, hu] with w hw hv hv' hu
  rw [← (pack_read hs hw hv).1, ← (pack_read hs hw hv').1, metric, metric, hu]

/-- The locus where a state represents a physical solution. -/
@[expose] public def valid (P : Profile ι) (pack : Packing ι) (X : V 4 → State) (z : V 4) :=
  Framed 5 (metric P X) (frame P ∘ X) z ∧
    X =ᶠ[𝓝 z] pack (metric P X) (frame P ∘ X)

omit [Fintype ι] in
public lemma valid_open (P : Profile ι) (pack : Packing ι) (X) :
    IsOpen {z | valid P pack X z} :=
  isOpen_iff_mem_nhds.mpr fun _ h => h.1.eventually.and h.2.eventuallyEq_nhds

lemma framed_congr (hv : Framed 5 K' E' z)
    (hk : K =ᶠ[𝓝 z] K') (he : E =ᶠ[𝓝 z] E') :
    Framed 5 K E z := by
  refine ⟨⟨hv.cd.congr_of_eventuallyEq hk, ?_, ?_⟩,
    hv.cd_frame.congr_of_eventuallyEq he, ?_, ?_⟩
  · filter_upwards [hv.shape, hk] with w hw hk using hk.symm ▸ hw
  · have hp : physLoc K =ᶠ[𝓝 z] physLoc K' :=
      hk.mono fun _ h => by rw [physLoc, physLoc, h]
    filter_upwards [hv.vacuum, hp.eventuallyEq_nhds] with w hw hp
    exact (Coord.ricci_congr hp).trans hw
  · filter_upwards [hv.ortho, hk, he] with w hw hk he
    rwa [hk, he]
  · filter_upwards [hv.parallel, hk, he, he.pd 0, (hk.fun_comp σ).pd 0] with w hw hk he he' hk'
    rwa [Parallel, he', hk', he, hk]

lemma valid_of_pack (hs : P.Supports pack) (hz : 0 < z 0) (hv : Framed 5 K E z)
    (he : X =ᶠ[𝓝 z] pack K E) :
    valid P pack X z ∧ metric P X =ᶠ[𝓝 z] K := by
  have hr : ∀ᶠ w in 𝓝 z, metric P X w = K w ∧ frame P (X w) = E w := by
    filter_upwards [near_pos hz, hv.eventually, he] with w hw hv he
    rw [metric, he]
    exact pack_read hs hw hv
  have h1 : metric P X =ᶠ[𝓝 z] K := hr.mono fun _ h => h.1
  have h2 : frame P ∘ X =ᶠ[𝓝 z] E := hr.mono fun _ h => h.2
  refine ⟨⟨framed_congr hv h1 h2, he.trans ?_⟩, h1⟩
  filter_upwards [h1.eventuallyEq_nhds, h2.eventuallyEq_nhds] with w h1 h2
  exact (hs.congr h1 h2).symm

/-- Matching at the gate, as germs. -/
public theorem gate (hg : P.Good d) (hs : P.Supports pack)
    (hz : 0 < z 0) (h : Solution P X z) (hv : Framed 5 K E z)
    (he : ∀ᶠ w in 𝓝 z, w 0 = z 0 → X w = pack K E w) :
    valid P pack X z ∧ metric P X =ᶠ[𝓝 z] K :=
  valid_of_pack hs hz hv (unique_cut hg hz (H := fun z => -z 0)
    (contDiff_apply ..).neg.contDiffAt h (pack_sol hs hz hv)
    (positive_gate hg hz _) (by simpa using he))

/-- Local propagation of physicality. -/
public theorem propagate [CurvatureAPI] [Optical] [RedevAPI]
    (hg : P.Good d) (hs : P.Supports pack) (hR : Speed P S R)
    (hz : 0 < z 0) (h : Solution P X z) (hx : ContDiffAt ℝ 50 X z)
    (hd : (frame P (X z)).det ≠ 0) (hm : metric P X z ∈ S)
    (hc : CutMargin R (metric P X z) H z)
    (hl : ∀ᶠ w in 𝓝 z, H w < H z → valid P pack X w) :
    valid P pack X z := by
  have he := (frame_smooth P).contDiffAt.comp z hx
  have hr := (he.matrix_det.continuousAt.eventually_ne hd).mono fun w hw => decoded P (w 0) hw
  obtain ⟨hsh,ho,hrec⟩ := hr.self_of_nhds
  obtain ⟨hn,ht,-⟩ := hR hm hz hsh hc
  obtain ⟨K,E,hv,he⟩ := frame_extend hz (metric_cd hx hd) (he.of_le (by decide))
    (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2.1) hc.cd hn ht
    (hl.mono fun _ h hw => (h hw).1.vacuum.self_of_nhds)
    (hl.mono fun _ h hw => (h hw).1.parallel.self_of_nhds)
  have hu : X =ᶠ[𝓝 z] pack K E := by
    refine unique_lower hg hR hz hm hsh ho hrec hc h (pack_sol hs hz hv) ?_
    filter_upwards [hl, lower_pack hs (hc.cd.of_le (by decide)) he] with w hl he hw
    exact (hl hw).2.eq_of_nhds.trans (he hw)
  exact (valid_of_pack hs hz hv hu).1

/-! ## Solving on a patch -/

@[expose] public section

structure StartPoint (P : Profile ι) (pack : Packing ι) (n : ℕ)
    (K : V 4 → Mat 4 4) (E : V 4 → Mat 2 2) (z : V 4) (C : ℝ) : Prop where
  vac : Framed 5 K E z
  cd : ContDiffAt ℝ n (pack K E) z
  bound : ∀ i, cnorm n (fun w => pack K E w i) z ≤ C * η (z 0) ^ P.r i

/-- Estimates needed to feed the packed state to the solver. -/
def InputOK (P : Profile ι) (pack : Packing ι) (d : Bool) : Prop :=
  ∀ (k : ℕ) (G Ymax T : ℝ), 100 ≤ k → 0 < G → G < Ymax →
  ∀ K, RefPatch (k + 100) K Ymax T →
    ∃ E C,
      (∀ z : V 4, z 0 ∈ Ioo 0 Ymax → z 1 < T → ‖sp (sp z)‖ < 8 →
        StartPoint P pack (k+17) K E z C) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ Kg, GatePatch (k + 100) d K Kg G T δ →
        ∃ Eg, ∀ z : V 4, z 0 = G → z 1 < T → ‖sp (sp z)‖ < 8 →
          Framed 5 Kg Eg z ∧ ContDiffAt ℝ (↑(k+17 : ℕ)) (pack Kg Eg) z ∧
          ∀ i, cnorm (k+17) (fun w => pack Kg Eg w i - pack K E w i) z ≤ ε * wt d (z 1))

structure NearPoint (P : Profile ι) (n : ℕ) (X₀ X : V 4 → State) (z : V 4) (e : ℝ) :
    Prop where
  cd : ContDiffAt ℝ n X z
  bound : ∀ i, cnorm n (fun w => X w i - X₀ w i) z ≤ e * η (z 0) ^ P.tier i

structure EndPoint (P : Profile ι) (pack : Packing ι) (d : Bool) (k : ℕ)
    (K : V 4 → Mat 4 4) (X : V 4 → State) (z : V 4) (e : ℝ) : Prop where
  det : (frame P (X z)).det ≠ 0
  close : ‖metric P X z - K z‖ ≤ e
  shift : ‖bsh (metric P X z) - bsh (K z)‖ ≤ e
  error : valid P pack X z → PatchError k d K (metric P X) z e

/-- Estimates to extract conclusions from the system solution. -/
def OutputOK (P : Profile ι) (pack : Packing ι) (d : Bool) : Prop :=
  ∀ (k : ℕ) (C B T ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ K E X (z : V 4), z 0 ∈ Ioc 0 1 → z 1 < T → ‖K z‖ ≤ B →
    StartPoint P pack (k+17) K E z C →
    NearPoint P (k+5) (pack K E) X z (δ * wt d (z 1)) →
    EndPoint P pack d k K X z (ε * wt d (z 1))

end

variable [SolveAPI] [CurvatureAPI] [Optical] [RedevAPI]

lemma candidate (hg : P.Good d) (hs : P.Supports pack) (hR : Speed P S R)
    (hin : InputOK P pack d) (hout : OutputOK P pack d)
    {n : ℕ} {G Ymax T T' ε : ℝ}
    (hn : 100 ≤ n) (hG : 0 < G) (hG1 : G ≤ 1) (hy : G < Ymax) (ht : T' < T)
    (hε : 0 < ε) (hk : RefPatch (n+100) K Ymax T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Kg, GatePatch (n+100) d K Kg G T δ →
      ∃ K' good, Candidate S R n d K Kg K' G T' ε good := by
  obtain ⟨M, -, hM⟩ := hk.bounds
  obtain ⟨E,C,hE,hgate⟩ := hin n G Ymax T hn hG hy K hk
  obtain ⟨ε',he,hout⟩ := hout n C M T ε hε
  obtain ⟨εg,heg,hsolve⟩ := SolveAPI.solve d P hg (n+5) (by omega)
    G Ymax T T' C ε' hG hy ht he
  obtain ⟨δ,hδ,hgate⟩ := hgate εg heg
  refine ⟨δ,hδ, fun Kg hg' => ?_⟩
  obtain ⟨Eg,hEg⟩ := hgate Kg hg'
  obtain ⟨X,hX⟩ := hsolve (pack K E) (pack Kg Eg) (by
    intro z hz hy ht ha
    have h := hE z ⟨hz,hy⟩ ht ha
    exact ⟨h.cd, (hs.physical hz h.vac).2.1, h.bound⟩)
    (fun z he ht ha => (hEg z he ht ha).2)
  have h50 : (50 : ℕ∞ω) ≤ ↑(n+5 : ℕ) := by exact_mod_cast (show 50 ≤ n+5 by omega)
  have h (z) (hz : z ∈ patch G T') :
      ContDiffAt ℝ (↑(n+5 : ℕ)) X z ∧ Solution P X z ∧
        EndPoint P pack d n K X z (ε * wt d (z 1)) := by
    obtain ⟨⟨hz,hg⟩,ht',ha⟩ := hz
    obtain ⟨hc,h,-,hb⟩ := hX z hz hg ht' (ha.trans (by norm_num))
    have hy := hg.trans_lt hy
    have ht := ht'.trans ht
    have ha : ‖sp (sp z)‖ < 8 := ha.trans (by norm_num)
    exact ⟨hc, ⟨hc.of_le ((by decide : (1 : ℕ∞ω) ≤ 50).trans h50), h⟩,
      hout K E X z ⟨hz,hg.trans hG1⟩ ht
        ((norm_le_jnorm ..).trans (hM z ⟨hz.le,hy⟩ ht ha).jet)
        (hE z ⟨hz,hy⟩ ht ha) ⟨hc,hb⟩⟩
  refine ⟨metric P X, valid P pack X,
    (fun z hz => (h z hz).2.2.close),
    (fun z hz => (h z hz).2.2.shift),
    valid_open P pack X, ?_, ?_,
    (fun z hz => (h z hz).2.2.error), ?_⟩
  · intro z hz heq
    have hv := (hEg z heq (hz.2.1.trans ht) (hz.2.2.trans (by norm_num))).1
    refine gate hg hs hz.1.1 (h z hz).2.1 hv ?_
    have ha : Continuous (fun z : V 4 => ‖sp (sp z)‖) :=
      (continuous_sp.comp continuous_sp).norm
    filter_upwards [(continuous_apply 1).continuousAt.eventually (gt_mem_nhds hz.2.1),
      ha.continuousAt.eventually (gt_mem_nhds hz.2.2)] with w ht ha hw
    have hw := hw.trans heq
    exact (hX w (hw.symm ▸ hG) hw.le ht (ha.trans (by norm_num))).2.2.1 hw
  · intro z hz hv
    exact ⟨metric_cd (h z hz).1 (h z hz).2.2.det, hv.1.shape, hv.1.vacuum⟩
  · intro z hz hm H hc
    exact propagate hg hs hR hz.1.1 (h z hz).2.1 ((h z hz).1.of_le h50) (h z hz).2.2.det hm hc

/-- Conclusion modulo the concrete system choice and pack estimates. -/
public theorem patchAPI
    (h : ∀ d : Bool, ∃ (ι : Type) (_ : Fintype ι) (P : Profile ι) (pack : Packing ι),
      P.Good d ∧ P.Supports pack ∧ InputOK P pack d ∧ OutputOK P pack d) :
    PatchAPI where
  speed {S} hs hd := by
    choose ι inst P pack hg hsup hi ho using h
    obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_all.mpr (fun d => speed (hg d) hs hd))).exists
    refine ⟨R,hR,?_,?_⟩
    · intro K K' z H hz hk hk'
      exact unique (hg false) (hsup false) (h false) hz.1 (hk.of_le (by decide))
        (hk'.of_le (by decide))
    · intro n d
      exact candidate (hg d) (hsup d) (h d) (hi d) (ho d)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical
