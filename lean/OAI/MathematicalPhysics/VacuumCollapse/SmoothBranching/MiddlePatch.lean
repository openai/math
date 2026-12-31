module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlicedPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MiddleReference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Local conditions in the middle evolution

We use target gauge, with source chosen from the comparison.
Prescribe vanishing gauge constraint initially, and take the
initial metric time row from the comparison too.

These choices respect the anisotropic scaling used in the middle.
Here we verify this for the reduced solution conditions, working
directly with the geometric form of the modified Ricci equation.

We then give the compact patch solver for the reduced equations,
with weighted stability over varying comparison. See
`Patch.solve`, and `Input`, `Output`. The
strategy is:
* By scaling put the patch into a periodic cube.
* Flatten out the comparison to a constant metric beyond
  a neighborhood of the patch; wrap periodically. Extend
  the perturbation of the completed initial values/rates
  by cutoff to match.
* Use the periodic solve with perturbed residual, near the patch
  canceling the residual of the comparison. Thus we solve the vacuum
  reduced system there; propagation of constraints comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

namespace Middle
open SmoothBranching.Extensions
open scoped RealArith

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

open PDE PDE.Ein

/-- Locally a sliced metric. -/
structure Reg (k : ℕ∞ω) (g : Met) (p : V 4) : Prop where
  cd : ContDiffAt ℝ k g p
  ev : ∀ᶠ q in 𝓝 p, Sliced (g q)

/-- Gauge quantity without the source. -/
def boxGauge (g : Met) (p : V 4) : V 4 :=
  gaugePrincipal (g p) (grad g p)

/-- Source chosen from the comparison `g`. -/
def settings (g : Met) (p : V 4) : Settings :=
  target (-boxGauge g p)

/-- Gauge error. -/
def fault (g u : Met) : V 4 → V 4 :=
  C (settings g) u

lemma fault_eq (g u : Met) : fault g u = boxGauge u - boxGauge g :=
  funext fun _ => gauge_target ..

structure Meets (g u : Met) (d : Data) (z : V 3) : Prop where
  row : u (tx 0 z) 0 = g (tx 0 z) 0
  data : Coord.sliceData u 0 z = d z
  ok : fault g u (tx 0 z) = 0

/-- Local reduced solution conditions; `g` is the comparison, `u` the solution. -/
structure Reduced (g u : Met) (d : Data) (p : V 4) : Prop where
  cmp : Reg 3 g p
  reg : Reg 3 u p
  solves : FΛ 0 (settings g) u p = 0
  meets : p 0 = 0 → Meets g u d (sp p)

variable {k : ℕ∞ω} {p : V 4} {g u : Met} {z : V 3} {R : ℝ} {d : Data}

lemma Reg.sliced (h : Reg k g p) : Sliced (g p) :=
  h.ev.self_of_nhds

lemma Reg.of_le (h : Reg k g p) {m : ℕ∞ω} (hm : m ≤ k) : Reg m g p :=
  ⟨h.cd.of_le hm, h.ev⟩

lemma Reg.metric (h : Reg k g p) : Coord.IsMetricAt k g p := by
  exact ⟨h.cd, h.ev.mono fun _ hi => hi.isSymm, h.sliced.det_ne⟩

lemma Reg.scale (hR : 0 < R) (h : Reg k g (Static.dil R p)) :
    Reg k (Middle.scale R g) p :=
  ⟨(Coord.contDiffAt_pullback h.cd (dil_cd R).contDiffAt).const_smul (R^2)⁻¹,
    ((dil_diff R p).continuousAt.eventually h.ev).mono fun _ => sliced_scale hR⟩

section
variable {ι : Type*} {l : Filter ι} {n : ℕ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → V n → E} {f₀ : V n → E} {x : V n} {G : ι → Met}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.mid_pd (h : TendsCAt (k+1) l f f₀ x) (i : Fin n) :
    TendsCAt k l (fun a => pd i (f a)) (pd i f₀) x :=
  (h.fderiv_right le_rfl).clm_apply tendsCAt_fixed

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.mid_grad (h : TendsCAt (k+1) l f f₀ x) :
    TendsCAt k l (fun a => grad (f a)) (grad f₀) x :=
  .pi fun i => h.mid_pd i

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.boxGauge (h : TendsCAt (k+1) l G g p) (hs : Sliced (g p)) :
    TendsCAt k l (fun i => boxGauge (G i)) (boxGauge g) p :=
  ((h.of_le le_self_add).prodMk h.mid_grad).post
    (gaugePrincipal_cd contDiffAt_fst contDiffAt_snd hs.det_ne)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.mid_settings (h : TendsCAt (k+1) l G g p) (hs : Sliced (g p)) :
    TendsCAt k l (fun i => settings (G i)) (settings g) p :=
  (h.boxGauge hs).neg.prodMk tendsCAt_fixed

end

lemma Reg.settings_cd (h : Reg (k+1) g p) : ContDiffAt ℝ k (settings g) p :=
  ((h.cd.tendsCAt (l := pure ())).mid_settings h.sliced).contDiffAt

lemma Reg.settings_cd2 (h : Reg 3 g p) : ContDiffAt ℝ 2 (settings g) p :=
  h.settings_cd

lemma Reg.box_diff (h : Reg 3 g p) : DifferentiableAt ℝ (boxGauge g) p :=
  (((h.cd.tendsCAt (l := pure ())).boxGauge (k := 2) h.sliced).contDiffAt).differentiableAt
    (by decide)

lemma fault_diff (hg : Reg 3 g p) (hu : Reg 3 u p) :
    DifferentiableAt ℝ (fault g u) p := by rw [fault_eq]; exact hu.box_diff.sub hg.box_diff

lemma settings_congr {g' : Met} (e : g =ᶠ[𝓝 p] g') :
    settings g =ᶠ[𝓝 p] settings g' := by
  filter_upwards [e.eventuallyEq_nhds] with q h
  unfold settings boxGauge
  unfold grad pd
  rw [h.fderiv_eq, h.self_of_nhds]

lemma ricci_scale [CurvatureAPI] (hR : 0 < R) (h : Reg 2 g (Static.dil R p)) :
    Coord.ricci (scale R g) p = pull (Coord.ricci g (Static.dil R p)) (D R) := by
  rw [scale, Coord.ricci_smul (by positivity),
    h.metric.ricci_pullback (dil_cd R).contDiffAt (by rw [jac_dil]; exact D_det hR),
    Coord.pullback, jac_dil]

/-! ## The induced data under scaling -/

-- Time resynchronization. Scale can be viewed as the uniform zoom
-- in all spacetime coordinates, followed by the change of coordinates
-- sync (identity mapping on slice zero).

private def sync (R : ℝ) (p : V 4) := R⁻¹ • Static.dil R p

private lemma sync_cd (R : ℝ) : ContDiff ℝ k (sync R) :=
  (dil_cd R).const_smul R⁻¹

private lemma sync_tx (hR : 0 < R) (z : V 3) : sync R (tx 0 z) = tx 0 z := by
  rw [sync, Static.dil_tx, ← tx_smul, mul_zero, inv_smul_smul₀ hR.ne']

private lemma sync_jac (R : ℝ) (p : V 4) :
    jacmat (sync R) p = R⁻¹ • D R := by
  rw [← jac_dil R p]
  ext i j
  change fderiv ℝ (R⁻¹ • Static.dil R) p (Pi.single j 1) i = _
  rw [fderiv_const_smul (dil_diff R p)]
  rfl

private lemma scale_sync (hR : 0 < R) (g : Met) :
    scale R g = Coord.pullback (sync R) (fun p => g (R • p)) := by
  funext p
  rw [scale_apply, Coord.pullback, sync_jac, sync, smul_inv_smul₀ hR.ne',
    pull_smul, inv_pow]

lemma scale_data [SecondAPI] (hR : 0 < R) (hg : Reg 1 g (Static.dil R (tx 0 z))) :
    Coord.sliceData (scale R g) 0 z = (Coord.sliceData g 0).zoom R z := by
  have e : Static.dil R (tx 0 z) = R • tx 0 z := by rw [Static.dil_tx, ← tx_smul, mul_zero]
  rw [e] at hg
  have hmap : ContDiffAt ℝ 1 (fun p => R • p) (tx 0 z) := contDiffAt_id.const_smul R
  have h : Reg 1 (fun p => g (R • p)) (tx 0 z) :=
    ⟨hg.cd.comp _ hmap, hmap.continuousAt.eventually hg.ev⟩
  rw [scale_sync hR, Coord.sliceData_pullback h.metric h.sliced (sync_cd R).contDiffAt
    (.of_forall (sync_tx hR)) ?_, Coord.sliceData_comp_smul, mul_zero]
  rw [sync_jac, Matrix.smul_apply, D, Matrix.diagonal_apply_eq]
  exact mul_pos (inv_pos.mpr hR) (axis_pos hR _)

/-! ## Source and reduced equation under scaling -/

lemma pull_D (g : Mat 4 4) (R : ℝ) (i j : Fin 4) :
    pull g (D R) i j = axis R i * g i j * axis R j := by
  rw [pull, D, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma scale_entry (g : Met) (R : ℝ) (p : V 4) (i j : Fin 4) :
    scale R g p i j =
      (R^2)⁻¹ * (axis R i * g (Static.dil R p) i j * axis R j) := by
  rw [scale_apply, Matrix.smul_apply, pull_D, smul_eq_mul]

-- The same scaling map on inverse components cancels.

lemma scale_dual (hR : 0 < R) (g : Met) (p : V 4) :
    (R^2)⁻¹ • pull (scale R g p)⁻¹ (D R) = (g (Static.dil R p))⁻¹ := by
  have e : (D R)ᵀ = D R := Matrix.diagonal_transpose _
  have hn := isUnit_iff_ne_zero.mpr (D_det hR)
  rw [scale_apply, Coord.inv_smul, smul_pull, inv_inv, inv_smul_smul₀ (pow_ne_zero _ hR.ne'),
    pull, pull, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.mul_nonsing_inv_cancel_left _ _ hn, Matrix.nonsing_inv_mul_cancel_right _ _ hn]

lemma pd_dil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (hf : DifferentiableAt ℝ f (Static.dil R p)) (i : Fin 4) :
    pd i (f ∘ Static.dil R) p = axis R i • pd i f (Static.dil R p) := by
  rw [pd, pd, fderiv_comp _ hf (dil_diff R p), ContinuousLinearMap.comp_apply,
    ← jacmat_mulVec, jac_dil, ← map_smul]
  congr 1
  ext j
  rw [D, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply]
  split
  · subst j; rfl
  · rw [mul_zero, smul_zero]

def scaler (R : ℝ) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun m => (R^2)⁻¹ • pull m (D R)
      map_add' := fun x y => by rw [add_pull, smul_add]
      map_smul' := fun c x => by rw [smul_pull, smul_comm]; rfl })

lemma scale_eq_comp (R : ℝ) (g : Met) :
    scale R g = scaler R ∘ (g ∘ Static.dil R) :=
  funext (scale_apply _ _)

lemma grad_scale (hg : DifferentiableAt ℝ g (Static.dil R p)) (a i j : Fin 4) :
    grad (scale R g) p a i j =
      axis R a * ((R^2)⁻¹ * (axis R i * grad g (Static.dil R p) a i j * axis R j)) := by
  have e : grad (scale R g) p a = scaler R (pd a (g ∘ Static.dil R) p) := by
    rw [scale_eq_comp, grad, pd,
      fderiv_comp _ (scaler R).differentiableAt (hg.comp p (dil_diff R p)), (scaler R).fderiv]
    rfl
  rw [e, pd_dil hg, map_smul, Matrix.smul_apply]
  change _ * ((R^2)⁻¹ • pull _ (D R)) i j = _
  rw [Matrix.smul_apply, pull_D]
  rfl

lemma boxGauge_scale (hR : 0 < R) (hg : DifferentiableAt ℝ g (Static.dil R p)) (i : Fin 4) :
    boxGauge (scale R g) p i = axis R i * boxGauge g (Static.dil R p) i := by
  unfold boxGauge gaugePrincipal
  simp only [grad_scale hg, ← scale_dual hR, Matrix.smul_apply, smul_eq_mul, pull_D, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rarith

lemma fault_scale (hR : 0 < R)
    (hg : DifferentiableAt ℝ g (Static.dil R p)) (hu : DifferentiableAt ℝ u (Static.dil R p))
    (i : Fin 4) :
    fault (scale R g) (scale R u) p i = axis R i * fault g u (Static.dil R p) i := by
  simp only [fault_eq, Pi.sub_apply, boxGauge_scale hR hg, boxGauge_scale hR hu, mul_sub]

lemma Reg.diff (h : Reg 3 g p) : DifferentiableAt ℝ g p := h.cd.differentiableAt (by decide)

lemma Reg.ev3 (h : Reg 3 g p) : ∀ᶠ q in 𝓝 p, Reg 3 g q :=
  ((h.cd.eventually (by decide)).and h.ev.eventually_nhds).mono fun _ hh => ⟨hh.1, hh.2⟩

lemma fault_sym_scale (hR : 0 < R)
    (hg : Reg 3 g (Static.dil R p)) (hu : Reg 3 u (Static.dil R p)) :
    symGrad (grad (fault (scale R g) (scale R u)) p) =
      pull (symGrad (grad (fault g u) (Static.dil R p))) (D R) := by
  have e (a i : Fin 4) :
      grad (fault (scale R g) (scale R u)) p a i =
        axis R i * (axis R a * grad (fault g u) (Static.dil R p) a i) := by
    have hf : (fun q => fault (scale R g) (scale R u) q i) =ᶠ[𝓝 p]
        fun q => axis R i • (fault g u ∘ Static.dil R) q i :=
      ((dil_diff R p).continuousAt.eventually (hg.ev3.and hu.ev3)).mono fun _ h =>
        fault_scale hR h.1.diff h.2.diff i
    rw [grad, ← pd_apply (fault_diff (hg.scale hR) (hu.scale hR)), hf.pd_eq,
        pd_fun_const_smul, pd_apply ((fault_diff hg hu).comp p (dil_diff R p)),
        pd_dil (fault_diff hg hu)]
    rfl
  ext i j
  simp only [pull_D, symGrad, symmMat_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.of_apply, Matrix.transpose_apply, smul_eq_mul, e]
  rarith

section
variable [Reduction]

lemma solves_iff (hg : Reg 3 g p) (hu : Reg 3 u p) :
    FΛ 0 (settings g) u p = 0 ↔
      Coord.ricci u p = symGrad (grad (fault g u) p) := by
  rw [Reduction.ricci_eq (hg.settings_cd2.of_le (by decide)) (hu.metric.of_le (by decide)),
    ricExpr, FΛ_zero]
  rw [settings, feed_target, sub_zero, fault, sub_eq_self,
    smul_eq_zero_iff_right (by norm_num : (1/2 : ℝ) ≠ 0)]

lemma residual_neg (hg : Reg 3 g p) :
    -FΛ 0 (settings g) g p = (2 : ℝ) • Coord.ricci g p := by
  have e : C (settings g) g = 0 := (fault_eq _ _).trans (sub_self _)
  have z : symGrad (grad (0 : V 4 → V 4) p) = 0 := by
    ext; simp [symGrad, symmMat_apply, grad, pd]
  rw [Reduction.ricci_eq (hg.settings_cd2.of_le (by decide)) (hg.metric.of_le (by decide)),
      ricExpr, e, z, Pi.zero_apply, feed_zero, FΛ_zero]
  norm_num [smul_smul]

lemma Reduced.scale [SecondAPI] [CurvatureAPI] (hR : 0 < R)
    (h : Reduced g u d (Static.dil R p)) :
    Reduced (scale R g) (scale R u) (d.zoom R) p := by
  refine ⟨h.cmp.scale hR, h.reg.scale hR, ?_, fun hp => ?_⟩
  · rw [solves_iff (h.cmp.scale hR) (h.reg.scale hR),
      ricci_scale hR (h.reg.of_le (by decide)), fault_sym_scale hR h.cmp h.reg,
      (solves_iff h.cmp h.reg).mp h.solves]
  have hm := h.meets hp
  rw [Static.sp_dil] at hm
  have e : tx 0 (sp p) = p := by rw [← hp, tx_sp]
  have ee : Static.dil R p = tx 0 (R • sp p) := by rw [Static.dil, hp]
  constructor
  · ext j
    rw [e, scale_entry, scale_entry, ee, hm.row]
  · rw [scale_data hR (by rw [e]; exact h.reg.of_le (by decide))]
    simp only [Data.zoom, Data.h, Data.k, hm.data]
  · ext i
    rw [e, fault_scale hR h.cmp.diff h.reg.diff, ee, hm.ok, Pi.zero_apply, mul_zero]

end

/-! ## Launch conditions and geometric constraints -/

def value (g : Met) (d : Data) (z : V 3) :=
  assemble (g (tx 0 z) 0) (d.h z)

def rate (g : Met) (d : Data) :=
  velocity (slice (settings g) 0) (value g d) d.k 0

lemma Meets.self (g : Met) (z : V 3) : Meets g g (Coord.sliceData g 0) z :=
  ⟨rfl, rfl, by rw [fault_eq, sub_self]; rfl⟩

section
open PDE.Ein.CauchyAPI
variable [CauchyAPI]

lemma Reg.launch (hu : Reg 3 u (tx 0 z)) :
    (dataH (slice u 0) z, dataK (slice u 0) (slice (pd 0 u) 0) z) =
      Coord.sliceData u 0 z :=
  Prod.ext rfl (dataK_slice (hu.metric.of_le (by decide)))

lemma meets_of_start (hu : Reg 3 u (tx 0 z))
    (h : slice u 0 =ᶠ[𝓝 z] value g d)
    (h' : slice (pd 0 u) 0 z = rate g d z) :
    Meets g u d z := by
  have hs : Sliced (value g d z) := by rw [← h.self_of_nhds]; exact hu.sliced
  constructor
  · change slice u 0 z 0 = _
    rw [h.self_of_nhds, value, assemble_zero]
  · rw [← hu.launch, dataK_congr h h', rate, dataK_velocity _ _ _ hs, dataH,
        h.self_of_nhds, value, sliceMetric_assemble]
  · rw [fault, ← dataC_slice _ hu.diff, dataC_congr rfl h h', rate,
        dataC_velocity _ _ _ hs]
    rfl

lemma start_of_meets (hu : Reg 3 u (tx 0 z))
    (hm : ∀ᶠ x in 𝓝 z, Meets g u d x) :
    slice u 0 =ᶠ[𝓝 z] value g d ∧ slice (pd 0 u) 0 z = rate g d z := by
  have e : slice u 0 =ᶠ[𝓝 z] value g d := by
    have c : ContinuousAt (tx 0) z := continuousAt_const.tx continuousAt_id
    filter_upwards [hm, c.eventually hu.ev] with x h hs
    rw [value, ← h.row, Data.h, ← h.data, Coord.sliceData, assemble_sliceMetric hs.isSymm]
    rfl
  have h := hm.self_of_nhds
  have ev := velocity_data (slice (settings g) 0) (G := slice u 0) (H := slice (pd 0 u) 0)
    (x := z) hu.sliced (pd_symm hu.metric.eventually_isSymm 0)
  refine ⟨e, ev.symm.trans (velocity_congr rfl e ?_ ?_)⟩
  · exact congrArg Prod.snd (hu.launch.trans h.data)
  rw [dataC_slice _ hu.diff]
  exact h.ok

lemma Reg.start (hg : Reg 3 g (tx 0 z)) :
    slice g 0 z = value g (Coord.sliceData g 0) z ∧
      slice (pd 0 g) 0 z = rate g (Coord.sliceData g 0) z :=
  let e := start_of_meets hg (.of_forall (Meets.self g))
  ⟨e.1.self_of_nhds, e.2⟩

omit [CauchyAPI] in
private lemma ev_meets (h : ∀ᶠ q in 𝓝 (tx 0 z), Reduced g u d q) :
    ∀ᶠ x in 𝓝 z, Meets g u d x :=
  ((continuousAt_const.tx continuousAt_id).eventually h).mono fun _ hh => hh.meets rfl

lemma equal_jet {v : Met} (hp : p 0 = 0)
    (hu : ∀ᶠ q in 𝓝 p, Reduced g u d q)
    (hv : ∀ᶠ q in 𝓝 p, Reduced g v d q) :
    u p = v p ∧ grad u p = grad v p := by
  have e : tx 0 (sp p) = p := by rw [← hp, tx_sp]
  rw [← e] at hu hv ⊢
  have a := hu.self_of_nhds.reg
  have b := hv.self_of_nhds.reg
  obtain ⟨a₁, a₂⟩ := start_of_meets a (ev_meets hu)
  obtain ⟨b₁, b₂⟩ := start_of_meets b (ev_meets hv)
  exact eq_jet_of_slice a.diff b.diff (a₁.trans b₁.symm) (a₂.trans b₂.symm)

private lemma constrained [SecondAPI] (hu : Reg 3 u (tx 0 z))
    (hm : ∀ᶠ x in 𝓝 z, Meets g u d x) (hd : d.VacAt z) :
    ConstrainedAtΛ 0 (slice (settings g) 0) (slice u 0) (slice (pd 0 u) 0) z := by
  have e : (fun x => (dataH (slice u 0) x, dataK (slice u 0) (slice (pd 0 u) 0) x))
      =ᶠ[𝓝 z] d :=
    (((continuousAt_const.tx continuousAt_id).eventually hu.ev3).and hm).mono
      fun _ hh => hh.1.launch.trans hh.2.data
  rw [ConstrainedAtΛ, dataC_slice _ hu.diff, mul_zero]
  exact ⟨hm.self_of_nhds.ok, (hd.congr e).ham, (hd.congr e).mom⟩

lemma fault_jet [SecondAPI] (hp : p 0 = 0) (hu : ∀ᶠ q in 𝓝 p, Reduced g u d q)
    (hd : ∀ᶠ x in 𝓝 (sp p), d.VacAt x) :
    C (settings g) u p = 0 ∧ grad (C (settings g) u) p = 0 := by
  have e : tx 0 (sp p) = p := by rw [← hp, tx_sp]
  rw [← e] at hu ⊢
  have h := hu.self_of_nhds
  apply vanish_of_constrainedAtΛ (h.reg.metric.of_le (by decide)) h.reg.sliced
    (h.cmp.settings_cd2.of_le (by decide)) h.solves
  filter_upwards [hd, (ev_meets hu).eventually_nhds,
    (continuousAt_const.tx continuousAt_id).eventually h.reg.ev3] with x hx hm hr
  exact constrained hr hm hx

end

/-! ## Tracking differences -/

variable {ι : Type*} {l : Filter ι} {w : ι → ℝ}

/-- Weight multiplied into differences. Require convergence of the reciprocals
(to a finite value, possibly zero). -/
def Weight (l : Filter ι) (w : ι → ℝ) :=
  (∀ᶠ i in l, w i ≠ 0) ∧ ∃ t, Tendsto (fun i => (w i)⁻¹) l (𝓝 t)

lemma weight_one : Weight l (fun _ => 1) :=
  ⟨.of_forall fun _ => one_ne_zero, _, tendsto_const_nhds⟩

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b : ι → E → F} {a₀ : E → F} {x : E}

/-- Little-o comparison: weight times difference tends to zero. -/
def Tracks (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ) (a b : ι → E → F) (x : E) : Prop :=
  TendsCAt k l (fun i y => w i • (b i y - a i y)) 0 x

lemma Tracks.of_le (h : Tracks k l w a b x) {m : ℕ∞ω} (hm : m ≤ k) :
    Tracks m l w a b x := TendsCAt.of_le h hm

lemma Tracks.tends (h : Tracks k l w a b x) (hw : Weight l w)
    (ha : TendsCAt k l a a₀ x) : TendsCAt k l b a₀ x := by
  obtain ⟨h0, t, ht⟩ := hw
  refine (((tendsCAt_const ht).smul h).add ha).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually h0] with y hy
    simp [inv_smul_smul₀ hy]
  · exact .of_forall fun y => by simp

lemma Tracks.congr (h : Tracks k l w a b x) {a' b' : ι → E → F}
    (ha : ∀ᶠ j in l ×ˢ 𝓝 x, a j.1 j.2 = a' j.1 j.2)
    (hb : ∀ᶠ j in l ×ˢ 𝓝 x, b j.1 j.2 = b' j.1 j.2) :
    Tracks k l w a' b' x :=
  TendsCAt.congr h ((ha.and hb).mono fun _ hj => by rw [hj.1, hj.2]) .rfl

lemma tracks_one (ha : TendsCAt k l a a₀ x) (hb : TendsCAt k l b a₀ x) :
    Tracks k l (fun _ => 1) a b x := by
  simpa [Tracks] using! hb.sub ha

/-- Two families with common limit and little-o comparison. -/
structure Pair (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ)
    (a b : ι → E → F) (a₀ : E → F) (x : E) : Prop where
  left : TendsCAt k l a a₀ x
  right : TendsCAt k l b a₀ x
  track : Tracks k l w a b x

namespace Pair
lemma of_le (h : Pair k l w a b a₀ x) {m : ℕ∞ω} (hm : m ≤ k) :
    Pair m l w a b a₀ x :=
  ⟨h.left.of_le hm, h.right.of_le hm, h.track.of_le hm⟩

lemma refl (ha : TendsCAt k l a a₀ x) : Pair k l w a a a₀ x := by
  refine ⟨ha, ha, ?_⟩
  simp only [Tracks, sub_self, smul_zero]
  exact tendsCAt_fixed

lemma prod {c d : ι → E → G} {c₀ : E → G} (ha : Pair k l w a b a₀ x)
    (hc : Pair k l w c d c₀ x) :
    Pair k l w (fun i y => (a i y, c i y)) (fun i y => (b i y, d i y))
      (fun y => (a₀ y, c₀ y)) x :=
  ⟨ha.left.prodMk hc.left, ha.right.prodMk hc.right, TendsCAt.prodMk ha.track hc.track⟩

lemma post [CompleteSpace G] (h : Pair k l w a b a₀ x) {φ : F → G}
    (hp : ContDiffAt ℝ ∞ φ (a₀ x)) (hk : k ≤ ∞) :
    Pair k l w (fun i y => φ (a i y)) (fun i y => φ (b i y)) (fun y => φ (a₀ y)) x := by
  refine ⟨h.left.post (hp.of_le hk), h.right.post (hp.of_le hk), ?_⟩
  have h1 : k + 1 ≤ ∞ := (add_le_add_left hk 1)
  refine (h.left.smul_sub_post h.right h.track hp.tendsCAt h1
    (hk.trans_lt (by decide)).ne).congr (.of_forall fun _ => rfl)
    (.of_forall fun _ => map_zero _)

lemma grad {n : ℕ} {a b : ι → V n → F} {a₀ : V n → F} {x : V n}
    (h : Pair (k+1) l w a b a₀ x) :
    Pair k l w (fun i => grad (a i)) (fun i => grad (b i)) (grad a₀) x := by
  refine ⟨h.left.mid_grad, h.right.mid_grad, (TendsCAt.mid_grad h.track).congr ?_ ?_⟩
  · filter_upwards [h.left.eventually_differentiableAt le_add_self,
      h.right.eventually_differentiableAt le_add_self] with j ha hb
    funext i
    rw [SmoothBranching.grad, pd_fun_const_smul, pd_fun_sub hb ha]
    rfl
  · exact .of_forall fun _ => funext fun _ => by simp [SmoothBranching.grad, pd]

end Pair
end

section
variable {g h : ι → Met} {g₀ : Met}

lemma Pair.christ (hp : Pair (k+1) l w g h g₀ p) (hs : Sliced (g₀ p)) (hk : k ≤ ∞) :
    Pair k l w (fun i => Coord.christ (g i)) (fun i => Coord.christ (h i)) (Coord.christ g₀) p :=
  ((hp.of_le le_self_add).prod hp.grad).post (Coord.contDiffAt_christAlg hs.det_ne) hk

lemma Pair.ricci (hp : Pair (k+1+1) l w g h g₀ p) (hs : Sliced (g₀ p)) (hk : k ≤ ∞) :
    Pair k l w (fun i => Coord.ricci (g i)) (fun i => Coord.ricci (h i)) (Coord.ricci g₀) p := by
  have hc := hp.christ hs (add_le_add_left hk 1)
  let φ (x : T3 4 × (Fin 4 → T3 4)) : Mat 4 4 := Matrix.of fun j l => ∑ i,
    (x.2 i i l j - x.2 l i i j +
      ∑ a, (x.1 i i a * x.1 a l j - x.1 i l a * x.1 a i j))
  have cd : ContDiff ℝ ∞ φ := by
    have c u v t : ContDiff ℝ ∞ (fun x : T3 4 × (Fin 4 → T3 4) => x.1 u v t) :=
      contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_fst u) v) t
    have d i u v t : ContDiff ℝ ∞ (fun x : T3 4 × (Fin 4 → T3 4) => x.2 i u v t) :=
      contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_snd i) u) v) t
    refine contDiff_pi.mpr fun _ => contDiff_pi.mpr fun _ => ?_
    simp only [φ, Matrix.of_apply]
    exact ContDiff.sum fun _ _ =>
      ((d _ _ _ _).sub (d _ _ _ _)).add (ContDiff.sum fun _ _ =>
        ((c _ _ _).mul (c _ _ _)).sub ((c _ _ _).mul (c _ _ _)))
  exact ((hc.of_le le_self_add).prod hc.grad).post cd.contDiffAt hk

lemma Pair.sliceData [SecondAPI] {z : V 3}
    (hp : Pair (k+1) l w g h g₀ (tx 0 z)) (hs : Sliced (g₀ (tx 0 z))) (hk : k ≤ ∞) :
    Pair k l w (fun i => Coord.sliceData (g i) 0) (fun i => Coord.sliceData (h i) 0)
      (Coord.sliceData g₀ 0) z := by
  let φ (x : Mat 4 4 × T3 4) : Mat 3 3 × Mat 3 3 :=
    (sliceMetric x.1, Matrix.of fun i j =>
      -bil x.1 (sliceNormal x.1) (fun a => x.2 a i.succ j.succ))
  have cd : ContDiffAt ℝ ∞ φ (g₀ (tx 0 z), Coord.christ g₀ (tx 0 z)) := by
    have c : ContDiffAt ℝ ∞ Prod.snd (g₀ (tx 0 z), Coord.christ g₀ (tx 0 z)) := contDiffAt_snd
    exact contDiffAt_fst.sliceMetric.prodMk (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (contDiffAt_fst.bil (contDiffAt_fst.sliceNormal hs) (contDiffAt_pi.mpr fun a =>
        contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp c a) i.succ) j.succ)).neg)
  have eq (a : Met) :
      Coord.sliceData a 0 = fun x => φ (a (tx 0 x), Coord.christ a (tx 0 x)) := by
    funext x
    simp only [Coord.sliceData, Coord.second, Coord.acc_tx, φ]
  simp only [eq]
  have t := ((hp.of_le le_self_add).prod (hp.christ hs hk)).post cd hk
  have pre : TendsCAt k l (fun _ => tx 0) (tx 0) z :=
    (contDiffAt_const.tx contDiffAt_id).tendsCAt
  exact ⟨pre.andThen t.left, pre.andThen t.right, pre.andThen t.track⟩

end

/-! ## Input and output conditions for a patch -/

/-- Control of a vacuum comparison metric near `p`. -/
structure Background (k : ℕ∞ω) (l : Filter ι) (g : ι → Met) (g₀ : Met) (p : V 4) : Prop where
  tends : TendsCAt k l g g₀ p
  sliced : Sliced (g₀ p)
  ev : ∀ᶠ j in l ×ˢ 𝓝 p, Reg 3 (g j.1) j.2 ∧ Coord.ricci (g j.1) j.2 = 0

/-- Control of a comparison with a small Ricci error. -/
structure Approx (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ) (g : ι → Met)
    (g₀ : Met) (p : V 4) : Prop where
  tends : TendsCAt k l g g₀ p
  sliced : Sliced (g₀ p)
  ev : ∀ᶠ j in l ×ˢ 𝓝 p, Reg 3 (g j.1) j.2
  error (m : ℕ∞ω) : m + 1 + 1 ≤ k →
    TendsCAt m l (fun i y => w i • Coord.ricci (g i) y) 0 p

structure DataError (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ)
    (g : ι → Met) (d : ι → Data) (z : V 3) : Prop where
  track : Tracks k l w (fun i => Coord.sliceData (g i) 0) d z
  valid : ∀ᶠ j in l ×ˢ 𝓝 z, (d j.1).ValidAt j.2

/-- Patch solver input: convergence of comparison,
Ricci and data errors small even after weighting (valid data). -/
structure Input (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ)
    (g : ι → Met) (g₀ : Met) (d : ι → Data) (p : V 4) : Prop where
  bg : Approx (k+1) l w g g₀ p
  data : p 0 = 0 → DataError k l w g d (sp p)

/-- Patch solver output: reduced solution, tracking comparison. -/
structure Output (k : ℕ∞ω) (l : Filter ι) (w : ι → ℝ)
    (g u : ι → Met) (d : ι → Data) (p : V 4) : Prop where
  track : Tracks k l w g u p
  ev : ∀ᶠ j in l ×ˢ 𝓝 p, Reduced (g j.1) (u j.1) (d j.1) j.2

section
variable {g u : ι → Met} {g₀ : Met} {d : ι → Data} {m : ℕ∞ω}

lemma Background.of_le (h : Background k l g g₀ p) (he : m ≤ k) :
    Background m l g g₀ p :=
  ⟨h.tends.of_le he, h.sliced, h.ev⟩

lemma Background.approx (h : Background k l g g₀ p) : Approx k l w g g₀ p := by
  refine ⟨h.tends, h.sliced, h.ev.mono fun _ hi => hi.1,
    fun _ _ => tendsCAt_fixed.congr ?_ .rfl⟩
  exact h.ev.mono fun _ hi => by rw [hi.2, smul_zero]; rfl

lemma Approx.of_le (h : Approx k l w g g₀ p) (he : m ≤ k) : Approx m l w g g₀ p :=
  ⟨h.tends.of_le he, h.sliced, h.ev, fun i hi => h.error i (hi.trans he)⟩

lemma DataError.of_le (h : DataError k l w g d z) (he : m ≤ k) :
    DataError m l w g d z :=
  ⟨h.track.of_le he, h.valid⟩

lemma Input.of_le (h : Input k l w g g₀ d p) (he : m ≤ k) :
    Input m l w g g₀ d p :=
  ⟨h.bg.of_le (add_le_add_left he _), fun hp => (h.data hp).of_le he⟩

lemma Input.pair (h : Input k l w g g₀ d (tx 0 z)) (hw : Weight l w) :
    Pair k l w (fun i => Coord.sliceData (g i) 0) d (Coord.sliceData g₀ 0) z :=
  let hs := h.bg.tends.sliceData tendsto_const_nhds h.bg.sliced
  let ht := (h.data rfl).track
  ⟨hs, ht.tends hw hs, ht⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.mid_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → V 4 → E} {f₀ : V 4 → E} (h : TendsCAt k l f f₀ (tx 0 z)) :
    TendsCAt k l (fun i => slice (f i) 0) (slice f₀ 0) z :=
  (contDiffAt_const.tx contDiffAt_id).tendsCAt.andThen h

/-- Comparison controls the full reduced-equation launch error. -/
lemma Input.launch [CauchyAPI] (h : Input (k+1) l w g g₀ d (tx 0 z))
    (hw : Weight l w) (hk : k ≤ ∞) :
    Tracks k l w (fun i => slice (g i) 0) (fun i => value (g i) (d i)) z ∧
    Tracks k l w (fun i => slice (pd 0 (g i)) 0) (fun i => rate (g i) (d i)) z := by
  let s i := Coord.sliceData (g i) 0
  let s₀ := Coord.sliceData g₀ 0
  let v₀ := value g₀ s₀
  have hs := h.bg.sliced
  have hv₀ : Sliced (v₀ z) := by
    have e : v₀ z = _ := CauchyAPI.assemble_sliceMetric hs.isSymm
    rw [e]; exact hs
  have hk' : k + 1 ≤ ∞ := add_le_add_left hk 1
  have hp := h.pair hw
  have hr := (h.bg.tends.of_le le_self_add).mid_slice.post
    (g := fun m => m 0) (contDiffAt_pi.mpr (contDiffAt_id.matrix_elem _))
  have hv : Pair (k+1) l w (fun i => value (g i) (s i)) (fun i => value (g i) (d i)) v₀ z :=
    ((Pair.refl hr).prod (hp.post contDiffAt_fst hk')).post
      CauchyAPI.contDiff_assemble.contDiffAt hk'
  have ht := ((h.bg.tends.mid_settings hs).mid_slice).of_le le_self_add
  have hk2 := (hp.post contDiffAt_snd hk').of_le le_self_add
  have h0 : Pair k l w (fun _ _ => (0 : V 4)) _ _ z := Pair.refl tendsCAt_fixed
  have ht' : Pair k l w (fun i => rate (g i) (s i)) (fun i => rate (g i) (d i)) (rate g₀ s₀) z :=
    ((Pair.refl ht).prod ((hv.of_le le_self_add).prod (hv.grad.prod (hk2.prod h0)))).post
      (CauchyAPI.contDiffAt_velocityJet hv₀) hk
  have ev := (tendsto_fst.prodMk
    ((continuousAt_const.tx continuousAt_id).tendsto.comp tendsto_snd)).eventually h.bg.ev
  exact ⟨(hv.track.of_le le_self_add).congr (ev.mono fun _ hi => hi.start.1.symm)
      (.of_forall fun _ => rfl),
    ht'.track.congr (ev.mono fun _ hi => hi.start.2.symm) (.of_forall fun _ => rfl)⟩

/-! ## Patch invariance -/

lemma tends_scale (R : ℝ) (h : TendsCAt k l g g₀ (Static.dil R p)) :
    TendsCAt k l (fun i => scale R (g i)) (scale R g₀) p := by
  simp only [scale_eq_comp]
  exact ((dil_cd R).contDiffAt.tendsCAt.andThen h).post (scaler R).contDiff.contDiffAt

lemma Tracks.scaleMet (R : ℝ) (h : Tracks k l w g u (Static.dil R p)) :
    Tracks k l w (fun i => scale R (g i)) (fun i => scale R (u i)) p := by
  refine (tends_scale R h).congr (.of_forall fun i => ?_) (.of_forall fun y => ?_)
  · simp only [scale_eq_comp, Function.comp_apply, map_smul, map_sub]
  · simp only [scale_eq_comp, Function.comp_apply, Pi.zero_apply, map_zero]

lemma Approx.scale [CurvatureAPI] (hR : 0 < R)
    (h : Approx k l w g g₀ (Static.dil R p)) :
    Approx k l w (fun i => scale R (g i)) (scale R g₀) p := by
  have ev := (tendsto_fst.prodMk
    ((dil_diff R p).continuousAt.tendsto.comp tendsto_snd)).eventually h.ev
  simp only [Function.comp_apply] at ev
  refine ⟨tends_scale R h.tends, sliced_scale hR h.sliced,
    ev.mono fun _ hi => hi.scale hR, fun m hm => ?_⟩
  refine (((dil_cd R).contDiffAt.tendsCAt.andThen (h.error m hm)).post
    (g := fun a => pull a (D R)) (contDiffAt_id.pull contDiffAt_const)).congr ?_
    (.of_forall fun _ => zero_pull _)
  exact ev.mono fun _ hi => by rw [smul_pull, ricci_scale hR (hi.of_le (by decide))]

lemma Tracks.zoom {a b : ι → Data} (R : ℝ) (h : Tracks k l w a b (R • z)) :
    Tracks k l w (fun i => (a i).zoom R) (fun i => (b i).zoom R) z := by
  have hs : ContDiffAt ℝ k (fun x => R • x) z := contDiffAt_id.const_smul R
  have hd := hs.tendsCAt.andThen h
  refine (hd.fst.prodMk (hd.snd.post (contDiffAt_id.const_smul R))).congr
    (.of_forall fun i => Prod.ext rfl ?_) (.of_forall fun y => Prod.ext rfl ?_)
  · simp only [id_eq, Data.zoom, Data.k, Prod.smul_snd, Prod.snd_sub, ← smul_sub]
    exact smul_comm ..
  · exact smul_zero _

lemma DataError.zoom [SecondAPI] (hR : 0 < R)
    (hd : DataError k l w g d (R • z))
    (hg : Approx (k+1) l w g g₀ (Static.dil R (tx 0 z))) :
    DataError k l w (fun i => scale R (g i)) (fun i => (d i).zoom R) z := by
  have hs : ContinuousAt (fun x => R • x) z := continuousAt_id.const_smul R
  refine ⟨(hd.track.zoom R).congr ?_ (.of_forall fun _ => rfl),
    ((tendsto_fst.prodMk (hs.tendsto.comp tendsto_snd)).eventually hd.valid).mono
      fun _ hi => hi.zoom⟩
  have ht := (dil_diff R (tx 0 z)).continuousAt.comp (continuousAt_const.tx continuousAt_id)
  exact ((tendsto_fst.prodMk (ht.tendsto.comp tendsto_snd)).eventually hg.ev).mono
    fun _ hi => (scale_data hR (hi.of_le (by decide))).symm

lemma Input.scale [CurvatureAPI] [SecondAPI] (hR : 0 < R)
    (h : Input k l w g g₀ d (Static.dil R p)) :
    Input k l w (fun i => scale R (g i)) (scale R g₀) (fun i => (d i).zoom R) p := by
  refine ⟨h.bg.scale hR, fun hp => DataError.zoom hR (h.data hp) (g₀ := g₀) ?_⟩
  rw [← hp, tx_sp]
  exact h.bg

lemma Output.scale [CurvatureAPI] [SecondAPI] [Reduction] (hR : 0 < R)
    (h : Output k l w g u d (Static.dil R p)) :
    Output k l w (fun i => scale R (g i)) (fun i => scale R (u i)) (fun i => (d i).zoom R) p :=
  ⟨h.track.scaleMet R,
    ((tendsto_fst.prodMk
      ((dil_diff R p).continuousAt.tendsto.comp tendsto_snd)).eventually h.ev).mono
      fun _ hi => hi.scale hR⟩

end

lemma zoom_inv (hR : 0 < R) (d : Data) : (d.zoom R).zoom R⁻¹ = d := by
  funext z
  simp only [Data.zoom, Data.h, Data.k, smul_inv_smul₀ hR.ne', inv_smul_smul₀ hR.ne']

/-! ## Compact patch solver -/

namespace Patch

local notation "M" => Mat 4 4

variable {ι : Type} {l : Filter ι} {w : ι → ℝ}
  {g : ι → Met} {g₀ : Met}
  {d : ι → Data} {K U : Set (V 4)} {n : ℕ∞ω}

lemma per_settings {f : Met} (hf : PerOn univ f) :
    PerOn univ (settings f) := by
  have hp : PerOn univ (grad f) := PerOn.pi fun i => hf.pd isOpen_univ i
  exact hf.comp₂ hp (fun m dm => target (-gaugePrincipal m dm))

lemma per_F {f : Met} (hf : PerOn univ f) : PerOn univ (FΛ 0 (settings f) f) := by
  refine PerOn.mk fun _ _ _ => ?_
  rw [← FΛ_translate]
  exact FΛ_congr _ (.of_forall fun y => (per_settings hf).add_latt4 trivial _)
    (.of_forall fun y => hf.add_latt4 trivial _)

/-- Periodic comparison. No claim on Ricci error after extending. -/
structure Extended (n : ℕ∞ω) (l : Filter ι) (G : ι → Met) (G₀ : Met) : Prop where
  tends : ∀ p, TendsCAt (n+10+1+1) l G G₀ p
  sliced : ∀ p, Sliced (G₀ p)
  reg : ∀ᶠ i in l, ∀ p, Reg (n+10+1+1) (G i) p
  per : ∀ i, PerOn univ (G i)

/-- Small variation of residual (metric RHS) or of completed data. -/
structure Small {d : ℕ} (n : ℕ∞ω) (l : Filter ι) (w : ι → ℝ)
    (P : (V d → M) → Prop) (e : ι → V d → M) : Prop where
  tends : ∀ z, TendsCAt (n+10) l (fun i x => w i • e i x) 0 z
  cd : ∀ᶠ i in l, ContDiff ℝ n (e i)
  sy : ∀ᶠ i in l, ∀ z, (e i z).IsSymm
  per : ∀ i, P (e i)

private lemma Small.track {d : ℕ} {P : (V d → M) → Prop} {e : ι → V d → M}
    (h : Small n l w P e) (a : ι → V d → M) :
    TendsCOn (n+10) l (fun i => ((w i)⁻¹)⁻¹ • ((a i + e i) - a i)) 0 univ := by
  intro z _
  simp only [inv_inv, add_sub_cancel_left]
  exact h.tends z

variable {G : ι → Met} {G₀ : Met} {e f : ι → V 3 → M}

/-- Apply torus theorem: launch values/rates changed by `e`, `f`,
residual changed by `r`. -/
lemma periodic [Evolution]
    (hw : Weight l w) (h10 : 10 ≤ n) (hn : n ≤ ∞)
    (hG : Extended n l G G₀) (he : Small n l w IsPeriodic e) (hf : Small n l w IsPeriodic f)
    {r : ι → Met} (hr : Small n l w (PerOn univ) r)
    {a b : ℝ} (hab : 0 ∈ Ioo a b) :
    ∃ u : ι → Met,
      (∀ p ∈ slab (Ioo a b), Tracks n l w G u p) ∧
      ∀ᶠ i in l,
        (∀ p ∈ slab (Ioo a b), Reg 3 (u i) p ∧
          FΛ 0 (settings (G i)) (u i) p = FΛ 0 (settings (G i)) (G i) p + r i p) ∧
        slice (u i) 0 = slice (G i) 0 + e i ∧
        slice (pd 0 (u i)) 0 = slice (pd 0 (G i)) 0 + f i := by
  have hn1 : n + 1 ≤ n + 10 + 1 := add_le_add_left le_self_add _
  obtain ⟨hne, c, hc⟩ := hw
  have ht : ∀ᶠ i in l, (w i)⁻¹ ≠ 0 ∧ |(w i)⁻¹| ≤ |c| + 1 :=
    (hne.and (hc.abs.eventually (gt_mem_nhds (lt_add_one _)))).mono
      fun _ h => ⟨inv_ne_zero h.1, h.2.le⟩
  refine (fun hyp => ?_) (Evolution.solve_smooth 0 h10 hn (.inr rfl)
    isOpen_univ (subset_univ _) hab
    (fun p _ => (hG.tends p).mid_settings (hG.sliced p))
    (fun p _ => (hG.tends p).of_le (le_self_add.trans le_self_add))
    (fun p _ => hG.sliced p) ht
    (he.track (fun i => slice (G i) 0))
    (hf.track (fun i => slice (pd 0 (G i)) 0))
    (r := fun i => FΛ 0 (settings (G i)) (G i) + r i) ?_ ?_ ?_ ?_ ?_ ?_)
  · obtain ⟨u, hu, hu'⟩ := hyp
    refine ⟨u, fun p hp => ?_, ?_⟩
    · have hh := hu p hp
      simp only [inv_inv] at hh
      exact hh
    filter_upwards [hu'] with i hi
    obtain ⟨-, cd, s, eq, bot⟩ := hi
    refine ⟨fun p hp => ⟨⟨?_, ?_⟩, eq hp⟩, bot⟩
    · exact (cd.contDiffAt ((isOpen_slab isOpen_Ioo).mem_nhds hp)).of_le
        (le_trans (by decide) h10)
    · exact ((isOpen_slab isOpen_Ioo).eventually_mem hp).mono s
  · exact fun p _ => hr.track (fun i => FΛ 0 (settings (G i)) (G i)) p trivial
  · exact hG.reg.mono fun i hi =>
      ⟨per_settings (hG.per i), fun p _ => ((hi p).settings_cd.of_le hn1).contDiffWithinAt⟩
  · exact hG.reg.mono fun i hi => ⟨hG.per i, fun p _ => (hi p).sliced.isSymm⟩
  · filter_upwards [hG.reg, he.cd, he.sy] with i h cd sy
    refine ⟨(hG.per i 0 trivial).add (he.per i), ContDiff.add ?_ cd,
      fun x => ((h _).sliced.isSymm).add (sy x)⟩
    exact contDiff_iff_contDiffAt.mpr fun x =>
      (((h _).cd.of_le (le_self_add.trans (hn1.trans le_self_add))).comp x
        (contDiffAt_const.tx contDiffAt_id))
  · filter_upwards [hG.reg, hf.cd, hf.sy] with i h cd sy
    refine ⟨((hG.per i).pd isOpen_univ 0 0 trivial).add (hf.per i), ContDiff.add ?_ cd,
      fun x => (pd_symm (h _).metric.eventually_isSymm _).add (sy x)⟩
    exact contDiff_iff_contDiffAt.mpr fun x =>
      ((h _).cd.pd _ (hn1.trans le_self_add)).comp x (contDiffAt_const.tx contDiffAt_id)
  · filter_upwards [hG.reg, hr.cd, hr.sy] with i h cd sy
    refine ⟨(per_F (hG.per i)).add (hr.per i), ContDiffOn.add ?_ cd.contDiffOn,
      fun p _ => (FΛ_symm _ _ (h p).metric.eventually_isSymm).add (sy p)⟩
    exact fun p _ => (FΛ_regular _ ((h p).settings_cd.of_le hn1)
      ((h p).cd.of_le (by
        rw [show (2:ℕ∞ω) = 1+1 from rfl, ← add_assoc]; exact add_le_add_left hn1 1))
      (h p).sliced.det_ne).contDiffWithinAt

/-! ### Wrapping up periodic fields -/

variable {ψ : V 3 → V 3}

/-- Periodize in space by composition, after cutoff. -/
def wrap (ψ : V 3 → V 3) (p : V 4) : V 4 := tx (p 0) (ψ (sp p))

lemma wrap_cd (h : ContDiff ℝ k ψ) : ContDiff ℝ k (wrap ψ) :=
  (contDiff_apply ℝ ℝ _).tx (h.comp contDiff_sp)

lemma wrap_per (h : IsPeriodic ψ) (g : Met) : PerOn univ (g ∘ wrap ψ) :=
  fun t _ => h.comp (fun x => g (tx t x))

def cut (χ : V 4 → ℝ) (g : Met) (p : V 4) :=
  flatten (1 - χ p) (g p)

/-- Equipment for extending from around the compact patch. -/
structure Mask (K U : Set (V 4)) where
  χ : V 4 → ℝ
  χcd : ContDiff ℝ ∞ χ
  floor : Set (V 4)
  compact : IsCompact floor
  off : ∀ p, p ∉ U ∩ floor → χ =ᶠ[𝓝 p] 0
  ψ : V 3 → V 3
  ψcd : ContDiff ℝ ∞ ψ
  per : IsPeriodic ψ
  near : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, χ q = 1 ∧ ψ (sp q) = sp q

namespace Mask
variable (m : Mask K U)

def extend (g : Met) : Met :=
  cut m.χ g ∘ wrap m.ψ

def Near (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p, m.χ q = 1 ∧ m.ψ (sp q) = sp q

lemma ev_near (hp : p ∈ K) : ∀ᶠ q in 𝓝 p, m.Near q :=
  (m.near p hp).eventually_nhds

lemma agree (g : Met) (hp : m.Near p) : m.extend g =ᶠ[𝓝 p] g :=
  hp.mono fun _ h => by
    rw [extend, Function.comp_apply, wrap, h.2, tx_sp, cut, h.1, sub_self, flatten_zero]

lemma cut_off (g : Met) (hp : p ∉ U ∩ m.floor) : cut m.χ g =ᶠ[𝓝 p] fun _ => eta 4 :=
  (m.off p hp).mono fun _ h => by rw [cut, h, Pi.zero_apply, sub_zero, flatten_one]

lemma cut_tends (hk : k ≤ ∞) (hp : p ∈ U → Approx k l w g g₀ p) :
    TendsCAt k l (fun i => cut m.χ (g i)) (cut m.χ g₀) p ∧ Sliced (cut m.χ g₀ p) := by
  by_cases hu : p ∈ U
  · exact ⟨((tendsCAt_fixed.sub (m.χcd.of_le hk).contDiffAt.tendsCAt).prodMk
      (hp hu).tends).post (flatten_smooth.of_le hk).contDiffAt, (hp hu).sliced.flatten _⟩
  have hn : p ∉ U ∩ m.floor := fun h => hu h.1
  refine ⟨tendsCAt_fixed.congr ?_ (m.cut_off _ hn).symm,
    (m.cut_off g₀ hn).self_of_nhds.symm ▸ sliced_eta 4⟩
  filter_upwards [tendsto_snd.eventually (m.off p hn)] with j hj
  simp [cut, hj]

lemma cut_sliced (hp : p ∈ U → Approx k l w g g₀ p) :
    ∀ᶠ j in l ×ˢ 𝓝 p, Sliced (cut m.χ (g j.1) j.2) := by
  by_cases hu : p ∈ U
  · exact (hp hu).ev.mono fun _ h => h.sliced.flatten _
  have hn : p ∉ U ∩ m.floor := fun h => hu h.1
  filter_upwards [tendsto_snd.eventually (m.off p hn)] with j hj
  rw [cut, hj, Pi.zero_apply, sub_zero, flatten_one]
  exact sliced_eta 4

lemma extended (hn : n+10+1+1 < ∞)
    (h : ∀ p ∈ U, Approx (n+10+1+1) l w g g₀ p) :
    Extended n l (fun i => m.extend (g i)) (m.extend g₀) := by
  have cd := wrap_cd (m.ψcd.of_le hn.le)
  have t p := m.cut_tends hn.le (h p)
  refine ⟨fun p => cd.contDiffAt.tendsCAt.andThen (t _).1, fun p => (t _).2,
    ?_, fun i => wrap_per m.per _⟩
  let Good i p := ContDiffAt ℝ (n+10+1+1) (cut m.χ (g i)) p ∧ Sliced (cut m.χ (g i) p)
  have ev : ∀ᶠ i in l, ∀ p ∈ m.floor, Good i p :=
    m.compact.eventually_all fun p _ => ((t p).1.eventually_contDiffAt le_rfl hn.ne).and
      (m.cut_sliced (h p))
  filter_upwards [ev] with i hi
  have hs (p : V 4) : Good i p := by
    by_cases hp : p ∈ m.floor
    · exact hi p hp
    have e := m.cut_off (p := p) (g i) (fun h => hp h.2)
    exact ⟨contDiffAt_const.congr_of_eventuallyEq e, e.self_of_nhds.symm ▸ sliced_eta 4⟩
  exact fun p => ⟨(hs _).1.comp p cd.contDiffAt, .of_forall fun _ => (hs _).2⟩

/-- Cutoff used to extend perturbations. -/
def trim {d : ℕ} (σ : V d → V 4) (e : V d → M) (z : V d) :=
  m.χ (σ z) • e z

def pad (e : V 3 → M) := m.trim (tx 0) e ∘ m.ψ

lemma small_trim {d : ℕ} {σ : V d → V 4} {π : V 4 → V d}
    {e : ι → V d → M} {φ : V d → V d} {P : (V d → M) → Prop}
    (hn : n+10 < ∞) (hw : Weight l w)
    (hσ : ContDiff ℝ (n+10) σ) (hπ : Continuous π) (he : ∀ z, π (σ z) = z)
    (hφ : ContDiff ℝ (n+10) φ) (hP : ∀ f, P (f ∘ φ))
    (h : ∀ z, σ z ∈ U →
      TendsCAt (n+10) l (fun i x => w i • e i x) 0 z ∧
      ∀ᶠ j in l ×ˢ 𝓝 z, (e j.1 j.2).IsSymm) :
    Small n l w P (fun i => m.trim σ (e i) ∘ φ) := by
  have cd : ContDiff ℝ (n+10) (fun z => m.χ (σ z)) :=
    (m.χcd.of_le hn.le).comp hσ
  have off z (hz : σ z ∉ U ∩ m.floor) :
      ∀ᶠ x in 𝓝 z, ∀ i, m.trim σ (e i) x = 0 :=
    (hσ.continuous.continuousAt.eventually (m.off _ hz)).mono fun _ he _ => by
      rw [trim, he, Pi.zero_apply, zero_smul]
  have all z : TendsCAt (n+10) l (fun i x => w i • m.trim σ (e i) x) 0 z ∧
      ∀ᶠ j in l ×ˢ 𝓝 z, (m.trim σ (e j.1) j.2).IsSymm := by
    by_cases hz : σ z ∈ U
    · exact ⟨(cd.contDiffAt.tendsCAt.smul (h z hz).1).congr
        (.of_forall fun _ => smul_comm ..) (.of_forall fun _ => smul_zero _),
        (h z hz).2.mono fun _ hj => hj.smul _⟩
    have ev : ∀ᶠ j in l ×ˢ 𝓝 z, m.trim σ (e j.1) j.2 = 0 :=
      (tendsto_snd.eventually (off z fun h => hz h.1)).mono fun _ hj => hj _
    exact ⟨tendsCAt_fixed.congr (ev.mono fun _ hj => by rw [hj, smul_zero]; rfl) .rfl,
      ev.mono fun _ hj => by rw [hj]; exact Matrix.isSymm_zero⟩
  let Good i z := ContDiffAt ℝ n (m.trim σ (e i)) z ∧ (m.trim σ (e i) z).IsSymm
  have ev : ∀ᶠ i in l, ∀ z ∈ π '' m.floor, Good i z := by
    apply (m.compact.image hπ).eventually_all
    intro z _
    have tr : Tracks (n+10) l w (fun _ => 0) (fun i => m.trim σ (e i)) z := by
      simpa [Tracks] using (all z).1
    exact ((tr.tends hw tendsCAt_fixed).eventually_contDiffAt le_self_add
      ((le_self_add.trans_lt hn).ne)).and (all z).2
  have ev' : ∀ᶠ i in l, ∀ z, Good i z := by
    filter_upwards [ev] with i hi z
    by_cases hz : σ z ∈ m.floor
    · exact hi z (show z ∈ π '' m.floor from ⟨_, hz, he _⟩)
    have eq : m.trim σ (e i) =ᶠ[𝓝 z] fun _ => 0 :=
      (off z (fun h => hz h.2)).mono fun _ hh => hh _
    exact ⟨contDiffAt_const.congr_of_eventuallyEq eq, by rw [eq.self_of_nhds]; exact Matrix.isSymm_zero⟩
  exact ⟨fun z => hφ.contDiffAt.tendsCAt.andThen (all _).1,
    ev'.mono fun _ hi =>
      (contDiff_iff_contDiffAt.mpr fun z => (hi z).1).comp (hφ.of_le le_self_add),
    ev'.mono fun _ hi z => (hi _).2,
    fun _ => hP _⟩

lemma small (hn : n+10 < ∞) (hw : Weight l w)
    (h : ∀ z, tx 0 z ∈ U →
      TendsCAt (n+10) l (fun i x => w i • e i x) 0 z ∧
      ∀ᶠ j in l ×ˢ 𝓝 z, (e j.1 j.2).IsSymm) :
    Small n l w IsPeriodic (fun i => m.pad (e i)) :=
  m.small_trim hn hw (contDiff_const.tx contDiff_id) continuous_sp (sp_tx 0)
    (m.ψcd.of_le hn.le) m.per.comp h

/-- Cancel the residual of the comparison on the patch. -/
def source (g : Met) : Met :=
  m.trim id (-FΛ 0 (settings g) g) ∘ wrap m.ψ

lemma source_eq (hp : m.Near p) (g : Met) :
    m.source g p = -FΛ 0 (settings g) g p := by
  rw [source, Function.comp_apply, wrap, hp.self_of_nhds.2, tx_sp, trim, id_eq,
    hp.self_of_nhds.1, one_smul]
  rfl

lemma small_source [Reduction] (hn : n+10 < ∞) (hw : Weight l w)
    (h : ∀ p ∈ U, Approx (n+10+1+1) l w g g₀ p) :
    Small n l w (PerOn univ) (fun i => m.source (g i)) := by
  refine m.small_trim hn hw contDiff_id continuous_id (fun _ => rfl)
    (wrap_cd (m.ψcd.of_le hn.le)) (wrap_per m.per) (fun p hp => ?_)
  have bg := h p hp
  refine ⟨?_, bg.ev.mono fun _ hi => (FΛ_symm _ _ hi.metric.eventually_isSymm).neg⟩
  refine ((bg.error _ le_rfl).post (contDiffAt_id.const_smul (2:ℝ))).congr
    (bg.ev.mono fun _ hi => ?_) (.of_forall fun _ => smul_zero _)
  rw [id_eq, Pi.neg_apply, residual_neg hi, smul_comm]

def e₀ (g : Met) (d : Data) := value g d - slice g 0

def e₁ (g : Met) (d : Data) := rate g d - slice (pd 0 g) 0

lemma small_both [CauchyAPI] (hn : n+10 < ∞) (hw : Weight l w)
    (h : ∀ p ∈ U, Input (n+10+1) l w g g₀ d p) :
    Small n l w IsPeriodic (fun i => m.pad (e₀ (g i) (d i))) ∧
    Small n l w IsPeriodic (fun i => m.pad (e₁ (g i) (d i))) := by
  have ev z (hz : tx 0 z ∈ U) : ∀ᶠ j in l ×ˢ 𝓝 z,
      Reg 3 (g j.1) (tx 0 j.2) ∧ (d j.1).ValidAt j.2 :=
    ((tendsto_fst.prodMk
      ((continuousAt_const.tx continuousAt_id).tendsto.comp tendsto_snd)).eventually
        (h _ hz).bg.ev).and ((h _ hz).data rfl).valid
  refine ⟨m.small hn hw (fun z hz => ⟨((h _ hz).launch hw hn.le).1, ?_⟩),
    m.small hn hw (fun z hz => ⟨((h _ hz).launch hw hn.le).2, ?_⟩)⟩
  · exact (ev z hz).mono fun _ hh => (CauchyAPI.isSymm_assemble _ hh.2.pos.isHermitian).sub
      hh.1.sliced.isSymm
  · exact (ev z hz).mono fun _ hh => (CauchyAPI.isSymm_velocity _ _ _ hh.2.symm).sub
      (pd_symm hh.1.metric.eventually_isSymm 0)

lemma pad_eq (hp : m.Near (tx 0 z)) (e : V 3 → M) : m.pad e z = e z := by
  obtain ⟨a, b⟩ := hp.self_of_nhds
  rw [sp_tx] at b
  rw [pad, Function.comp_apply, b, trim, a, one_smul]

variable [CauchyAPI]

lemma reduce {g u : Met} {d : Data} (hp : m.Near p)
    (hg : Reg 3 g p)
    (hu : Reg 3 u p) (he : FΛ 0 (settings (m.extend g)) u p =
      FΛ 0 (settings (m.extend g)) (m.extend g) p + m.source g p)
    (h0 : slice u 0 = slice (m.extend g) 0 + m.pad (e₀ g d))
    (h1 : slice (pd 0 u) 0 = slice (pd 0 (m.extend g)) 0 + m.pad (e₁ g d)) :
    Reduced g u d p := by
  have a := m.agree g hp
  have b := settings_congr a
  rw [FΛ_congr _ b (EventuallyEq.refl _ u), FΛ_congr _ b a, m.source_eq hp, add_neg_cancel] at he
  refine ⟨hg, hu, he, fun ht => ?_⟩
  have e : tx 0 (sp p) = p := by rw [← ht, tx_sp]
  rw [← e] at hp hu a
  apply meets_of_start hu
  · rw [h0]
    filter_upwards [(continuousAt_const.tx continuousAt_id).eventually hp.eventually_nhds] with x hx
    change m.Near (tx 0 x) at hx
    rw [Pi.add_apply, m.pad_eq hx, slice, (m.agree g hx).self_of_nhds,
        e₀, Pi.sub_apply, slice, add_sub_cancel]
  · rw [h1, Pi.add_apply, m.pad_eq hp, slice, a.pd_eq, e₁, Pi.sub_apply, slice, add_sub_cancel]

include m in
lemma solve [Reduction] [Evolution] (h10 : 10 ≤ n) (hn : n+10+1+1 < ∞)
    (hw : Weight l w) (hK : IsCompact K) (hs : K ⊆ U)
    (h : ∀ p ∈ U, Input (n+10+1) l w g g₀ d p) :
    ∃ u : ι → Met, ∀ p ∈ K, Output n l w g u d p := by
  have hn' : n+10 < ∞ := le_self_add.trans_lt (le_self_add.trans_lt hn)
  obtain ⟨c, hc⟩ := hK.bddAbove_image (continuous_apply 0).abs.continuousOn
  obtain ⟨r, hr⟩ := exists_gt (max 0 c)
  have hr0 : 0 < r := (max_lt_iff.mp hr).1
  obtain ⟨h0, h1⟩ := m.small_both hn' hw h
  obtain ⟨u, ut, uk⟩ := periodic hw h10 (le_self_add.trans hn'.le)
    (m.extended hn (fun p hp => (h p hp).bg)) h0 h1
    (m.small_source hn' hw fun p hp => (h p hp).bg)
    (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_neg_of_pos hr0, hr0⟩)
  refine ⟨u, fun p hp => ?_⟩
  have pt : p ∈ slab (Ioo (-r) r) :=
    abs_lt.mp ((hc (mem_image_of_mem _ hp)).trans_lt (max_lt_iff.mp hr).2)
  have near := tendsto_snd (f := l) |>.eventually (m.ev_near hp)
  refine ⟨(ut p pt).congr (near.mono fun _ hi => (m.agree _ hi).self_of_nhds)
    (.of_forall fun _ => rfl), ?_⟩
  filter_upwards [near, tendsto_fst.eventually uk, (h p (hs hp)).bg.ev,
    tendsto_snd.eventually ((isOpen_slab isOpen_Ioo).eventually_mem pt)]
      with j hj ukj hg ht
  exact m.reduce hj hg (ukj.1 _ ht).1 (ukj.1 _ ht).2 ukj.2.1 ukj.2.2

end Mask

open Metric

lemma mask (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hb : ∀ p ∈ K, ‖sp p‖ < 1 / 4) : Nonempty (Mask K U) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  obtain ⟨χ, cd, -, on, off⟩ := exists_contDiff_cutoff_of_isClosed hK.isClosed
    (hU.inter (isOpen_ball (x := 0) (ε := r))).isClosed_compl
    (disjoint_compl_right.mono_left (subset_inter hs hr))
  obtain ⟨ψ, per, ψcd, -, eq⟩ := exists_contDiff_periodic_local_id_ball 0
    (show (1:ℝ)/4 < 1/2 by norm_num) (R := 1) zero_lt_one (by norm_num)
  refine ⟨χ, cd, closedBall 0 r, isCompact_closedBall _ _, ?_, ψ, ψcd, per, ?_⟩
  · intro p hp
    have hz : p ∈ (U ∩ ball 0 r)ᶜ := fun hm => hp ⟨hm.1, ball_subset_closedBall hm.2⟩
    exact off.filter_mono (nhds_le_nhdsSet hz)
  intro p hp
  refine (on.filter_mono (nhds_le_nhdsSet hp)).and ?_
  have hz : sp p ∈ ball 0 (1/4) := mem_ball_zero_iff.mpr (hb p hp)
  exact (continuous_sp.continuousAt.eventually (isOpen_ball.eventually_mem hz)).mono
    fun _ h => eq (ball_subset_closedBall h)

variable [Evolution] [Reduction] [CauchyAPI] [SecondAPI] [CurvatureAPI]

/-- Reduced solution on a compact patch, tracking the comparison with a weight.
No causal dependence or constraint hypothesis yet. -/
theorem solve (h10 : 10 ≤ n) (hn : n+10+1+1 < ∞)
    (hw : Weight l w) (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (h : ∀ p ∈ U, Input (n+10+1) l w g g₀ d p) :
    ∃ u : ι → Met, ∀ p ∈ K, Output n l w g u d p := by
  obtain ⟨c, hc⟩ := hK.bddAbove_image continuous_sp.norm.continuousOn
  obtain ⟨R, hR₀, hR⟩ := show ∃ R, 0 < R ∧ 4*c < R by
    simpa only [max_lt_iff] using exists_gt (max 0 (4*c))
  have k' := hK.image (dil_diff R⁻¹).continuous
  have u' := hU.preimage (dil_diff R).continuous
  have hs' : Static.dil R⁻¹ '' K ⊆ Static.dil R ⁻¹' U := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, dil_inv hR₀]
    exact hs hp
  have hb : ∀ p ∈ Static.dil R⁻¹ '' K, ‖sp p‖ < 1 / 4 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Static.sp_dil, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR₀).le,
        inv_mul_lt_iff₀ hR₀]
    have hz : ‖sp p‖ ≤ c := hc (mem_image_of_mem _ hp)
    rarith [hz, hR]
  obtain ⟨m⟩ := mask k' u' hs' hb
  obtain ⟨u, hu⟩ := m.solve h10 hn hw k' hs'
    (fun _ hp => Input.scale hR₀ (h _ hp))
  refine ⟨fun i => scale R⁻¹ (u i), fun p hp => ?_⟩
  simpa only [inv_scale hR₀, zoom_inv hR₀] using
    Output.scale (inv_pos.mpr hR₀) (hu _ (mem_image_of_mem _ hp))

end Patch

end Middle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
