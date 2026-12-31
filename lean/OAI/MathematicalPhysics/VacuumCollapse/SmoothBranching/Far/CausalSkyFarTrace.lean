module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarFrameAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEModePath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Trace and round cuts at Scri

From `SkyEst`. As in CLK W3a:

* Tangential convergence to the trace, retaining exponential shift
  decay and round metric asymptotics.
* Double-null form and positivity persist.
* Extension through Scri; anisotropic control of first derivatives.
* Transport of angles from the remote end (by a regular ODE
  after reparametrization). These are fixed on each generator.
* The flow preserves the screen metric (Lie equation), yielding
  an exactly round cut metric at all times in those labels.

We also give stability of trace and angles for families, for use in the
construction of the past exterior chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter Topology _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open Sky

namespace SkyChart

/-- Tangential variables in a stereo patch. -/
structure InPatch (T : ℝ) (z : V 3) : Prop where
  time : z 0 < T
  ang : ‖sp z‖ < 2

variable {T : ℝ} {a : V 3}

theorem InPatch.eventually (ha : InPatch T a) : ∀ᶠ z in 𝓝 a, InPatch T z := by
  filter_upwards [
    (continuous_apply _).continuousAt.eventually (gt_mem_nhds ha.time),
    continuous_sp.norm.continuousAt.eventually (gt_mem_nhds ha.ang)]
    with z h₁ h₂ using ⟨h₁, h₂⟩

def row {E : Type*} (F : V 4 → E) (z : ℝ × V 3) : E :=
  F (tx z.1 z.2)

/-- Local trace of the metric. -/
def boundary (b : Bool) (h : V 4 → Mat 4 4) : V 3 → Mat 4 4 :=
  tr (row (localMetric b h))

def shift (b : Bool) (h : V 4 → Mat 4 4) : V 3 → V 2 :=
  bsh ∘ boundary b h

def screen (b : Bool) (h : V 4 → Mat 4 4) : V 3 → Mat 2 2 :=
  σ ∘ boundary b h

theorem fderiv_row {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} {p : ℝ × V 3}
    (hf : DifferentiableAt ℝ f (tx p.1 p.2)) :
    fderiv ℝ (row f) p (1, 0) = pd 0 f (tx p.1 p.2) := by
  have e := (hf.hasFDerivAt.comp (f := txCLE 3) p (txCLE 3).hasFDerivAt).fderiv
  change fderiv ℝ (row f) p = _ at e
  rw [e]
  change fderiv ℝ f _ (tx 1 0) = _
  rw [tx_single_zero]
  rfl

theorem traceBound_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} {p : ℝ × V 3} {k : ℕ} {C : ℝ} {sing : Bool}
    (hc : ContDiffAt ℝ (k+1 : ℕ) f (tx p.1 p.2))
    (hj : jnorm (k+1) (f ∘ tx p.1) p.2 ≤ C)
    (hn : scale sing p.1 * ‖pd 0 f (tx p.1 p.2)‖ ≤ C) :
    TraceBound sing k (row f) p C := by
  rw [Nat.cast_add, Nat.cast_one] at hc
  have hd := hc.differentiableAt (by simp)
  refine ⟨hd.comp (f := txCLE 3) p (txCLE 3).differentiableAt,
    hc.comp p.2 (contDiffAt_const.tx contDiffAt_id), hj, ?_⟩
  rwa [fderiv_row hd]

section
variable {k : WithTop ℕ∞}

theorem cd_f : ContDiff ℝ k f :=
  contDiff_id.matrix_elem ..

theorem cd_σ : ContDiff ℝ k σ :=
  contDiff_matrix.mpr fun _ _ => contDiff_id.matrix_elem ..

theorem cd_bsh {m : Mat 4 4} (h : (σ m).det ≠ 0) : ContDiffAt ℝ k bsh m := by
  have hrow : ContDiff ℝ k (fun m : Mat 4 4 => m 1) :=
    contDiff_pi.mpr fun _ => contDiff_id.matrix_elem ..
  exact ((cd_σ.contDiffAt.matrix_inv h).matrix_mulVec hrow.sp.sp.contDiffAt).neg

theorem cd_pull {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {A B : X → Mat 4 4} (hA : ContDiffAt ℝ k A x) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (fun x => pull (A x) (B x)) x :=
  (hB.matrix_transpose.matrix_mul hA).matrix_mul hB

end
end SkyChart

open SkyChart

namespace SkyEst

variable {k : ℕ} {G T C : ℝ} {h : V 4 → Mat 4 4} {a : V 3} {Y : ℝ}

theorem shape (H : SkyEst k h G T C) (b : Bool) (hY : Y ∈ Ioo 0 G) (ha : InPatch T a) :
    Shape (localMetric b h (tx Y a)) Y :=
  dn_iff_shape.mp (H.dn _ (sp_stereo_ne_zero _ _) hY (by rw [t_stereo]; exact ha.time))

theorem cd_localMetric (H : SkyEst k h G T C) (b : Bool)
    (hY : Y ∈ Ioo 0 G) (ha : InPatch T a) :
    ContDiffAt ℝ k (localMetric b h) (tx Y a) :=
  cd_pull ((H.cd (stereo b (tx Y a)) (sp_stereo_ne_zero _ _) hY
    (by rw [t_stereo]; exact ha.time)).comp _ (contDiff_stereo b).contDiffAt)
    ((contDiff_stereo b).contDiffAt.jacmat (le_refl (↑k+1 : WithTop ℕ∞)))

theorem patch (H : SkyEst k h G T C) (b : Bool)
    (hY : Y ∈ Ioo 0 G) (ha : InPatch T a) :
    SkyEstAt k (localMetric b h) (tx Y a) C :=
  H.bounds b _ hY ha.time (by rw [sp_tx]; exact ha.ang)

variable (H : SkyEst (k+1) h G T C) (b : Bool)
include H

theorem evt_height : ∀ᶠ y in 𝓝[>] (0:ℝ), y ∈ Ioo 0 G :=
  Ioo_mem_nhdsGT H.G_pos

theorem trace_bound (hY : Y ∈ Ioo 0 G) (ha : InPatch T a) :
    TraceBound true k (row (localMetric b h)) (Y,a) C := by
  have hb := H.patch b hY ha
  refine traceBound_of (H.cd_localMetric b hY ha) ?_ ?_
  · simpa only [sp_tx, tx_zero] using hb.jet
  · simpa only [tx_zero, scale, ↓reduceIte, abs_of_pos hY.1] using hb.normal

theorem trace_data (ha : InPatch T a) :
    TraceData true k (row (localMetric b h)) a :=
  ⟨C, H.C_pos.le, ((tendsto_fst.eventually H.evt_height).and
    (tendsto_snd.eventually ha.eventually)).mono fun _ hp =>
    H.trace_bound b hp.1 hp.2⟩

theorem boundary_tends (ha : InPatch T a) :
    TendsCAt k (𝓝[>] 0) (fun Y => localMetric b h ∘ tx Y) (boundary b h) a :=
  (H.trace_data b ha).tends

theorem boundary_lim (ha : InPatch T a) :
    Tendsto (fun Y => localMetric b h (tx Y a)) (𝓝[>] 0) (𝓝 (boundary b h a)) :=
  (H.trace_data b ha).tendsto

theorem screen_lim (ha : InPatch T a) :
    Tendsto (fun Y => σ (localMetric b h (tx Y a))) (𝓝[>] 0) (𝓝 (screen b h a)) :=
  (cd_σ (k := 0)).continuous.continuousAt.tendsto.comp (H.boundary_lim b ha)

theorem det (ha : InPatch T a) : C⁻¹ ≤ (screen b h a).det :=
  ge_of_tendsto ((contDiff_det (k := 0)).continuous.continuousAt.tendsto.comp (H.screen_lim b ha))
    (H.evt_height.mono fun _ hY => (H.patch b hY ha).det)

theorem boundary_det (ha : InPatch T a) : (σ (boundary b h a)).det ≠ 0 :=
  ((inv_pos.mpr H.C_pos).trans_le (H.det b ha)).ne'

theorem shift_tends (ha : InPatch T a) :
    TendsCAt k (𝓝[>] 0) (fun Y => bsh ∘ localMetric b h ∘ tx Y) (shift b h) a :=
  (H.boundary_tends b ha).post (cd_bsh (H.boundary_det b ha))

omit H in
private theorem posDef_limit {n : ℕ} {A : ℝ → Mat n n} {g : Mat n n}
    (h : Tendsto A (𝓝[>] 0) (𝓝 g))
    (hp : ∀ᶠ Y in 𝓝[>] (0:ℝ), (A Y).PosDef)
    (hd : g.det ≠ 0) :
    g.PosDef := by
  have hb (v w : V n) : Tendsto (fun Y => bil (A Y) v w) (𝓝[>] 0) (𝓝 (bil g v w)) :=
    h.bil tendsto_const_nhds tendsto_const_nhds
  have hs : g.IsSymm := isSymm_iff_bil.mpr fun v w =>
    tendsto_nhds_unique_of_eventuallyEq (hb v w) (hb w v)
      (hp.mono fun _ h => h.isSymm.bil_comm v w)
  have hnn (v) : 0 ≤ bil g v v :=
    ge_of_tendsto (hb v v) (hp.mono fun _ h => h.bil_nonneg v)
  refine posDef_iff_bil.mpr ⟨hs, fun v hv => (hnn v).lt_of_ne fun he => ?_⟩
  let w := g⁻¹ *ᵥ v
  have hp : 0 < v ⬝ᵥ v := (rad_sq v) ▸ sq_pos_of_pos (rad_pos_iff.mpr hv)
  let t := (bil g w w + 1) / (2 * (v ⬝ᵥ v))
  have ht : t * (2 * (v ⬝ᵥ v)) = bil g w w + 1 :=
    div_mul_cancel₀ _ (mul_pos zero_lt_two hp).ne'
  have h := hnn (t • v - w)
  rw [bil_sub_self hs, bil_smul_smul, bil_smul_left, bil_raise_right hd, ← he] at h
  linarith only [h, ht]

theorem boundary_posDef (ha : InPatch T a) :
    (σ (boundary b h a)).PosDef :=
  posDef_limit (H.screen_lim b ha)
    (H.evt_height.mono fun _ hY => (H.shape b hY ha).posDef) (H.boundary_det b ha)

theorem lapse_lim (ha : InPatch T a) :
    Tendsto (fun Y => f (localMetric b h (tx Y a))) (𝓝[>] 0) (𝓝 (f (boundary b h a))) :=
  (cd_f (k := 0)).continuous.continuousAt.tendsto.comp (H.boundary_lim b ha)

theorem lapse_bounds (ha : InPatch T a) :
    f (boundary b h a) ∈ Icc C⁻¹ C := by
  refine isClosed_Icc.mem_of_tendsto (H.lapse_lim b ha) ?_
  filter_upwards [H.evt_height] with Y hY
  have hj := (H.patch b hY ha).jet
  rw [tx_zero, sp_tx] at hj
  refine ⟨(H.patch b hY ha).lapse, ?_⟩
  calc f (localMetric b h (tx Y a))
      ≤ ‖localMetric b h (tx Y a) 0 1‖ := le_abs_self _
    _ ≤ ‖localMetric b h (tx Y a)‖ := Matrix.norm_entry_le_entrywise_sup_norm ..
    _ ≤ C := ((norm_le_jnorm (k+1) (localMetric b h ∘ tx Y) a).trans hj)

theorem boundary_shape (ha : InPatch T a) :
    Shape (boundary b h a) 0 := by
  refine ⟨(inv_pos.mpr H.C_pos).trans_le (H.lapse_bounds b ha).1,
    H.boundary_posDef b ha, ?_⟩
  intro v w
  have hy : Tendsto (fun y => y) (𝓝[>] 0) (𝓝 (0:ℝ)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have n (v : V 4) : Tendsto (fun Y : ℝ => v 0 + Y * v 1) (𝓝[>] 0) (𝓝 (v 0 + 0 * v 1)) :=
    tendsto_const_nhds.add (hy.mul tendsto_const_nhds)
  have s (v : V 4) : Tendsto (fun Y =>
      sp (sp v) - v 1 • bsh (localMetric b h (tx Y a))) (𝓝[>] 0)
      (𝓝 (sp (sp v) - v 1 • bsh (boundary b h a))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.smul ((H.shift_tends b ha).tendsto_apply tendsto_const_nhds))
  exact tendsto_nhds_unique_of_eventuallyEq
    ((H.boundary_lim b ha).bil tendsto_const_nhds tendsto_const_nhds)
    (((H.lapse_lim b ha).mul ((tendsto_const_nhds.mul (n w)).add
      ((n v).mul tendsto_const_nhds))).add ((H.screen_lim b ha).bil (s v) (s w)))
    (H.evt_height.mono fun _ hY => (H.shape b hY ha).bil_eq v w)

omit H in
private theorem tends_weight (C t : ℝ) :
    Tendsto (fun Y => C * (√Y + Real.exp (t / 2))) (𝓝[>] 0) (𝓝 (C * Real.exp (t / 2))) := by
  have hy : Tendsto (fun y => y) (𝓝[>] 0) (𝓝 (0:ℝ)) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa only [Real.sqrt_zero, zero_add] using tendsto_const_nhds (x := C) |>.mul
    (hy.sqrt.add (tendsto_const_nhds (x := Real.exp (t / 2))))

theorem boundary_round (ha : InPatch T a) :
    ‖screen b h a - sph.factor (sp a) ^ 2 • (1 : Mat 2 2)‖ ≤ C * Real.exp (a 0 / 2) := by
  have ht := tends_weight C (a 0)
  refine le_of_tendsto_of_tendsto ((H.screen_lim b ha).sub tendsto_const_nhds).norm ht ?_
  filter_upwards [H.evt_height] with Y hY
  have h := (H.patch b hY ha).round
  rw [sp_tx] at h
  exact h

theorem shift_bound (ha : InPatch T a) :
    jnorm k (shift b h) a ≤ C * Real.exp (a 0 / 2) := by
  have ht := tends_weight C (a 0)
  refine le_of_tendsto_of_tendsto (((H.shift_tends b ha).tendsto_jnorm le_rfl).comp
    (tendsto_id.prodMk tendsto_const_nhds)) ht ?_
  filter_upwards [H.evt_height] with Y hY
  have h := (H.patch b hY ha).shift
  rw [sp_tx] at h
  exact (jnorm_mono (Nat.le_succ k)).trans h

theorem cd_shift_local (hY : Y ∈ Ioo 0 G) (ha : InPatch T a) :
    ContDiffAt ℝ (k+1 : ℕ) (bsh ∘ localMetric b h) (tx Y a) :=
  (cd_bsh (H.shape b hY ha).posDef.det_ne).comp _ (H.cd_localMetric b hY ha)

omit H in
private theorem tends_fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hk : 1 ≤ k)
    {g : V 4 → F} {g₀ : V 3 → F} {v : ℝ → V 3} {v₀ : V 3}
    (ht : TendsCAt k (𝓝[>] 0) (fun Y => g ∘ tx Y) g₀ a)
    (hd : ∀ᶠ Y in 𝓝[>] 0, ContDiffAt ℝ (k+1 : ℕ) g (tx Y a))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀)) :
    Tendsto (fun Y => fderiv ℝ g (tx Y a) (tx 0 (v Y))) (𝓝[>] 0) (𝓝 (fderiv ℝ g₀ a v₀)) := by
  have hl := (ht.tendsto_fderiv (by exact_mod_cast hk)).comp
    (tendsto_id.prodMk tendsto_const_nhds)
  refine ((continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hl.prodMk_nhds hv)).congr' ?_
  filter_upwards [hd] with Y hY
  change fderiv ℝ (g ∘ tx Y) a (v Y) = _
  rw [fderiv_comp _ (hY.differentiableAt (by simp))
    ((differentiableAt_const Y).tx differentiableAt_id),
    ContinuousLinearMap.comp_apply, ← jacmat_mulVec, jacmat_tx_mulVec]

/-- On Scri, the screen metric is preserved under the generator flow. -/
theorem boundary_lie (hk : 1 ≤ k) (ha : InPatch T a) (v w : V 2) :
    bil (fderiv ℝ (screen b h) a (tx 1 (shift b h a))) v w +
    bil (screen b h a) (fderiv ℝ (shift b h) a (tx 0 v)) w +
    bil (screen b h a) v (fderiv ℝ (shift b h) a (tx 0 w)) = 0 := by
  have he := H.tendsto_lie b (a 0) (sp a) ha.time ha.ang v w
  simp only [tx_sp] at he
  have hs := H.shift_tends b ha
  have hs' (v : V 2) := tends_fderiv_slice hk (g := bsh ∘ localMetric b h) hs
    (H.evt_height.mono fun _ hY => H.cd_shift_local b hY ha)
    (tendsto_const_nhds (x := tx 0 v))
  have hv := (txCLE 2).continuous.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1:ℝ))).prodMk_nhds (hs.tendsto_apply tendsto_const_nhds))
  have hd := tends_fderiv_slice hk (g := σ ∘ localMetric b h)
    ((H.boundary_tends b ha).post cd_σ.contDiffAt)
    (H.evt_height.mono fun _ hY => cd_σ.contDiffAt.comp _ (H.cd_localMetric b hY ha)) hv
  have hc := H.screen_lim b ha
  exact tendsto_nhds_unique (((hd.bil tendsto_const_nhds tendsto_const_nhds).add
    (hc.bil (hs' v) tendsto_const_nhds)).add (hc.bil tendsto_const_nhds (hs' w))) he

end SkyEst

/-! ### Stability from pointwise convergence in the interior -/

variable {ι : Type*}

/-- Family with uniform estimates, converging pointwise in the interior
(it suffices to have convergence on the patches used). -/
structure SkyFamily (k : ℕ) (l : Filter ι) (h : ι → V 4 → Mat 4 4)
    (h₀ : V 4 → Mat 4 4) (G T C : ℝ) : Prop where
  limit : SkyEst k h₀ G T C
  eventually : ∀ᶠ i in l, SkyEst k (h i) G T C
  tends (b : Bool) {a : V 3} {Y : ℝ} : Y ∈ Ioo 0 G → InPatch T a →
    Tendsto (fun i => localMetric b (h i) (tx Y a)) l (𝓝 (localMetric b h₀ (tx Y a)))

theorem SkyEst.family {k : ℕ} {G T C : ℝ} {h : V 4 → Mat 4 4}
    (H : SkyEst k h G T C) (l : Filter ι) :
    SkyFamily k l (fun _ => h) h G T C :=
  ⟨H, Eventually.of_forall fun _ => H, by intros; exact tendsto_const_nhds⟩

namespace SkyFamily

variable {k : ℕ} {G T C : ℝ} {h : ι → V 4 → Mat 4 4} {h₀ : V 4 → Mat 4 4}
  {a : V 3} {l : Filter ι} (H : SkyFamily (k+1) l h h₀ G T C)

include H

theorem boundary_tends (b : Bool) (ha : InPatch T a) :
    TendsCAt k l (fun i => boundary b (h i)) (boundary b h₀) a := by
  have he : ∀ᶠ p in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 a, p.1 ∈ Ioo 0 G ∧ InPatch T p.2 :=
    (tendsto_fst.eventually H.limit.evt_height).and (tendsto_snd.eventually ha.eventually)
  refine (H.limit.trace_data b ha).tends_tr (g := fun i => row (localMetric b (h i)))
    H.limit.C_pos.le ?_ (he.mono fun _ hp => H.tends b hp.1 hp.2)
  filter_upwards [tendsto_fst.eventually H.eventually, tendsto_snd.eventually he]
    with _ Hi hp using Hi.trace_bound b hp.1 hp.2

theorem shift_tends (b : Bool) (ha : InPatch T a) :
    TendsCAt k l (fun i => shift b (h i)) (shift b h₀) a :=
  (H.boundary_tends b ha).post (cd_bsh (H.limit.boundary_det b ha))

end SkyFamily

/-! ### Coordinate description of the extension -/

namespace SkyChart
open _root_.Matrix

theorem stereo_tx (b : Bool) (s y : ℝ) (a : V 3) :
    tx y (sp (stereo b (tx s a))) = stereo b (tx y a) := by
  rw [sp_stereo]
  rfl

theorem jac_stereo_tx (b : Bool) (s y : ℝ) (a : V 3) :
    jacmat (stereo b) (tx s a) = jacmat (stereo b) (tx y a) := by
  have e (r : ℝ) : (fun z => stereo b (z + tx r 0)) =
      fun z => stereo b z + tx r 0 := by
    funext z
    unfold stereo
    rw [← tx_add, sp_add, sp_tx, add_zero, add_zero]
    change tx (z 0 + r) (Real.exp (-(z 1 + 0)) • _) = _
    rw [add_zero]
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [jacmat_mulVec, jacmat_mulVec,
      show tx s a = tx y a + tx (s - y) 0 by rw [← tx_add, add_sub_cancel, add_zero],
      ← fderiv_comp_add_right, e, fderiv_add_const]

def frozen (b : Bool) (h : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  boundary b h (sp z) + (2 * z 0 * f (boundary b h (sp z))) •
    vecMulVec (Pi.single 1 1) (Pi.single 1 1)

theorem frozen_zero (b : Bool) (h : V 4 → Mat 4 4) (a : V 3) :
    frozen b h (tx 0 a) = boundary b h a := by
  rw [frozen, tx_zero, sp_tx, mul_zero, zero_mul, zero_smul, add_zero]

theorem pull_dt_sq (b : Bool) (z : V 4) :
    pull (vecMulVec (dt (stereo b z)) (dt (stereo b z))) (jacmat (stereo b) z) =
      vecMulVec (Pi.single 1 1) (Pi.single 1 1) := by
  refine bil_ext fun v w => ?_
  rw [bil_pull, bil_vecMulVec, dt_jac_stereo, dt_jac_stereo,
    bil_vecMulVec, single_one_dotProduct, single_one_dotProduct]

theorem pullBack (b : Bool) (h : V 4 → Mat 4 4) (z : V 4) :
    pull (localMetric b h z) (jacmat (stereo b) z)⁻¹ = h (stereo b z) :=
  pull_pull_inv _ (det_stereo_ne _ _)

end SkyChart

namespace SkyEst

variable {k : ℕ} {G T C : ℝ} {h : V 4 → Mat 4 4} {a : V 3} {Y : ℝ}
  (H : SkyEst (k+1) h G T C) (b : Bool)
include H

theorem dn_local (hY : Y ∈ Ioo 0 G) (ha : InPatch T a) :
    DN (h (stereo b (tx Y a))) (stereo b (tx Y a)) :=
  dn_iff_shape.mpr (H.shape b hY ha)

theorem faceMetric_stereo (ha : InPatch T a) (Y : ℝ) :
    faceMetric h (sp (stereo b (tx Y a))) =
      pull (boundary b h a) (jacmat (stereo b) (tx Y a))⁻¹ := by
  refine Tendsto.limUnder_eq
    (((H.boundary_lim b ha).pull tendsto_const_nhds).congr' ?_)
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [jac_stereo_tx b Y s, pullBack, stereo_tx]

theorem faceLapse_stereo (ha : InPatch T a) (Y : ℝ) :
    faceLapse h (sp (stereo b (tx Y a))) = f (boundary b h a) := by
  refine Tendsto.limUnder_eq ((H.lapse_lim b ha).congr' ?_)
  filter_upwards [H.evt_height] with s hs
  rw [stereo_tx, (H.dn_local b hs ha).lapse_stereo]

theorem extension (ha : InPatch T a) (Y : ℝ) :
    localMetric b (hExt h) (tx Y a) =
    if 0 < Y then localMetric b h (tx Y a) else frozen b h (tx Y a) := by
  unfold localMetric Coord.pullback
  rw [hExt, stereo_zero, tx_zero]
  split
  · rfl
  · rw [H.faceMetric_stereo b ha, H.faceLapse_stereo b ha, add_pull,
      pull_inv_pull _ (det_stereo_ne _ _), smul_pull, pull_dt_sq, frozen, sp_tx, tx_zero]

theorem at_face (ha : InPatch T a) :
    localMetric b (hExt h) (tx 0 a) = boundary b h a :=
  (H.extension b ha 0).trans ((ite_eq_right (lt_irrefl _)).trans (frozen_zero ..))

theorem frozen_shape (ha : InPatch T a) (Y : ℝ) :
    Shape (frozen b h (tx Y a)) Y ∧ bsh (frozen b h (tx Y a)) = shift b h a := by
  have hs := H.boundary_shape b ha
  have he (v w) :
      bil (frozen b h (tx Y a)) v w =
        form Y (f (boundary b h a)) (σ (boundary b h a)) (bsh (boundary b h a)) v w := by
    rw [frozen, tx_zero, sp_tx, add_bil, smul_bil, bil_vecMulVec,
      single_one_dotProduct, single_one_dotProduct, hs.bil_eq, form, form]
    ring
  have := shape_of_form hs.f_pos hs.posDef he
  exact ⟨this.1, this.2.2.2⟩

theorem extension_dn (ha : InPatch T a) (hY : Y < G) :
    DN (hExt h (stereo b (tx Y a))) (stereo b (tx Y a)) := by
  rw [dn_iff_shape, H.extension b ha]
  split
  · exact H.shape b ⟨by assumption, hY⟩ ha
  · exact (H.frozen_shape b ha Y).1

theorem lapse_face (ha : InPatch T a) :
    let x := stereo b (tx 0 a)
    lapse (hExt h x) x = f (boundary b h a) := by
  dsimp only
  rw [(H.extension_dn b ha H.G_pos).lapse_stereo, H.at_face b ha]

omit H in
theorem cover {x : V 4} (hx : sp x ≠ 0) (ht : t x < T) :
    ∃ (b : Bool) (a : V 3), InPatch T a ∧ stereo b (tx (x 0) a) = x := by
  obtain ⟨b, z, rfl, hz⟩ := stereo_cover hx
  rw [t_stereo] at ht
  refine ⟨b, sp z, ⟨ht, hz.trans_lt (by norm_num)⟩, ?_⟩
  rw [stereo_zero, tx_sp]

omit H in
theorem cover_face {x : V 4} (hx : x ∈ face T) :
    ∃ (b : Bool) (a : V 3), InPatch T a ∧ stereo b (tx 0 a) = x :=
  hx.2.1 ▸ cover hx.1 hx.2.2

theorem extension_dn_cart {x : V 4} (hx : x ∈ through G T) : DN (hExt h x) x := by
  obtain ⟨b, a, ha, e⟩ := cover hx.1 hx.2.2
  rw [← e]
  exact H.extension_dn b ha hx.2.1

theorem lapse_bounds_cart {x : V 4} (hx : x ∈ face T) :
    lapse (hExt h x) x ∈ Icc C⁻¹ C := by
  obtain ⟨b, a, ha, rfl⟩ := cover_face hx
  rw [H.lapse_face b ha]
  exact H.lapse_bounds b ha

theorem cd_frozen (ha : InPatch T a) (Y : ℝ) :
    ContDiffAt ℝ k (frozen b h) (tx Y a) := by
  have hb : ContDiffAt ℝ k (boundary b h ∘ sp) (tx Y a) :=
    ContDiffAt.comp _ (by rw [sp_tx]; exact (H.boundary_tends b ha).contDiffAt)
      contDiff_sp.contDiffAt
  exact hb.add (((contDiffAt_const.mul (contDiff_apply ..).contDiffAt).mul
    (cd_f.contDiffAt.comp _ hb)).smul contDiffAt_const)

theorem cd_localMetric_neg (ha : InPatch T a) (hY : Y < 0) :
    ContDiffAt ℝ k (localMetric b (hExt h)) (tx Y a) := by
  refine (H.cd_frozen b ha Y).congr_of_eventuallyEq ?_
  have hs : InPatch T (sp (tx Y a)) := by rwa [sp_tx]
  have hy : tx Y a 0 < 0 := hY
  filter_upwards [continuous_sp.continuousAt.eventually hs.eventually,
    (continuous_apply _).continuousAt.eventually (gt_mem_nhds hy)] with z hz hy
  have h := H.extension b hz (z 0)
  rwa [ite_eq_right hy.not_gt, tx_sp] at h

omit H in
theorem invJac_cd (z : V 4) :
    ContDiffAt ℝ k (fun z => (jacmat (stereo b) z)⁻¹) z :=
  ((contDiff_stereo b).contDiffAt.jacmat le_rfl).matrix_inv (det_stereo_ne _ _)

omit H in
theorem cd_of_stereo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V 4 → F} {z : V 4} (h : ContDiffAt ℝ k (g ∘ stereo b) z) :
    ContDiffAt ℝ k g (stereo b z) := by
  have hc := stereo_mem b z
  refine (ContDiffAt.comp _ (g := g ∘ stereo b) (by rwa [toStereo_stereo])
    (contDiffAt_toStereo hc)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_stereoDom b).mem_nhds hc] with x hx
  rw [Function.comp_apply, Function.comp_apply, stereo_toStereo hx]

theorem cd_off {x : V 4} (hx : x ∈ through G T) (hY : x 0 ≠ 0) :
    ContDiffAt ℝ k (hExt h) x := by
  rcases hY.lt_or_gt with hY | hY
  · obtain ⟨b, a, ha, e⟩ := cover hx.1 hx.2.2
    rw [← e]
    refine cd_of_stereo b ((cd_pull (H.cd_localMetric_neg b ha hY)
      (invJac_cd b _)).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun z => (pullBack ..).symm
  · have hd := H.cd _ hx.1 ⟨hY, hx.2.1⟩ hx.2.2
    refine (hd.congr_of_eventuallyEq ?_).of_le (by exact_mod_cast Nat.le_succ k)
    exact ((continuous_apply _).continuousAt.eventually (lt_mem_nhds hY)).mono
      fun _ hy => hExt_pos hy

/-! ### Anisotropic control -/

local notation "axis" => (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : V 4 → F} {sing : Bool}
omit H

theorem half_of_row (hg : HalfAt sing (ContinuousLinearMap.fst ℝ ℝ (V 3)) (row g) (0, a)) :
    HalfAt sing axis g (tx 0 a) := by
  let s (x : V 4) : ℝ × V 3 := (x 0, sp x)
  have se : s (tx 0 a) = (0, a) := by unfold s; rw [tx_zero, sp_tx]
  rw [← se] at hg
  have hd : ContDiffAt ℝ 1 s (tx 0 a) :=
    (contDiff_apply ..).contDiffAt.prodMk contDiff_sp.contDiffAt
  refine (hg.pre (s := axis) hd rfl (ρ := fun _ => 1) contDiffAt_const one_ne_zero
    (Eventually.of_forall fun x => (one_mul (x 0)).symm)).congr ?_
  exact Eventually.of_forall fun x => (congrArg g (tx_sp x)).symm

theorem half_of_stereo {z : V 4} (hz : z 0 = 0) (hg : HalfAt sing axis (g ∘ stereo b) z) :
    HalfAt sing axis g (stereo b z) := by
  have hc := stereo_mem b z
  rw [← toStereo_stereo b z] at hg
  refine (hg.pre (s := axis) (contDiffAt_toStereo hc) hz
    (ρ := fun _ => 1) contDiffAt_const one_ne_zero
    (Eventually.of_forall fun x => (one_mul (x 0)).symm)).congr ?_
  filter_upwards [(isOpen_stereoDom b).mem_nhds hc] with x hx
  rw [Function.comp_apply, Function.comp_apply, stereo_toStereo hx]

end

theorem half_localMetric (hk : 1 ≤ k) (ha : InPatch T a) :
    HalfAt true axis (localMetric b (hExt h)) (tx 0 a) := by
  have hk : ContDiffAt ℝ 1 (row (frozen b h)) (0, a) :=
    ((H.cd_frozen b ha 0).of_le (by exact_mod_cast hk)).comp _
      (f := txCLE 3) (txCLE 3).contDiff.contDiffAt
  refine half_of_row ((H.trace_data b ha).half hk ?_ (frozen_zero ..))
  filter_upwards [continuousAt_snd.eventually ha.eventually] with _ ha using H.extension b ha _

theorem half (hk : 1 ≤ k) {x : V 4} (hx : x ∈ face T) :
    HalfAt true axis (hExt h) x := by
  obtain ⟨b, a, ha, rfl⟩ := cover_face hx
  have hi : ContDiffAt ℝ 1 (fun z => (jacmat (stereo b) z)⁻¹) (tx 0 a) := by
    exact_mod_cast invJac_cd (k := 1) b (tx 0 a)
  refine half_of_stereo b rfl
    ((((H.half_localMetric b hk ha).prodMk (.of_cd hi)).post
      (cd_pull contDiffAt_fst contDiffAt_snd)).congr ?_)
  exact Eventually.of_forall fun z => (pullBack ..).symm

theorem cont_ext (hk : 1 ≤ k) {x : V 4} (hx : x ∈ through G T) : ContinuousAt (hExt h) x := by
  by_cases hY : x 0 = 0
  · exact (H.half hk ⟨hx.1, hY, hx.2.2⟩).cont
  exact (H.cd_off hx hY).continuousAt

theorem shift_data (ha : InPatch T a) :
    TraceData false k (row (bsh ∘ localMetric b h)) a := by
  let r := Real.exp (T / 2)
  have hr : 0 < r := Real.exp_pos _
  refine ⟨C * (1 + r), mul_nonneg H.C_pos.le (by positivity), ?_⟩
  filter_upwards [tendsto_fst.eventually H.evt_height, tendsto_snd.eventually ha.eventually,
    tendsto_fst.eventually (Ioc_mem_nhdsGT zero_lt_one)] with ⟨Y,a⟩ hY ha hy
  have hb := H.patch b hY ha
  refine traceBound_of (H.cd_shift_local b hY ha) ?_ ?_
  · have hj := hb.shift
    rw [tx_zero, sp_tx] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left (add_le_add
      ((Real.sqrt_le_sqrt hy.2).trans_eq Real.sqrt_one)
      (Real.exp_le_exp.mpr (by gcongr; exact ha.time.le))) H.C_pos.le)
  · change 1 * _ ≤ _
    rw [one_mul, mul_add, mul_one]
    exact hb.normal_shift.trans (le_add_of_nonneg_right (mul_nonneg H.C_pos.le hr.le))

theorem half_shift (hk : 1 ≤ k) (ha : InPatch T a) :
    HalfAt false axis (bsh ∘ localMetric b (hExt h)) (tx 0 a) := by
  have hs := H.shift_tends b ha
  let neg (z : ℝ × V 3) : V 2 := shift b h z.2
  have hd : ContDiffAt ℝ 1 neg (0, a) :=
    ContDiffAt.comp _ (f := Prod.snd) (g := shift b h)
      (hs.contDiffAt.of_le (by exact_mod_cast hk)) contDiffAt_snd
  refine half_of_row ((H.shift_data b ha).half hd ?_
    (hs.tendsto_apply tendsto_const_nhds).limUnder_eq.symm)
  filter_upwards [continuousAt_snd.eventually ha.eventually] with p ha
  dsimp only [row, Function.comp_apply]
  rw [H.extension b ha]
  split
  · rfl
  · exact (H.frozen_shape b ha p.1).2

theorem half_N (hk : 1 ≤ k) {x : V 4} (hx : x ∈ face T) :
    HalfAt false axis (fun x => N (hExt h x) x) x := by
  obtain ⟨b, a, ha, rfl⟩ := cover_face hx
  let v (p : V 4 × V 2) := jacmat (stereo b) p.1 *ᵥ nvec (p.1 0) p.2
  have hc (p) : ContDiffAt ℝ 1 v p :=
    (((contDiff_stereo b).contDiffAt.jacmat le_rfl).comp _ contDiffAt_fst).matrix_mulVec
      ((((contDiff_apply ..).contDiffAt.comp p contDiffAt_fst).neg).tx
        (contDiffAt_const.tx contDiffAt_snd))
  refine half_of_stereo b rfl
    ((((HalfAt.of_cd contDiffAt_id).prodMk (H.half_shift b hk ha)).post (hc _)).congr ?_)
  have hm := (isOpen_through G T).mem_nhds (face_subset_through H.G_pos hx)
  filter_upwards [(contDiff_stereo (k := 0) b).continuous.continuousAt.eventually hm]
    with _ h using (H.extension_dn_cart h).N_stereo

end SkyEst

/-! ### Packed angular flow -/

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

local notation "Σ₂" => sph 2
local notation "σ₂" => sph.stereo (n := 2)

namespace SkyChart

theorem cd_direction {x : V 4} (hx : sp x ≠ 0) {k} :
    CdAt (flat 4) Σ₂ k direction x :=
  (sph.cdAt_toSph hx).comp x (cdAt_flat_iff.mpr contDiff_sp.contDiffAt)

theorem direction_cart (Y s : ℝ) (θ : Σ₂) : direction (cart Y s θ) = θ := by
  rw [direction, sp_cart, sph.toSph_smul (Real.exp_pos _), sph.toSph_incl]

theorem cart_direction {x : V 4} (hx : sp x ≠ 0) : cart (x 0) (t x) (direction x) = x := by
  rw [cart, direction, exp_neg_t hx, sph.rad_smul_incl_toSph, tx_sp]

theorem cart_local (b : Bool) (Y s : ℝ) (a : V 2) :
    cart Y s ((σ₂ b).symm a) = stereo b (tx Y (tx s a)) := by
  rw [stereo, sp_tx, sp_tx]
  rfl

theorem direction_stereo (b : Bool) (z : V 4) :
    direction (stereo b z) = (σ₂ b).symm (sp (sp z)) :=
  direction_cart (z 0) (z 1) ((σ₂ b).symm (sp (sp z)))

/-- Small angular patch. -/
def NearPatch (b : Bool) (θ : Σ₂) : Prop :=
  θ ∈ (σ₂ b).source ∧ ‖σ₂ b θ‖ < 2

theorem NearPatch.eventually {b : Bool} {θ : Σ₂} (h : NearPatch b θ) :
    ∀ᶠ η in 𝓝 θ, NearPatch b η :=
  inter_mem ((σ₂ b).open_source.mem_nhds h.1)
    (((σ₂ b).continuousAt h.1).norm.eventually (gt_mem_nhds h.2))

theorem exists_nearPatch (θ : Σ₂) : ∃ b, NearPatch b θ := by
  obtain ⟨b, z, e, hz⟩ := stereo_cover (sp_cart_ne 0 0 θ)
  rw [← direction_cart 0 0 θ, ← e, direction_stereo]
  have ht := mem_univ (sp (sp z))
  refine ⟨b, (σ₂ b).map_target ht, ?_⟩
  rw [(σ₂ b).right_inv ht]
  exact hz.trans_lt (by norm_num)

theorem jac_apply_comp {n m p : ℕ} {M : Mfd n} {N : Mfd m} {P : Mfd p}
    {f : M → N} {g : N → P} {x : M} (hf : CdAt M N 1 f x)
    (hg : CdAt N P 1 g (f x)) (v : V n) :
    jac N P g (f x) *ᵥ (jac M N f x *ᵥ v) = jac M P (g ∘ f) x *ᵥ v := by
  rw [jac_comp x hg hf, Matrix.mulVec_mulVec]

theorem jac_stereo (b : Bool) (z v : V 4) :
    jac Σ₂ (flat 2) (σ₂ b) (direction (stereo b z)) *ᵥ
      (jac (flat 4) Σ₂ direction (stereo b z) *ᵥ
        (jacmat (stereo b) z *ᵥ v)) = sp (sp v) := by
  have hm : (direction ∘ stereo b) z ∈ (σ₂ b).source := by
    rw [Function.comp_apply, direction_stereo]
    exact (σ₂ b).map_target (mem_univ _)
  let L := (spCLM 2).comp (spCLM 3)
  have e : (σ₂ b) ∘ direction ∘ stereo b = L := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, direction_stereo]
    exact (σ₂ b).right_inv (mem_univ _)
  have hd := cd_direction (k := 1) (sp_stereo_ne_zero b z)
  have hs := cdAt_flat_iff.mpr ((contDiff_stereo (k := 1) b).contDiffAt (x := z))
  have ho := (sph.isChart b 1).cdAt hm
  rw [jacmat_eq_jac, jac_apply_comp hs hd]
  change jac _ _ _ ((direction ∘ stereo b) z) *ᵥ _ = _
  have hd' := hd.comp (M := flat 4) z hs
  rw [jac_apply_comp hd' ho, e, jac_flat_mulVec, L.fderiv]
  rfl

def rhs (h : V 4 → Mat 4 4) : ℝ × Σ₂ → V 2 :=
  compactify 0 (field h) + compactify 2 (field h)

theorem rhs_eq (h : V 4 → Mat 4 4) {r : ℝ} (hr : 0 < r) (θ : Σ₂) :
    rhs h (r, θ) = (1 + r⁻¹ ^ 2) • field h (unpackTime r, θ) := by
  simp only [rhs, Pi.add_apply, compactify, ite_eq_left hr, pow_zero, add_smul]

theorem chart_rhs (h : V 4 → Mat 4 4) (b : Bool) :
    modeField Σ₂ (rhs h) (σ₂ b) =
    compactify 0 (modeField Σ₂ (field h) (σ₂ b)) +
    compactify 2 (modeField Σ₂ (field h) (σ₂ b)) := by
  funext p
  simp only [modeField, rhs, Pi.add_apply, compactify]
  split
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  · rw [add_zero, Matrix.mulVec_zero]

end SkyChart

namespace SkyEst

variable {k : ℕ} {G T C : ℝ} {h : V 4 → Mat 4 4}
  (H : SkyEst (k+1) h G T C) (b : Bool) {p : ℝ × V 2}
include H

theorem chart_field (hp : InPatch T (tx p.1 p.2)) :
    modeField Σ₂ (field h) (σ₂ b) p = shift b h (tx p.1 p.2) := by
  have e : direction (stereo b (tx 0 (tx p.1 p.2))) = (σ₂ b).symm p.2 := by
    rw [direction_stereo, sp_tx, sp_tx]
  simp only [modeField, field, cart_local]
  rw [← e, (H.extension_dn b hp H.G_pos).N_stereo, jac_stereo,
      H.at_face b hp, nvec, sp_tx, sp_tx]
  rfl

theorem field_bound (hp : InPatch T (tx p.1 p.2)) :
    ContDiffAt ℝ k (modeField Σ₂ (field h) (σ₂ b)) p ∧
      jnorm k (modeField Σ₂ (field h) (σ₂ b)) p ≤ C * Real.exp (1/2 * p.1) := by
  let L := (txCLE 2).toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact (norm_tx x.1 x.2).le
  have e : modeField Σ₂ (field h) (σ₂ b) =ᶠ[𝓝 p] shift b h ∘ L :=
    (L.continuous.continuousAt.eventually hp.eventually).mono fun _ => H.chart_field b
  have hd : ContDiffAt ℝ k (shift b h) (L p) := (H.shift_tends b hp).contDiffAt
  refine ⟨(hd.comp p L.contDiff.contDiffAt).congr_of_eventuallyEq e, ?_⟩
  rw [jnorm_congr e, one_div_mul_eq_div]
  refine (jnorm_comp_clm L hd).trans ?_
  rw [max_eq_left hL, one_pow, one_mul]
  exact H.shift_bound b hp

end SkyEst

namespace SkyFamily

variable {k : ℕ} {G T C : ℝ} {h : ι → V 4 → Mat 4 4} {h₀ : V 4 → Mat 4 4}
  {l : Filter ι} (H : SkyFamily (k+1) l h h₀ G T C)
  (b : Bool) {p : ℝ × V 2}
include H

local notation "fld" g:arg => modeField Σ₂ (field g) (σ₂ b)

theorem field_tends (hp : InPatch T (tx p.1 p.2)) :
    TendsCAt k l (fun i => fld (h i)) (fld h₀) p := by
  have he := (txCLE 2).continuous.continuousAt (x := p) |>.eventually hp.eventually
  refine ((txCLE 2).contDiff.contDiffAt.tendsCAt.andThen (H.shift_tends b hp)).congr ?_
    (he.mono fun _ h => (H.limit.chart_field b h).symm)
  filter_upwards [tendsto_fst.eventually H.eventually, tendsto_snd.eventually he]
    with _ Hi hp using (Hi.chart_field b hp).symm

theorem packed_tends (n : ℕ) (ht : p.1 < packTime T) (ha : ‖p.2‖ < 2) :
    TendsCAt k l (fun i => compactify n (fld (h i))) (compactify n (fld h₀)) p := by
  rcases p with ⟨r, a⟩
  rcases lt_trichotomy 0 r with hr|rfl|hr
  · refine compactify_tends_pos n hr (H.field_tends b ⟨?_, ?_⟩)
    · change unpackTime r < T
      rw [← strictMono_packTime.lt_iff_lt, packTime_unpackTime hr]
      exact ht
    · rwa [sp_tx]
  · have he : ∀ᶠ p in (atBot : Filter ℝ) ×ˢ 𝓝 a, InPatch T (tx p.1 p.2) := by
      filter_upwards [tendsto_fst.eventually (eventually_lt_atBot T),
        tendsto_snd.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds ha))]
        with _ h₁ h₂ using ⟨h₁, by rwa [sp_tx]⟩
    refine compactify_tends_zero (C := C) n (by norm_num : (0:ℝ) < 1/2)
      (he.mono fun _ => H.limit.field_bound b) ?_
    filter_upwards [tendsto_fst.eventually H.eventually, tendsto_snd.eventually he]
      with _ Hi hp using Hi.field_bound b hp
  · have he : ∀ᶠ z in 𝓝 (r,a), ¬0 < z.1 :=
      (continuousAt_fst.eventually (gt_mem_nhds hr)).mono fun _ h => h.not_gt
    exact contDiffAt_const.tendsCAt.congr
      ((tendsto_snd.eventually he).mono fun _ h => (ite_eq_right h).symm)
      (he.mono fun _ h => (ite_eq_right h).symm)

theorem rhs_tends (ht : p.1 < packTime T) (ha : ‖p.2‖ < 2) :
    TendsCAt k l (fun i => modeField Σ₂ (rhs (h i)) (σ₂ b))
      (modeField Σ₂ (rhs h₀) (σ₂ b)) p := by
  simp only [chart_rhs]
  exact (H.packed_tends b _ ht ha).add (H.packed_tends b _ ht ha)

end SkyFamily

namespace SkyChart

theorem transport_mode (h : V 4 → Mat 4 4) :
    transport h = mode Σ₂ (transport h).domain (rhs h) := rfl

theorem good_transport (h : V 4 → Mat 4 4) : (transport h).Good := by
  rw [transport_mode]
  apply mode_good
  · refine isOpen_iff_mem_nhds.mpr fun p ⟨G,T,C,H,hp⟩ => ?_
    exact (continuousAt_fst.eventually (gt_mem_nhds hp)).mono fun _ h => ⟨G,T,C,H,h⟩
  · rintro p ⟨G,T,C,H,hp⟩
    obtain ⟨b,hb⟩ := exists_nearPatch p.2
    refine ⟨σ₂ b, sph.isChart b 1, hb.1, .of_contDiffAt ?_⟩
    exact ((H.family (pure ())).rhs_tends (k := 2)
      (p := (p.1, σ₂ b p.2)) b hp hb.2).contDiffAt.of_le (by norm_num)

end SkyChart

namespace SkyEst

variable {G T C : ℝ} {h : V 4 → Mat 4 4} {r s : ℝ}

theorem three {k : ℕ} (H : SkyEst (k+1) h G T C) (hk : 2 ≤ k) :
    SkyEst 3 h G T C :=
  H.mono (by omega) H.G_pos le_rfl le_rfl le_rfl

variable (H : SkyEst 3 h G T C) (θ : Σ₂)
include H

theorem lives (hr : r < packTime T) (hs : s < packTime T) :
    (transport h).Lives r θ s :=
  (good_transport h).subset_life_of_isCompact isPreconnected_Iio hr ⟨G,T,C,H,hr⟩
    isCompact_univ (fun _ hp => ⟨G,T,C,H,hp.1⟩) (by intros; exact mem_univ _) hs

theorem backAngle_angle (hs : s < T) : backAngle h (s,angle h (s,θ)) = θ :=
  (good_transport h).flow_back (H.lives θ (packTime_pos T) (strictMono_packTime hs))

theorem angle_backAngle (hs : s < T) : angle h (s,backAngle h (s,θ)) = θ :=
  (good_transport h).flow_back (H.lives θ (strictMono_packTime hs) (packTime_pos T))

theorem packed_vel (hr : r < packTime T) (hs : s < packTime T) :
    HasVelAt Σ₂ ((transport h).flow r θ) (rhs h (s, (transport h).flow r θ s)) s :=
  Evolution.Good.hasVelAt (D := (transport h).domain) (v := rhs h)
    (good_transport h) (H.lives θ hr hs)

theorem angle_vel (hs : s < T) :
    HasVelAt Σ₂ (fun t => angle h (t,θ)) (field h (s,angle h (s,θ))) s := by
  have hp := (contDiff_packTime.differentiable one_ne_zero s).hasDerivAt
  have hv := (H.packed_vel θ (packTime_pos T) (strictMono_packTime hs)).scomp s hp
  rw [rhs_eq h (packTime_pos _), unpackTime_packTime, smul_smul,
    deriv_packTime_mul, one_smul] at hv
  exact hv

theorem chart_angle_vel {b : Bool} (hs : s < T) (hb : NearPatch b (angle h (s,θ))) :
    HasDerivAt (fun t => σ₂ b (angle h (t,θ)))
      (shift b h (tx s (σ₂ b (angle h (s,θ))))) s := by
  have hp : InPatch T (tx s (σ₂ b (angle h (s,θ)))) := ⟨hs, by rw [sp_tx]; exact hb.2⟩
  rw [← H.chart_field (k := 2) (p := (s, σ₂ b (angle h (s,θ)))) b hp, modeField_apply hb.1]
  exact (H.angle_vel θ hs).chart (sph.isChart b 1) hb.1

end SkyEst

namespace SkyFamily

variable {k : ℕ} {G T C : ℝ} {h : ι → V 4 → Mat 4 4} {h₀ : V 4 → Mat 4 4}
  {l : Filter ι} (H : SkyFamily (k+1) l h h₀ G T C) (hk : 2 ≤ k)
include H hk

theorem flow_tends {r s : ℝ} (θ : Σ₂) (hr : r < packTime T) (hs : s < packTime T) :
    TendsMCAt (line ×ᵐ Σ₂ ×ᵐ line) Σ₂ k l (fun i => (transport (h i)).flowMap)
      (transport h₀).flowMap (r,θ,s) := by
  have H₀ := H.limit.three hk
  have hw {u} (hu : u ∈ uIcc r s) : u < packTime T :=
    hu.2.trans_lt (max_lt hr hs)
  refine (Evolution.Good.tendsFlowAt (M := Σ₂) (v := rhs h₀)
    (D := (transport h₀).domain) (w := fun i => rhs (h i))
    (D' := fun i => (transport (h i)).domain)
    (k := k) (l := l)
    (good_transport h₀) (H₀.lives θ hr hs)
    (Eventually.of_forall fun _ => good_transport _) (by exact_mod_cast show 1 ≤ k by omega)
    (by simp) ?_ ?_).tendsMCAt
  · intro u hu
    filter_upwards [tendsto_fst.eventually H.eventually, tendsto_snd.eventually
      (continuousAt_fst.eventually (gt_mem_nhds (hw hu)))] with _ hi ht
    exact ⟨G,T,C,hi.three hk,ht⟩
  · intro u hu
    obtain ⟨b,hb⟩ := exists_nearPatch ((transport h₀).flow r θ u)
    refine ⟨σ₂ b, sph.isChart b 1, ?_⟩
    have he := (H₀.packed_vel θ hr (hw hu)).continuousAt.eventually hb.eventually
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with _ hy hb
    exact ⟨hb.1, (sph.isChart b k).cdAt hb.1, sph.cd_stereo_symm b k _,
      H.rhs_tends b (hw hy) hb.2⟩

variable {p : ℝ × Σ₂}

omit H hk in
private theorem cd_pack : CdAt (line ×ᵐ Σ₂) line k (packTime ∘ Prod.fst) p :=
  (((cdAt_iff_contDiffAt line line).mpr contDiff_packTime.contDiffAt).comp _
    (cdAt_fst (reg_line _)))

theorem angle_tends (hp : p.1 < T) :
    TendsMCAt (line ×ᵐ Σ₂) Σ₂ k l (fun i => angle (h i)) (angle h₀) p := by
  have hd : CdAt (line ×ᵐ Σ₂) (line ×ᵐ Σ₂ ×ᵐ line) k
      (fun z => (0,z.2,packTime z.1)) p :=
    cdAt_const.prodMk ((cdAt_snd (sph.reg ..)).prodMk cd_pack)
  exact hd.tendsMCAt.andThen
    (H.flow_tends hk p.2 (packTime_pos T) (strictMono_packTime hp))

theorem backAngle_tends (hp : p.1 < T) :
    TendsMCAt (line ×ᵐ Σ₂) Σ₂ k l (fun i => backAngle (h i)) (backAngle h₀) p := by
  have hd : CdAt (line ×ᵐ Σ₂) (line ×ᵐ Σ₂ ×ᵐ line) k
      (fun z => (packTime z.1,z.2,0)) p :=
    cd_pack.prodMk ((cdAt_snd (sph.reg ..)).prodMk cdAt_const)
  exact hd.tendsMCAt.andThen
    (H.flow_tends hk p.2 (strictMono_packTime hp) (packTime_pos T))

end SkyFamily

namespace SkyChart

/-- Packed version through the remote end. -/
def packedAngle (h : V 4 → Mat 4 4) (p : ℝ × Σ₂) : Σ₂ :=
  (transport h).flow 0 p.2 p.1

theorem packedAngle_zero (h : V 4 → Mat 4 4) (θ : Σ₂) :
    packedAngle h (0,θ) = θ := Evolution.flow_self ..

theorem packedAngle_pos (h : V 4 → Mat 4 4) {r : ℝ} (hr : 0 < r) (θ : Σ₂) :
    packedAngle h (r,θ) = angle h (unpackTime r,θ) := by
  change _ = (transport h).flow 0 θ (packTime (unpackTime r))
  rw [packTime_unpackTime hr]; rfl

end SkyChart

namespace SkyEst

variable {G T C : ℝ} {h : V 4 → Mat 4 4} (H : SkyEst 3 h G T C) {p : ℝ × Σ₂}
include H

theorem cd_angle (hp : p.1 < T) :
    CdAt (line ×ᵐ Σ₂) Σ₂ 2 (angle h) p := by
  exact_mod_cast ((H.family (pure ())).angle_tends (k := 2) le_rfl hp).cdAt

theorem cd_backAngle (hp : p.1 < T) :
    CdAt (line ×ᵐ Σ₂) Σ₂ 2 (backAngle h) p := by
  exact_mod_cast ((H.family (pure ())).backAngle_tends (k := 2) le_rfl hp).cdAt

theorem cd_packed (hp : p.1 < packTime T) :
    CdAt (line ×ᵐ Σ₂) Σ₂ 2 (packedAngle h) p := by
  have hf := ((H.family (pure ())).flow_tends (k := 2) le_rfl p.2 (packTime_pos T) hp).cdAt
  norm_num at hf
  have hd : CdAt (line ×ᵐ Σ₂) (line ×ᵐ Σ₂ ×ᵐ line) 2 (fun p => (0,p.2,p.1)) p :=
    cdAt_const.prodMk ((cdAt_snd (sph.reg ..)).prodMk (cdAt_fst (reg_line _)))
  exact CdAt.comp (M := line ×ᵐ Σ₂) p hf hd

/-- Vanishing-shift case (for comparison with stationary references). -/
theorem angle_eq (hzero : ∀ b a, InPatch T a → shift b h a = 0)
    (hp : p.1 < T) : angle h p = p.2 := by
  have hf (s : ℝ) (hs : s < T) : field h (s,p.2) = 0 := by
    obtain ⟨b,hb⟩ := exists_nearPatch p.2
    have ha : InPatch T (tx s (σ₂ b p.2)) := ⟨hs, by rw [sp_tx]; exact hb.2⟩
    have e := H.chart_field (k := 2) (p := (s, σ₂ b p.2)) b ha
    rw [modeField_apply hb.1, hzero b _ ha] at e
    rw [← Matrix.one_mulVec (field h (s,p.2)), ← (sph.isChart b 1).jac_left_inv hb.1,
      ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  have hc : (transport h).Sol (fun _ => p.2) (Iio (packTime T)) := by
    rw [transport_mode]
    intro r hr
    refine ⟨⟨G,T,C,H,hr⟩, ?_⟩
    have e : rhs h (r,p.2) = 0 := by
      by_cases he : 0 < r
      · rw [rhs_eq h he, hf, smul_zero]
        rwa [← strictMono_packTime.lt_iff_lt, packTime_unpackTime he]
      · simp only [rhs, Pi.add_apply, compactify, ite_eq_right he, add_zero]
    rw [e]
    exact hasVelAt_const.hasVelWithinAt
  exact (good_transport h).eq_of_sol isPreconnected_Iio hc (packTime_pos T)
    (strictMono_packTime hp)

end SkyEst

/-! ### The round cut metric -/

namespace SkyChart

section
variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem slice_deriv {f : ℝ → E → F} {x : E} {s : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (s,x)) (v : E) :
    fderiv ℝ (f s) x v = fderiv ℝ (Function.uncurry f) (s,x) (0,v) :=
  DFunLike.congr_fun
    (hf.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).fderiv v

/-- Differentiate a variation in time. -/
private theorem variation {f : ℝ → E → F} {x : E} {s : ℝ} {w : E → F}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (s,x))
    (hw : ∀ᶠ y in 𝓝 x, HasDerivAt (fun t => f t y) (w y) s) (v : E) :
    HasDerivAt (fun t => fderiv ℝ (f t) x v) (fderiv ℝ w x v) s := by
  let d := fderiv ℝ (Function.uncurry f)
  let d₂ := fderiv ℝ d (s,x)
  have hd : HasFDerivAt d d₂ (s,x) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have he : ∀ᶠ z in 𝓝 (s,x), DifferentiableAt ℝ (Function.uncurry f) z :=
    (hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have tpath (y : E) := (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  have xpath := (hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x)
  have e : fderiv ℝ w x v = d₂ (0,v) (1,0) := by
    let eval := ContinuousLinearMap.apply ℝ F ((1,0) : ℝ × E)
    have h := eval.hasFDerivAt.comp x (hd.comp x xpath)
    refine DFunLike.congr_fun (h.congr_of_eventuallyEq ?_).fderiv v
    filter_upwards [hw, xpath.continuousAt.eventually he] with y hw hd
    have hz := hd.hasFDerivAt.comp_hasDerivAt s (tpath y)
    exact hw.unique hz
  have es : d₂ (0,v) (1,0) = d₂ (1,0) (0,v) :=
    (hf.isSymmSndFDerivAt (by simp)).eq ..
  rw [e, es]
  let eval := ContinuousLinearMap.apply ℝ F ((0,v) : ℝ × E)
  refine (eval.hasFDerivAt.comp_hasDerivAt s
    (hd.comp_hasDerivAt s (tpath x))).congr_of_eventuallyEq ?_
  exact ((tpath x).continuousAt.eventually he).mono fun _ h => slice_deriv h v

end

private theorem deriv_bil {m : ℕ} {s : ℝ}
    {A : ℝ → Mat m m} {v w : ℝ → V m} {A' : Mat m m} {v' w' : V m}
    (hA : HasDerivAt A A' s) (hv : HasDerivAt v v' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun s => bil (A s) (v s) (w s))
      (bil A' (v s) (w s) + bil (A s) v' (w s) + bil (A s) (v s) w') s := by
  have h := (dotProductB.hasFDerivAt.comp_hasDerivAt s hv).clm_apply
    ((mulVecB.hasFDerivAt.comp_hasDerivAt s hA).clm_apply hw)
  rw [map_add, ← add_assoc] at h
  rw [add_comm (bil A' ..)]
  exact h

variable (h : V 4 → Mat 4 4)

/-- Map from the round sphere onto a cut. -/
def cut (s : ℝ) (θ : Σ₂) : V 4 :=
  cart 0 s (angle h (s,θ))

/-- Local cut metric, in the round label coordinates. -/
def cutMetric (b : Bool) (a : V 2) (s : ℝ) : Mat 2 2 :=
  Coord.pullback (cut h s ∘ (σ₂ b).symm) (hExt h) a

/-- Transport the cut label, in local coordinates. -/
def moved (b c : Bool) (s : ℝ) (a : V 2) : V 2 :=
  σ₂ c (angle h (s, (σ₂ b).symm a))

def packedMoved (b : Bool) (s : ℝ) (a : V 2) : V 2 :=
  σ₂ b (packedAngle h (s, (σ₂ b).symm a))

def qStereo (a : V 2) : Mat 2 2 :=
  sph.factor a ^ 2 • (1 : Mat 2 2)

theorem packedMoved_zero (b : Bool) : packedMoved h b 0 = id := by
  funext a
  rw [packedMoved, packedAngle_zero, (σ₂ b).right_inv (mem_univ _)]
  rfl

theorem packedMoved_pos (b : Bool) {r : ℝ} (hr : 0 < r) :
    packedMoved h b r = moved h b b (unpackTime r) := by
  funext a
  rw [packedMoved, moved, packedAngle_pos h hr]

theorem postCd {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p} {k}
    {f : M → N} {x : M} (hf : CdAt M N k f x) {g : N → P}
    (hg : CdAt N P k g (f x)) : CdAt M P k (g ∘ f) x := hg.comp x hf

theorem postJac {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p}
    {f : M → N} {x : M} (hf : CdAt M N 1 f x) {g : N → P}
    (hg : CdAt N P 1 g (f x)) :
    jac M P (g ∘ f) x = jac N P g (f x) * jac M N f x := jac_comp x hg hf

theorem cd_cart {m : ℕ} {M : Mfd m} {k} {x : M} {Y s : M → ℝ} {θ : M → Σ₂}
    (hY : CdAt M line k Y x) (hs : CdAt M line k s x) (hθ : CdAt M Σ₂ k θ x) :
    CdAt M (flat 4) k (fun x => cart (Y x) (s x) (θ x)) x := by
  let f (p : ℝ × ℝ × V 3) := tx p.1 (Real.exp (-p.2.1) • p.2.2)
  have hf (p) : CdAt (line ×ᵐ line ×ᵐ flat 3) (flat 4) k f p :=
    (cdAt_iff_contDiffAt (line ×ᵐ line ×ᵐ flat 3) (flat 4)).mpr (contDiffAt_fst.tx
      (contDiffAt_snd.fst.neg.exp.smul contDiffAt_snd.snd))
  exact (hf _).comp x (hY.prodMk (hs.prodMk ((sph.cd_incl k _).comp x hθ)))

theorem cd_to_param (b : Bool) (s : ℝ) (a : V 2) {k} :
    CdAt (line ×ᵐ flat 2) (line ×ᵐ Σ₂) k
      (fun p => (p.1,(σ₂ b).symm p.2)) (s,a) :=
  (cdAt_fst (reg_line _)).prodMk
    ((sph.cd_stereo_symm b k _).comp _ (cdAt_snd (cdAt_flat_iff.mpr contDiffAt_id)))

end SkyChart

namespace SkyEst

variable {G T C : ℝ} {h : V 4 → Mat 4 4} (H : SkyEst 3 h G T C)
    {b c : Bool} {s : ℝ} {a : V 2}

include H

theorem cd_cut (hs : s < T) (θ : Σ₂) :
    CdAt Σ₂ (flat 4) 2 (cut h s) θ := by
  have hp : CdAt Σ₂ (line ×ᵐ Σ₂) 2 (Prod.mk s) θ :=
    cdAt_const.prodMk (sph.reg ..)
  exact cd_cart cdAt_const cdAt_const ((H.cd_angle (p := (s,θ)) hs).comp θ hp)

local notation "ang" s:arg a:arg => angle h (s,OpenPartialHomeomorph.symm (σ₂ b) a)
local notation "near" s:arg a:arg => NearPatch c (ang s a)

private theorem cd_ang (b : Bool) (hs : s < T) (a : V 2) :
    CdAt (line ×ᵐ flat 2) Σ₂ 2 (fun p => angle h (p.1,(σ₂ b).symm p.2)) (s,a) :=
  postCd (cd_to_param b s a) (H.cd_angle hs)

theorem cd_moved (hs : s < T) (hc : near s a) :
    ContDiffAt ℝ 2 (Function.uncurry (moved h b c)) (s,a) :=
  (cdAt_iff_contDiffAt (line ×ᵐ flat 2) (flat 2)).mp
    (postCd (H.cd_ang b hs a) ((sph.isChart c 2).cdAt hc.1))

local notation "A" => moved h b c
local notation "D" => fderiv ℝ
local notation "q" s:arg a:arg => tx s (A s a)

theorem diff_moved (hs : s < T) (hc : near s a) :
    DifferentiableAt ℝ (A s) a :=
  ((H.cd_moved hs hc).differentiableAt (by norm_num)).comp a
    ((differentiableAt_const s).prodMk differentiableAt_id)

omit H in
private theorem inPatch_moved (hs : s < T) (hc : near s a) :
    InPatch T (q s a) := ⟨hs, by rw [sp_tx]; exact hc.2⟩

private theorem evt_near (hs : s < T) (hc : near s a) :
    ∀ᶠ p : ℝ × V 2 in 𝓝 (s,a), near p.1 p.2 :=
  (H.cd_ang b hs a).continuousAt.eventually hc.eventually

private theorem evt_near_ang (hs : s < T) (hc : near s a) :
    ∀ᶠ y in 𝓝 a, near s y :=
  (continuousAt_const.prodMk continuousAt_id).eventually (H.evt_near hs hc)

omit H in
private theorem chain {n m p : ℕ} {f : V n → V m} {g : V m → V p} {x}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) (v) :
    D (g ∘ f) x v = D g (f x) (D f x v) :=
  DFunLike.congr_fun (hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

omit H in
private theorem chain_tx {n m : ℕ} {f : V n → V m} {x} (s : ℝ)
    (hf : DifferentiableAt ℝ f x) (v) :
    D (tx s ∘ f) x v = tx 0 (D f x v) := by
  rw [chain (g := tx s) hf ((differentiableAt_const s).tx differentiableAt_id),
    ← jacmat_mulVec, jacmat_tx_mulVec]

private theorem var_moved (hs : s < T) (hc : near s a) (v : V 2) :
    HasDerivAt (fun t => D (A t) a v)
      (D (shift c h) (q s a) (tx 0 (D (A s) a v))) s := by
  have hm := H.diff_moved hs hc
  have hd : DifferentiableAt ℝ (shift c h) (q s a) :=
    (H.shift_tends (k := 2) c (inPatch_moved hs hc)).contDiffAt.differentiableAt
      (by norm_num)
  have hw : ∀ᶠ y in 𝓝 a, HasDerivAt (fun t => A t y)
      ((shift c h ∘ (tx s ∘ A s)) y) s :=
    (H.evt_near_ang hs hc).mono fun _ hy => H.chart_angle_vel _ hs hy
  have h₁ : DifferentiableAt ℝ (tx s ∘ A s) a := (differentiableAt_const s).tx hm
  have hv := variation (H.cd_moved hs hc) hw v
  rwa [chain h₁ hd, chain_tx s hm] at hv

private theorem cutMetric_local (hs : s < T) (hc : near s a) (v w) :
    bil (cutMetric h b a s) v w =
      bil (screen c h (q s a)) (D (A s) a v) (D (A s) a w) := by
  let k := tx 0 ∘ (tx s ∘ A s)
  have e : cut h s ∘ (σ₂ b).symm =ᶠ[𝓝 a] stereo c ∘ k := by
    filter_upwards [H.evt_near_ang hs hc] with y hy
    change cart 0 s (ang s y) = stereo c (tx 0 (q s y))
    rw [← cart_local, moved, (σ₂ c).left_inv hy.1]
  have hm := H.diff_moved hs hc
  have hd : DifferentiableAt ℝ (tx s ∘ A s) a := (differentiableAt_const s).tx hm
  have hk : DifferentiableAt ℝ k a := (differentiableAt_const _).tx hd
  have hj v : jacmat k a *ᵥ v = tx 0 (tx 0 (D (A s) a v)) := by
    rw [jacmat_mulVec, chain_tx _ hd, chain_tx _ hm]
  rw [cutMetric, Coord.pullback, e.jacmat_eq, e.eq_of_nhds,
      jacmat_comp (((contDiff_stereo c).differentiable one_ne_zero) (k a)) hk,
      pull_mul, bil_pull, hj, hj]
  change bil (localMetric c (hExt h) (tx 0 (q s a))) _ _ = _
  have hp := inPatch_moved hs hc
  rw [H.at_face (k := 2) c hp, (H.boundary_shape (k := 2) c hp).bil_eq]
  simp [form, screen, show ∀ v : V 2, tx 0 (tx 0 v) 1 = 0 from fun _ => rfl]

private theorem cutMetric_deriv (hs : s < T) (hc : near s a) (v w) :
    HasDerivAt (fun t => bil (cutMetric h b a t) v w) 0 s := by
  have hp := inPatch_moved hs hc
  have hd : DifferentiableAt ℝ (screen c h) (q s a) :=
    (cd_σ.contDiffAt.comp _ (H.boundary_tends (k := 2) c hp).contDiffAt).differentiableAt
      (by norm_num)
  have ha : HasDerivAt (fun t => A t a) (shift c h (q s a)) s := H.chart_angle_vel _ hs hc
  have hq : HasDerivAt (fun t => q t a) (tx 1 (shift c h (q s a))) s :=
    (hasDerivAt_id s).tx ha
  have hb := deriv_bil (hd.hasFDerivAt.comp_hasDerivAt s hq)
    (H.var_moved hs hc v) (H.var_moved hs hc w)
  dsimp only [Function.comp_apply] at hb
  rw [H.boundary_lie (k := 2) c (by decide) hp] at hb
  refine hb.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hs, (continuousAt_id.prodMk continuousAt_const).eventually
    (H.evt_near hs hc)] with _ ht hc using H.cutMetric_local ht hc v w

private theorem cutMetric_const (b : Bool) (a : V 2) {t} (hs : s < T) (ht : t < T) :
    cutMetric h b a s = cutMetric h b a t := by
  refine bil_ext fun v w => ?_
  have hd (u) (hu : u ∈ Iio T) :
      HasDerivAt (fun r => bil (cutMetric h b a r) v w) 0 u := by
    obtain ⟨_,hc⟩ := exists_nearPatch (angle h (u,(σ₂ b).symm a))
    exact H.cutMetric_deriv hu hc v w
  exact isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun {u} hu => (hd u hu).deriv) hs ht

/-! Compute that constant in the remote limit, using the round estimate
for the metric and convergence to the identity for the map. -/

local notation "B" => moved h b b
local notation "l₀" => 𝓝[>] (0:ℝ)

private theorem cd_packedMoved (b : Bool) (a : V 2) :
    ContDiffAt ℝ 2 (Function.uncurry (packedMoved h b)) (0,a) := by
  have hd := postCd (cd_to_param b 0 a) (H.cd_packed (packTime_pos T))
  refine (cdAt_iff_contDiffAt (line ×ᵐ flat 2) (flat 2)).mp
    (postCd hd ((sph.isChart b 2).cdAt ?_))
  dsimp only [Function.comp_apply]
  rw [packedAngle_zero]
  exact (σ₂ b).map_target (mem_univ _)

variable (b)

private theorem moved_lim (a : V 2) :
    Tendsto (fun r => B (unpackTime r) a) l₀ (𝓝 a) := by
  have ht : ContinuousAt (fun r => packedMoved h b r a) 0 :=
    (H.cd_packedMoved b a).continuousAt.comp (f := fun r => (r,a))
      (continuousAt_id.prodMk continuousAt_const)
  rw [ContinuousAt, packedMoved_zero] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [packedMoved_pos h b hr]

private theorem moved_jac_lim (a v : V 2) :
    Tendsto (fun r => D (B (unpackTime r)) a v) l₀ (𝓝 v) := by
  have ht : ContinuousAt (fun r => D (packedMoved h b r) a v) 0 :=
    ((H.cd_packedMoved b a).fderiv (m := 1) contDiffAt_const le_rfl).continuousAt.clm_apply
      continuousAt_const
  rw [ContinuousAt, packedMoved_zero, fderiv_id] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [packedMoved_pos h b hr]

private theorem near_remote (ha : ‖a‖ < 2) :
    ∀ᶠ r in l₀, unpackTime r < T ∧ NearPatch b (ang (unpackTime r) a) := by
  let θ := (σ₂ b).symm a
  have hθ : NearPatch b θ :=
    ⟨(σ₂ b).map_target (mem_univ _), by unfold θ; rwa [(σ₂ b).right_inv (mem_univ _)]⟩
  have ht : Tendsto (fun r => packedAngle h (r,θ)) l₀ (𝓝 θ) := by
    have h₀ := (H.cd_packed (p := (0,θ)) (packTime_pos T)).continuousAt.tendsto
    rw [packedAngle_zero] at h₀
    exact h₀.comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  filter_upwards [unpackTime_tendsto.eventually (eventually_lt_atBot T),
    ht.eventually hθ.eventually, self_mem_nhdsWithin] with r ht hc hr
  rw [packedAngle_pos _ hr] at hc
  exact ⟨ht,hc⟩

private theorem screen_remote (ha : ‖a‖ < 2) :
    Tendsto (fun r => screen b h (tx (unpackTime r) (B (unpackTime r) a)))
      l₀ (𝓝 (qStereo a)) := by
  have hc : Continuous qStereo :=
    ((sph.contDiff_factor 0).continuous.pow 2).smul continuous_const
  have hq := (hc.tendsto a).comp (H.moved_lim b a)
  have ht : Tendsto (fun r => C * Real.exp (unpackTime r/2)) l₀ (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
      (unpackTime_tendsto.atBot_div_const zero_lt_two)).const_mul C
  refine hq.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [H.near_remote b ha] with r hp
  rw [dist_comm, dist_eq_norm]
  have hb := H.boundary_round (k := 2) b (inPatch_moved hp.1 hp.2)
  rw [sp_tx] at hb
  exact hb

theorem cutMetric_eq (hs : s < T) (ha : ‖a‖ < 2) :
    cutMetric h b a s = qStereo a := by
  refine bil_ext fun v w => ?_
  have ht := (H.screen_remote b ha).bil (H.moved_jac_lim b a v) (H.moved_jac_lim b a w)
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht ?_
  filter_upwards [H.near_remote b ha] with _ hp
  rw [H.cutMetric_const b a hs hp.1]
  exact H.cutMetric_local hp.1 hp.2 v w

private theorem cutMetric_eq_global (hs : s < T) (a : V 2) :
    cutMetric h b a s =
      pull ((sph 2).pullback (flat 4) (cut h s) (hExt h) ((σ₂ b).symm a))
        (jac (flat 2) Σ₂ (σ₂ b).symm a) := by
  have e := postJac (sph.cd_stereo_symm b 1 a)
    ((H.cd_cut hs _).of_le (by norm_num))
  rw [cutMetric, Coord.pullback, jacmat_eq_jac, e, pull_mul]
  rfl

/-- The cut metric, transported by the angular generator flow, is round. -/
theorem round_cut (hs : s < T) (θ : Σ₂) :
    (sph 2).pullback (flat 4) (cut h s) (hExt h) θ = sph.round θ := by
  obtain ⟨b,hb⟩ := exists_nearPatch θ
  have hc := H.cutMetric_eq b hs hb.2
  rw [H.cutMetric_eq_global b hs] at hc
  have hr := hc.trans (sph.round_in_stereo b (σ₂ b θ)).symm
  change pull _ _ = pull (sph.round ((σ₂ b).symm (σ₂ b θ)))
    (jac (flat 2) Σ₂ (σ₂ b).symm (σ₂ b θ)) at hr
  rw [(σ₂ b).left_inv hb.1] at hr
  have hg := congrArg (fun g => pull g (jac Σ₂ (flat 2) (σ₂ b) θ)) hr
  rwa [← pull_mul, ← pull_mul, (sph.isChart b 1).jac_left_inv hb.1,
    pull_one, pull_one] at hg

/-- Local-coordinate version of roundness. -/
theorem pull_screen (hs : s < T) (hc : near s a) :
    pull (screen c h (q s a)) (jacmat (A s) a) = qStereo a := by
  have he : cutMetric h b a s = qStereo a := by
    rw [H.cutMetric_eq_global b hs, H.round_cut hs]
    exact sph.round_in_stereo ..
  rw [← he]
  refine bil_ext fun v w => ?_
  rw [bil_pull, H.cutMetric_local hs hc, jacmat_mulVec, jacmat_mulVec]

end SkyEst

namespace SkyEst

variable {G T C : ℝ} {h : V 4 → Mat 4 4} (H : SkyEst 3 h G T C)
    {s : ℝ}
include H

theorem dt_cut (hs : s < T) (θ : Σ₂) :
    let x := cut h s θ
    HasDerivAt (fun t => cut h t θ) (N (hExt h x) x) s := by
  obtain ⟨b,hb⟩ := exists_nearPatch (angle h (s,θ))
  let a t := tx t (σ₂ b (angle h (t,θ)))
  have hp : InPatch T (a s) := ⟨hs, by unfold a; rw [sp_tx]; exact hb.2⟩
  have e : (fun t => cut h t θ) =ᶠ[𝓝 s] stereo b ∘ tx 0 ∘ a := by
    filter_upwards [(H.angle_vel θ hs).continuousAt.eventually hb.eventually] with t ht
    change cart 0 t _ = stereo b (tx 0 (tx t (σ₂ b (angle h (t,θ)))))
    rw [← cart_local, (σ₂ b).left_inv ht.1]
  dsimp only
  have e₀ : cut h s θ = stereo b (tx 0 (a s)) := e.eq_of_nhds
  rw [e₀, (H.extension_dn (k := 2) b hp H.G_pos).N_stereo, H.at_face (k := 2) b hp,
      jacmat_mulVec, nvec, tx_zero, neg_zero]
  exact ((((contDiff_stereo b).differentiable one_ne_zero
    (tx 0 (a s))).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const _ _).tx ((hasDerivAt_id s).tx
        (H.chart_angle_vel θ hs hb)))).congr_of_eventuallyEq e)

end SkyEst

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
