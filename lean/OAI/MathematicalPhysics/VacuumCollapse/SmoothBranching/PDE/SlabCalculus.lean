module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Slab calculus: differentiation

* `HSlab.of_slice`: combine spatial Sobolev control and pointwise time continuity.
* `HSlab.differentiable`: combine with a continuous time derivative.
* `HMixed.spd`: spatial differentiation costs one spatial order but *no* time order.
* `HMixed.pd`, `HFull.pd`: spacetime differentiation.
* `HFull.upgrade`: gain an order from a bound for the gradient.
* `OK.s_bootstrap`: bootstrap time regularity.

In particular we need to commute a single time derivative with a spatial one,
without assuming more time derivatives exist. We argue by uniform convergence
of **spatial** difference quotients. No continuity with values in the top
Sobolev space is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped NNReal Topology

/-! ## Auxiliary real analysis -/

section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform spatial bounds we will obtain from spatial Sobolev control. -/
structure SpatialBounds (I : Set ℝ) (u : ℝ → X → E) : Prop where
  diff (t : ℝ) (ht : t ∈ I) : Differentiable ℝ (u t)
  lip_fderiv : ∃ K, ∀ t ∈ I, LipschitzWith K (fderiv ℝ (u t))

namespace SpatialBounds

variable {I : Set ℝ} {u v : ℝ → X → E}

lemma diffQuot (h : SpatialBounds I u) (x w : X) :
    TendstoUniformlyOn (fun s : ℝ => fun t => s⁻¹ • (u t (x + s • w) - u t x))
      (fun t => fderiv ℝ (u t) x w) (𝓝[>] 0) I := by
  obtain ⟨K, hK⟩ := h.lip_fderiv
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun s : ℝ => K * ‖s • w‖ * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((hid.smul_const w).norm.const_mul (K : ℝ)).mul_const ‖w‖)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with s hs hsε
  intro t ht
  change 0 < s at hs
  rw [dist_comm, dist_eq_norm_sub]
  refine lt_of_le_of_lt ?_ hsε
  have estimate : ‖u t (x + s • w) - u t x - fderiv ℝ (u t) x ((x + s • w) - x)‖ ≤
      K * ‖s • w‖ * ‖(x + s • w) - x‖ := by
    refine (convex_closedBall x ‖s • w‖).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => h.diff t ht z) ?_ (by simp) (by simp)
    intro z hz
    exact ((hK t ht).norm_sub_le z x).trans (mul_le_mul_of_nonneg_left
      (by rwa [← dist_eq_norm_sub]) K.coe_nonneg)
  rw [add_sub_cancel_left, map_smul] at estimate
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hs.ne')
  rw [← norm_smul, smul_sub, smul_inv_smul₀ hs.ne', ← mul_assoc, mul_comm ‖s‖,
    mul_assoc _ ‖s‖, ← norm_smul]
  exact estimate

lemma continuousOn_fderiv [FiniteDimensional ℝ X] (h : SpatialBounds I u)
    (hu : ∀ x, ContinuousOn (fun t => u t x) I) :
    ContinuousOn (fun p => fderiv ℝ (u p.1) p.2) (I ×ˢ univ) := by
  obtain ⟨K, hK⟩ := h.lip_fderiv
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
    (fun _ ht => (hK _ ht).lipschitzOnWith) (fun x _ => continuousOn_clm_apply.mpr fun w => ?_)
  exact (h.diffQuot x w).continuousOn (Frequently.of_forall fun s =>
    continuousOn_const.smul ((hu _).sub (hu x)))

lemma hasDerivAt_fderiv (h : SpatialBounds I u) (hv : SpatialBounds I v)
    (hI : IsOpen I)
    (hder : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => u s x) (v t x) t)
    {t : ℝ} (ht : t ∈ I) (x w : X) :
    HasDerivAt (fun s => fderiv ℝ (u s) x w) (fderiv ℝ (v t) x w) t := by
  refine hasDerivAt_of_tendstoUniformlyOn hI (hv.diffQuot x w) ?_
    (fun _ hz => (h.diffQuot x w).tendsto_at hz) ht
  exact Eventually.of_forall fun _ _ hz => ((hder _ hz _).sub (hder _ hz x)).const_smul _

lemma differentiableAt [FiniteDimensional ℝ X] (h : SpatialBounds I u) (hI : IsOpen I)
    (hder : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => u s x) (v t x) t)
    (hv : ContinuousOn (fun p => v p.1 p.2) (I ×ˢ univ))
    {p : ℝ × X} (hp : p.1 ∈ I) :
    DifferentiableAt ℝ (fun q => u q.1 q.2) p := by
  have hn : I ×ˢ univ ∈ 𝓝 p := (hI.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩
  have hu : ∀ x, ContinuousOn (fun t => u t x) I :=
    fun _ _ ht => (hder _ ht _).continuousAt.continuousWithinAt
  refine (hasStrictFDerivAt_uncurry_coprod (f := u)
    (f₁ := fun t x => ContinuousLinearMap.toSpanSingleton ℝ (v t x))
    (f₂ := fun t x => fderiv ℝ (u t) x) ?_ ?_ ?_
    ((h.continuousOn_fderiv hu).continuousAt hn)).differentiableAt
  · exact eventually_of_mem hn fun _ hq => (hder _ hq.1 _).hasFDerivAt
  · exact eventually_of_mem hn fun _ hq => (h.diff _ hq.1 _).hasFDerivAt
  · refine ContinuousOn.continuousAt ?_ hn
    exact continuousOn_clm_apply.mpr fun _ => continuousOn_const.smul hv

end SpatialBounds

end

public section
open Extensions

local notation "Y" => Fin 4 → ℝ
local notation "X" => Fin 3 → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u v : Y → E} {I : Set ℝ} {y : Y} {r : ℝ} {m k : ℕ}

/-! ## Slices -/

lemma spd_eq_pd (hu : DifferentiableAt ℝ u y) (i : Fin 3) :
    spd i u y = pd i.succ u y := by
  have hu' : DifferentiableAt ℝ u (tx (y 0) (sp y)) := by rwa [tx_sp]
  exact (pd_tx_right hu' i).trans (by rw [tx_sp])

lemma HSlab.continuousOn_time (hu : HSlab m I u r) (x : X) :
    ContinuousOn (fun t => slice u t x) I :=
  hu.continuousOn.comp (continuousOn_id.tx continuousOn_const) (fun _ ht => ht)

variable [FiniteDimensional ℝ E]

lemma HSlab.of_slice (hm : 3 ≤ m) (hr : 0 ≤ r)
    (hb : ∀ t ∈ I, HBall m (slice u t) r)
    (hc : ∀ x, ContinuousOn (fun t => slice u t x) I) :
    HSlab m I u r := by
  refine ⟨hr, ?_, hb⟩
  have hc' : ContinuousOn (fun p => slice u p.1 p.2) (I ×ˢ univ) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' _ _
      (fun _ ht => ((hb _ ht).lipschitzWith hm).lipschitzOnWith)
      (fun x _ => hc x)
  exact (hc'.comp (txCLE 3).symm.continuous.continuousOn (fun _ hy => ⟨hy, trivial⟩)).congr
    (fun y _ => (slice_sp u y).symm)

private lemma HSlab.spatialBounds (hu : HSlab m I u r) (hm : 4 ≤ m) :
    SpatialBounds I (slice u) := by
  have hm' : 3 ≤ m := by omega
  exact
    { diff := fun _ ht => ((hu.ball _ ht).contDiff_one hm').differentiable one_ne_zero
      lip_fderiv := ⟨_, fun _ ht => ((hu.ball _ ht).fderiv hm' hm).lipschitzWith le_rfl⟩ }

lemma HSlab.spd (hu : HSlab m I u r) (hm : 4 ≤ m) (i : Fin 3) :
    HSlab (m - 1) I (spd i u) r := by
  refine ⟨hu.nonneg, ?_, fun t ht => ?_⟩
  · have h := (hu.spatialBounds hm).continuousOn_fderiv hu.continuousOn_time
    exact (h.comp (txCLE 3).symm.continuous.continuousOn (fun _ hy => ⟨hy, trivial⟩)).clm_apply
      continuousOn_const
  · rw [slice_spd]
    exact (hu.ball _ ht).pd (by omega) (by omega) i

/-- Combining with a continuous time derivative yields joint differentiability,
and identifies the spacetime partial. -/
lemma HSlab.differentiable (hu : HSlab m I u r) (hI : IsOpen I) (hm : 4 ≤ m)
    (hv : ContinuousOn v (slab I))
    (hder : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => slice u s x) (v (tx t x)) t) :
    (∀ y ∈ slab I, DifferentiableAt ℝ u y) ∧ EqOn (pd 0 u) v (slab I) := by
  have hd (y) (hy : y ∈ slab I) : DifferentiableAt ℝ u y := by
    have hv' : ContinuousOn (fun p => slice v p.1 p.2) (I ×ˢ univ) :=
      hv.comp (txCLE 3).continuous.continuousOn (fun _ hp => hp.1)
    have h := (hu.spatialBounds hm).differentiableAt hI hder hv'
      (p := (txCLE 3).symm y) hy
    exact (h.comp y (txCLE 3).symm.differentiableAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (slice_sp u z).symm)
  refine ⟨hd, eqOn_slab_iff.mpr fun t ht => funext fun x => ?_⟩
  exact (hasDerivAt_tx_left (hd (tx t x) ht)).unique (hder t ht x)

lemma HSlab.mixed_succ (hu : HSlab m I u r) (hI : IsOpen I) (hm : 4 ≤ m)
    (hv : HMixed (m - 1) k I v r)
    (hder : ∀ t ∈ I, ∀ x, HasDerivAt (fun s => slice u s x) (v (tx t x)) t) :
    HMixed m (k + 1) I u r := by
  obtain ⟨hd, he⟩ := hu.differentiable hI hm hv.continuousOn hder
  exact (hMixed_succ_of_open hI).mpr ⟨hu, hd, hv.congr hI he⟩

lemma HSlab.succ (hu : HSlab m I u r) (hm : 3 ≤ m)
    (h : ∀ i, HSlab m I (PDE.spd i u) r) :
    HSlab (m + 1) I u (2 * r) := by
  refine ⟨mul_nonneg zero_le_two hu.nonneg, hu.continuousOn, fun t ht => ?_⟩
  refine (hu.ball _ ht).succ ((hu.ball _ ht).contDiff_one hm) (fun i => ?_)
  rw [← slice_spd]
  exact (h i).ball _ ht

/-! ## Mixed derivatives -/

/-- Commute the time derivative with a spatial derivative (one time derivative suffices). -/
lemma HMixed.hasDerivAt_spd (hu : HMixed m (k + 1) I u r) (hI : IsOpen I) (hm : 5 ≤ m)
    (i : Fin 3) (t : ℝ) (ht : t ∈ I) (x : X) :
    HasDerivAt (fun s => slice (spd i u) s x) (spd i (pd 0 u) (tx t x)) t := by
  obtain ⟨hu₀, hd, hu₁⟩ := (hMixed_succ_of_open hI).mp hu
  have hder (s : ℝ) (hs : s ∈ I) (z : X) :
      HasDerivAt (fun t => slice u t z) (slice (pd 0 u) s z) s :=
    hasDerivAt_tx_left (hd (tx s z) hs)
  simp only [slice_spd]
  rw [spd, sp_tx, tx_zero]
  exact (hu₀.spatialBounds (by omega)).hasDerivAt_fderiv
    (hu₁.hSlab.spatialBounds (by omega)) hI hder ht x _

/-- Spatial differentiation: costs one spatial order but no time order. -/
lemma HMixed.spd (hu : HMixed m k I u r) (hI : IsOpen I) (hm : k + 6 ≤ m) (i : Fin 3) :
    HMixed (m - 1) k I (spd i u) r := by
  induction k generalizing m u with
  | zero => exact hMixed_zero.mpr (hu.hSlab.spd (by omega) i)
  | succ k ih =>
    exact (hu.hSlab.spd (by omega) i).mixed_succ hI (by omega)
      (ih (hMixed_succ.mp hu).2.2 (by omega))
      (hu.hasDerivAt_spd hI (by omega) i)

lemma HMixed.pd_space (hu : HMixed m k I u r) (hI : IsOpen I) (hm : k + 6 ≤ m)
    (hd : ∀ y ∈ slab I, DifferentiableAt ℝ u y) (i : Fin 3) :
    HMixed (m - 1) k I (pd i.succ u) r :=
  (hu.spd hI hm i).congr hI (fun _ hy => (spd_eq_pd (hd _ hy) i).symm)

lemma HMixed.pd (hu : HMixed m (k + 1) I u r) (hI : IsOpen I) (hm : k + 7 ≤ m) (i : Fin 4) :
    HMixed (m - 1) k I (pd i u) r := by
  cases i using Fin.cases with
  | zero => exact (hMixed_succ.mp hu).2.2
  | succ j =>
    have h := hu.pd_space hI hm ((hMixed_succ_of_open hI).mp hu).2.1 j
    exact h.lower le_rfl (Nat.le_succ k)

omit [FiniteDimensional ℝ E] in
lemma HFull.diffAt (hu : HFull m I u r) (hm : 7 ≤ m) (hy : y ∈ slab I) :
    DifferentiableAt ℝ u y :=
  hu.differentiableAt (by omega) hy

lemma HFull.pd (hu : HFull m I u r) (hI : IsOpen I) (hm : 7 ≤ m) (i : Fin 4) :
    HFull (m - 1) I (pd i u) r := by
  have h : HMixed m ((m - 1 - 6) + 1) I u r := by
    rw [show m - 1 - 6 + 1 = m - 6 by omega]
    exact hu
  exact h.pd hI (by omega) i

lemma HFull.pds (hu : HFull m I u r) (hI : IsOpen I) (l : List (Fin 4))
    (hm : l.length + 6 ≤ m) :
    HFull (m - l.length) I (pds l u) r := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    rw [List.length_cons] at hm
    rw [List.length_cons, ← Nat.sub_sub]
    exact (ih (by omega)).pd hI (by omega) i

/-- Upgrade from control of all partial derivatives. -/
lemma HFull.succ (hu : HFull m I u r) (hI : IsOpen I) (hm : 7 ≤ m)
    (h : ∀ i, HFull m I (SmoothBranching.pd i u) r) :
    HFull (m + 1) I u (2 * r) := by
  unfold HFull
  rw [show m + 1 - 6 = m - 6 + 1 by omega]
  refine (hMixed_succ_of_open hI).mpr ⟨?_, fun _ hy => hu.diffAt hm hy, ?_⟩
  · exact hu.hSlab.succ (by omega) fun i =>
      (h i.succ).hSlab.congr (fun _ hy => spd_eq_pd (hu.diffAt hm hy) i)
  · exact (h 0).mono (le_mul_of_one_le_left hu.nonneg one_le_two)

/-! ## Gradients -/

lemma HMixed.grad (hu : HMixed m (k + 1) I u r) (hI : IsOpen I) (hm : k + 7 ≤ m) :
    HMixed (m - 1) k I (grad u) r :=
  HMixed.pi fun i => hu.pd hI hm i

lemma HFull.grad (hu : HFull m I u r) (hI : IsOpen I) (hm : 7 ≤ m) :
    HFull (m - 1) I (grad u) r :=
  HMixed.pi fun i => hu.pd hI hm i

lemma HFull.upgrade (hu : HFull m I u r) (hI : IsOpen I) (hm : 7 ≤ m)
    (hg : HFull m I (SmoothBranching.grad u) r) :
    HFull (m + 1) I u (2 * r) :=
  hu.succ hI hm (fun i => hg.apply i)

/-! ## Filter wrappers -/

namespace OK

variable {ι : Type*} {l : Filter ι} {U V : ι → Y → E} {d : ι → ℝ}

lemma s_spd (hu : OK (HSlab m I) l U d) (hm : 4 ≤ m) (i : Fin 3) :
    OK (HSlab (m - 1) I) l (fun a => spd i (U a)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.spd hm i)

lemma m_spd (hu : OK (HMixed m k I) l U d) (hI : IsOpen I) (hm : k + 6 ≤ m) (i : Fin 3) :
    OK (HMixed (m - 1) k I) l (fun a => spd i (U a)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.spd hI hm i)

lemma m_pd_space (hu : OK (HMixed m k I) l U d) (hI : IsOpen I) (hm : k + 6 ≤ m)
    (hd : ∀ᶠ a in l, ∀ y ∈ slab I, DifferentiableAt ℝ (U a) y) (i : Fin 3) :
    OK (HMixed (m - 1) k I) l (fun a => pd i.succ (U a)) d :=
  hu.imp (hd.mono fun _ hd _ h => h.pd_space hI hm hd i)

lemma m_pd (hu : OK (HMixed m (k + 1) I) l U d) (hI : IsOpen I) (hm : k + 7 ≤ m)
    (i : Fin 4) :
    OK (HMixed (m - 1) k I) l (fun a => pd i (U a)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.pd hI hm i)

lemma m_grad (hu : OK (HMixed m (k + 1) I) l U d) (hI : IsOpen I) (hm : k + 7 ≤ m) :
    OK (HMixed (m - 1) k I) l (fun a => grad (U a)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.grad hI hm)

lemma f_pd (hu : OK (HFull m I) l U d) (hI : IsOpen I) (hm : 7 ≤ m) (i : Fin 4) :
    OK (HFull (m - 1) I) l (fun a => pd i (U a)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.pd hI hm i)

lemma f_grad (hu : OK (HFull m I) l U d) (hI : IsOpen I) (hm : 7 ≤ m) :
    OK (HFull (m - 1) I) l (fun a => grad (U a)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.grad hI hm)

lemma f_pds (hu : OK (HFull m I) l U d) (hI : IsOpen I) (L : List (Fin 4))
    (hm : L.length + 6 ≤ m) :
    OK (HFull (m - L.length) I) l (fun a => pds L (U a)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.pds hI L hm)

lemma f_upgrade (hu : OK (HFull m I) l U d) (hI : IsOpen I) (hm : 7 ≤ m)
    (hg : OK (HFull m I) l (fun a => grad (U a)) d) :
    OK (HFull (m + 1) I) l U d :=
  hu.imp₂_mul hg zero_lt_two (Eventually.of_forall fun _ _ h => h.upgrade hI hm)

/-! ## Time regularity bootstrap -/

lemma s_mixed_succ (hu : OK (HSlab m I) l U d) (hI : IsOpen I) (hm : 4 ≤ m)
    (hv : OK (HMixed (m - 1) k I) l V d)
    (hder : ∀ᶠ a in l, ∀ t ∈ I, ∀ x,
      HasDerivAt (fun s => slice (U a) s x) (V a (tx t x)) t) :
    OK (HMixed m (k + 1) I) l U d :=
  hu.imp₂ hv (hder.mono fun _ hd _ h h' => h.mixed_succ hI hm h' hd)

/-- Bootstrap full spacetime control at scale `d` starting from spatial control.
We assume a pointwise-in-space time derivative `V`, such that bounds on `U` through
time order `k` imply bounds on `V` (same time order, spatial order lowered by one). -/
lemma s_bootstrap (hu : OK (HSlab m I) l U d) (hI : IsOpen I)
    (hder : ∀ᶠ a in l, ∀ t ∈ I, ∀ x,
      HasDerivAt (fun s => slice (U a) s x) (V a (tx t x)) t)
    (hstep : ∀ j, j + 7 ≤ m → OK (HMixed m j I) l U d → OK (HMixed (m - 1) j I) l V d) :
    OK (HFull m I) l U d := by
  suffices ∀ j ≤ m - 6, OK (HMixed m j I) l U d from this _ le_rfl
  intro j hj
  induction j with
  | zero => exact hu.s_mixed
  | succ j ih =>
    exact hu.s_mixed_succ hI (by omega) (hstep j (by omega) (ih (by omega))) hder

/-! ## Gradients of differences -/

omit [FiniteDimensional ℝ E] in
private lemma grad_sub {u v : Y → E} {y : Y}
    (hu : DifferentiableAt ℝ (u - v) y) (hv : DifferentiableAt ℝ v y) :
    grad (u - v) y = grad u y - grad v y := by
  have h := hu.add hv
  rw [sub_add_cancel] at h
  exact funext fun _ => pd_sub h hv

lemma f_grad_sub (hu : OK (HFull m I) l (fun a => U a - V a) d)
    (hI : IsOpen I) (hm : 7 ≤ m)
    (hv : ∀ᶠ a in l, ∀ y ∈ slab I, DifferentiableAt ℝ (V a) y) :
    OK (HFull (m - 1) I) l (fun a => grad (U a) - grad (V a)) d := by
  refine hu.imp (hv.mono fun a hv _ h => (h.grad hI hm).congr hI (fun y hy => ?_))
  exact (grad_sub (h.diffAt hm hy) (hv y hy)).symm

lemma f_upgrade_sub (hu : OK (HFull m I) l (fun a => U a - V a) d)
    (hI : IsOpen I) (hm : 7 ≤ m)
    (hv : ∀ᶠ a in l, ∀ y ∈ slab I, DifferentiableAt ℝ (V a) y)
    (hg : OK (HFull m I) l (fun a => grad (U a) - grad (V a)) d) :
    OK (HFull (m + 1) I) l (fun a => U a - V a) d := by
  refine hu.f_upgrade hI hm (hu.imp₂ hg (hv.mono fun a hv _ h h' => h'.congr hI fun y hy => ?_))
  exact grad_sub (h.diffAt hm hy) (hv y hy)

end OK

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
