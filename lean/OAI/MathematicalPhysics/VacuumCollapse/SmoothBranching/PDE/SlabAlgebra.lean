module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Algebraic operations and nonlinear estimates on slab balls

## Overview (linear)

Slab analogues of linear Sobolev estimates. Since `HMixed` asks for
differentiability on neighborhoods, these operations are well behaved for
any time set; in particular, the `AddBallLike` instances need no hypotheses.

We provide the operations in the `OK` (big-O) style. Lemmas prefixed
`OK.m_*` are for mixed balls, hence also for full balls (some operations
there have specialized versions named `OK.f_*`). Purely spatial estimates
can use `OK.s_mixed` to pass from slab to mixed notation with time order
zero, then `OK.m_slab` to return. `OK.m_mapsTo` tracks uniform range
control and `OK.m_succ_iff` assembles estimates one time order at a time.

## Overview (nonlinear)

With a little spatial headroom (`k+4 ≤ m`) these balls have algebra
estimates and Lipschitz composition estimates, without spatial derivative
loss. Only laws for **mixed** balls are needed: full balls are a special
case and slab balls are the case `k=0`.

* `HMixed.mul_estimate`, `HMixed.comp_compact_estimate`,
  `HMixed.comp_lip_estimate`: quantitative bounds uniform in the slab
  (the last assumes open time set).
* `OK.m_mul`, `OK.m_comp`, `OK.m_comp_sub`: big-O forms.

The base spatial estimates are just the Sobolev ones slicewise. Then
induct on the number of time derivatives, lowering the spatial order at
the same time; for the Lipschitz estimate, use a secant map.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

local notation "X" => Fin 3 → ℝ
local notation "Y" => Fin 4 → ℝ

universe v₁

variable {m k : ℕ} {I : Set ℝ} {ι : Type*} {l : Filter ι} {d : ι → ℝ}

/-! ## Linear estimates -/

section Linear

variable {n j : ℕ} {J : Set ℝ} {r s : ℝ}
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {α : Type*} [Fintype α] {G : α → Type*}
  [∀ a, NormedAddCommGroup (G a)] [∀ a, NormedSpace ℝ (G a)]

section Balls

variable {u v : Y → E} {w : Y → F} {p : Y → E × F} {g : Y → ∀ a, G a}

namespace HSlab

lemma const (m : ℕ) (I : Set ℝ) (z : E) :
    HSlab m I (fun _ => z) ‖z‖ :=
  ⟨norm_nonneg _, continuousOn_const, fun _ _ => HBall.const ..⟩

lemma zero : HSlab m I (0 : Y → E) 0 :=
  (const m I (0 : E)).mono norm_zero.le

lemma clm (hu : HSlab m I u r) (L : E →L[ℝ] F) :
    HSlab m I (fun y => L (u y)) (‖L‖ * r) :=
  ⟨mul_nonneg (norm_nonneg _) hu.nonneg, L.continuous.comp_continuousOn hu.continuousOn,
    fun t ht => (hu.ball t ht).clm L⟩

lemma smul (hu : HSlab m I u r) (c : ℝ) :
    HSlab m I (c • u) (|c| * r) :=
  ⟨mul_nonneg (abs_nonneg _) hu.nonneg, hu.continuousOn.const_smul c,
    fun t ht => (hu.ball t ht).smul c⟩

lemma neg (hu : HSlab m I u r) : HSlab m I (-u) r :=
  ⟨hu.nonneg, hu.continuousOn.neg, fun t ht => (hu.ball t ht).neg⟩

lemma add (hu : HSlab m I u r) (hv : HSlab m I v s) :
    HSlab m I (u + v) (r + s) :=
  ⟨add_nonneg hu.nonneg hv.nonneg, hu.continuousOn.add hv.continuousOn,
    fun t ht => (hu.ball t ht).add (hv.ball t ht)⟩

lemma sub (hu : HSlab m I u r) (hv : HSlab m I v s) :
    HSlab m I (u - v) (r + s) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

instance : AddBallLike (HSlab (E := E) m I) where
  mono := mono
  nonneg := nonneg
  zero := zero
  add := add
  neg := neg

lemma prodMk (hu : HSlab m I u r) (hw : HSlab m I w s) :
    HSlab m I (fun y => (u y, w y)) (max r s) :=
  ⟨hu.nonneg.trans (le_max_left ..), hu.continuousOn.prodMk hw.continuousOn,
    fun t ht => (hu.ball t ht).prodMk (hw.ball t ht)⟩

lemma prodMk_same (hu : HSlab m I u r) (hw : HSlab m I w r) :
    HSlab m I (fun y => (u y, w y)) r := by
  simpa only [max_self] using hu.prodMk hw

lemma fst (hp : HSlab m I p r) : HSlab m I (fun y => (p y).1) r :=
  ⟨hp.nonneg, hp.continuousOn.fst, fun t ht => (hp.ball t ht).fst⟩

lemma snd (hp : HSlab m I p r) : HSlab m I (fun y => (p y).2) r :=
  ⟨hp.nonneg, hp.continuousOn.snd, fun t ht => (hp.ball t ht).snd⟩

lemma pi [Nonempty α] (h : ∀ a, HSlab m I (fun y => g y a) r) :
    HSlab m I g r :=
  ⟨(h (Classical.arbitrary α)).nonneg, continuousOn_pi.mpr (fun a => (h a).continuousOn),
    fun t ht => HBall.pi (fun a => (h a).ball t ht)⟩

lemma apply (hg : HSlab m I g r) (a : α) :
    HSlab m I (fun y => g y a) r :=
  ⟨hg.nonneg, continuousOn_pi.mp hg.continuousOn a,
    fun t ht => (hg.ball t ht).apply a⟩

lemma norm_le (hu : HSlab m I u r) (hm : 2 ≤ m)
    {y : Y} (hy : y ∈ slab I) : ‖u y‖ ≤ embConst * r := by
  simpa only [slice_sp] using (hu.ball (y 0) hy).norm_le hm (sp y)

end HSlab

namespace HMixed

lemma const (m k : ℕ) (I : Set ℝ) (z : E) :
    HMixed m k I (fun _ => z) ‖z‖ := by
  induction k generalizing m z with
  | zero => exact hMixed_zero.mpr (HSlab.const ..)
  | succ k ih =>
    refine hMixed_succ.mpr ⟨HSlab.const ..,
      fun _ _ => Eventually.of_forall fun _ => differentiableAt_const z, ?_⟩
    have he : pd (0 : Fin 4) (fun _ => z) = fun _ => 0 := funext fun _ => pd_const z
    rw [he]
    exact (ih _ 0).mono (norm_zero.le.trans (norm_nonneg _))

lemma zero : HMixed m k I (0 : Y → E) 0 :=
  (const m k I (0 : E)).mono norm_zero.le

lemma clm (hu : HMixed m k I u r) (L : E →L[ℝ] F) :
    HMixed m k I (fun y => L (u y)) (‖L‖ * r) := by
  induction k generalizing m u with
  | zero => exact hMixed_zero.mpr (hu.hSlab.clm L)
  | succ k ih =>
    obtain ⟨h, hd, h'⟩ := hMixed_succ.mp hu
    refine hMixed_succ.mpr ⟨h.clm L, fun y hy => ?_, (ih h').congr_nhds fun y hy => ?_⟩
    · exact (hd y hy).mono fun z hz => L.differentiableAt.comp z hz
    · filter_upwards [hd y hy] with z hz
      exact pd_clm_comp L hz

lemma clm_of_le (hu : HMixed m k I u r) (L : E →L[ℝ] F) (hs : ‖L‖ ≤ s) :
    HMixed m k I (fun y => L (u y)) (s * r) :=
  (hu.clm L).mono (mul_le_mul_of_nonneg_right hs hu.nonneg)

lemma clm_of_le_one (hu : HMixed m k I u r) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    HMixed m k I (fun y => L (u y)) r := by
  simpa only [one_mul] using hu.clm_of_le L hL

lemma smul (hu : HMixed m k I u r) (c : ℝ) :
    HMixed m k I (c • u) (|c| * r) := by
  refine hu.clm_of_le (c • ContinuousLinearMap.id ℝ E) ?_
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_id_le ..)

lemma neg (hu : HMixed m k I u r) : HMixed m k I (-u) r := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hu.smul (-1)

lemma add (hu : HMixed m k I u r) (hv : HMixed m k I v s) :
    HMixed m k I (u + v) (r + s) := by
  induction k generalizing m u v with
  | zero => exact hMixed_zero.mpr (hu.hSlab.add hv.hSlab)
  | succ k ih =>
    obtain ⟨h, hd, h'⟩ := hMixed_succ.mp hu
    obtain ⟨g, gd, g'⟩ := hMixed_succ.mp hv
    refine hMixed_succ.mpr ⟨h.add g, fun y hy => ?_, (ih h' g').congr_nhds fun y hy => ?_⟩
    · exact ((hd y hy).and (gd y hy)).mono fun _ dz => dz.1.add dz.2
    · filter_upwards [hd y hy, gd y hy] with z hz gz
      exact pd_add hz gz

lemma sub (hu : HMixed m k I u r) (hv : HMixed m k I v s) :
    HMixed m k I (u - v) (r + s) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

instance : AddBallLike (HMixed (E := E) m k I) where
  mono := mono
  nonneg := nonneg
  zero := zero
  add := add
  neg := neg

lemma prodMk (hu : HMixed m k I u r) (hw : HMixed m k I w s) :
    HMixed m k I (fun y => (u y, w y)) (max r s) := by
  induction k generalizing m u w with
  | zero => exact hMixed_zero.mpr (hu.hSlab.prodMk hw.hSlab)
  | succ k ih =>
    obtain ⟨h, hd, h'⟩ := hMixed_succ.mp hu
    obtain ⟨g, gd, g'⟩ := hMixed_succ.mp hw
    refine hMixed_succ.mpr ⟨h.prodMk g, fun y hy => ?_, (ih h' g').congr_nhds fun y hy => ?_⟩
    · exact ((hd y hy).and (gd y hy)).mono fun _ dz => dz.1.prodMk dz.2
    · filter_upwards [hd y hy, gd y hy] with z hz gz
      exact pd_prodMk hz gz

lemma prodMk_same (hu : HMixed m k I u r) (hw : HMixed m k I w r) :
    HMixed m k I (fun y => (u y, w y)) r := by
  simpa only [max_self] using hu.prodMk hw

lemma fst (hp : HMixed m k I p r) : HMixed m k I (fun y => (p y).1) r :=
  hp.clm_of_le_one (ContinuousLinearMap.fst ℝ E F) (ContinuousLinearMap.norm_fst_le ..)

lemma snd (hp : HMixed m k I p r) : HMixed m k I (fun y => (p y).2) r :=
  hp.clm_of_le_one (ContinuousLinearMap.snd ℝ E F) (ContinuousLinearMap.norm_snd_le ..)

lemma pi [Nonempty α] (h : ∀ a, HMixed m k I (fun y => g y a) r) :
    HMixed m k I g r := by
  induction k generalizing m g with
  | zero => exact hMixed_zero.mpr (HSlab.pi fun a => (h a).hSlab)
  | succ k ih =>
    have hd (y : Y) (hy : y ∈ slab I) : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z := by
      simp only [differentiableAt_pi, eventually_all]
      exact fun a => (hMixed_succ.mp (h a)).2.1 y hy
    refine hMixed_succ.mpr ⟨HSlab.pi fun a => (h a).hSlab, hd, ih fun a => ?_⟩
    refine (hMixed_succ.mp (h a)).2.2.congr_nhds fun y hy => ?_
    filter_upwards [hd y hy] with z hz
    exact (pd_apply hz a).symm

lemma apply (hg : HMixed m k I g r) (a : α) :
    HMixed m k I (fun y => g y a) r :=
  hg.clm_of_le_one (ContinuousLinearMap.proj a) <|
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
      (norm_le_pi_norm x a).trans_eq (one_mul _).symm

lemma norm_le (hu : HMixed m k I u r) (hm : 2 ≤ m)
    {y : Y} (hy : y ∈ slab I) : ‖u y‖ ≤ embConst * r :=
  hu.hSlab.norm_le hm hy

end HMixed

end Balls

/-- Spatial data viewed as a time-independent field. -/
lemma HBall.stationary [FiniteDimensional ℝ E] {f : X → E} (hf : HBall m f r) (hm : 3 ≤ m) :
    HMixed m k I (fun y => f (sp y)) r := by
  let L : Y →L[ℝ] X := (ContinuousLinearMap.snd ℝ ℝ X).comp
    (txCLE 3).symm.toContinuousLinearMap
  have hd := (hf.contDiff (k := 1) hm).differentiable (by rw [Nat.cast_one]; exact one_ne_zero)
  have h := hd.comp L.differentiable
  have hs : HSlab m I (fun y => f (sp y)) r := by
    refine ⟨hf.nonneg, h.continuous.continuousOn, fun t _ => ?_⟩
    change HBall m (fun x => f (sp (tx t x))) r
    simpa only [sp_tx] using hf
  cases k with
  | zero => exact hMixed_zero.mpr hs
  | succ k =>
    refine hMixed_succ.mpr ⟨hs, fun _ _ => Eventually.of_forall h, ?_⟩
    have hz : L (Pi.single 0 1) = 0 := by
      funext i
      change (Pi.single 0 1 : Y) i.succ = 0
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) _
    have he : SmoothBranching.pd (0 : Fin 4) (fun y => f (sp y)) = 0 := by
      funext y
      change SmoothBranching.pd 0 (f ∘ L) y = 0
      rw [pd_comp (hd _) L.differentiableAt, pd_clm, hz, map_zero]
    rw [he]
    exact HMixed.zero.mono hf.nonneg

/-! ## Linear estimates: filter-wise wrappers -/

namespace OK

variable {u v : ι → Y → E} {w : ι → Y → F} {p : ι → Y → E × F} {g : ι → Y → ∀ a, G a}

lemma s_mixed (hu : OK (HSlab m I) l u d) : OK (HMixed m 0 I) l u d :=
  hu.imp (Eventually.of_forall fun _ _ => hMixed_zero.mpr)

lemma m_slab (hu : OK (HMixed m k I) l u d) : OK (HSlab m I) l u d :=
  hu.imp (Eventually.of_forall fun _ _ => HMixed.hSlab)

lemma m_lower (hu : OK (HMixed m k I) l u d) (hn : n ≤ m) (hj : j ≤ k) :
    OK (HMixed n j I) l u d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.lower hn hj)

lemma f_lower (hu : OK (HFull m I) l u d) (hn : n ≤ m) :
    OK (HFull n I) l u d :=
  hu.m_lower hn (Nat.sub_le_sub_right hn _)

lemma m_restrict (hu : OK (HMixed m k I) l u d) (hJ : J ⊆ I) :
    OK (HMixed m k J) l u d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.restrict hJ)

lemma s_congr (hu : OK (HSlab m I) l u d) (he : ∀ᶠ i in l, EqOn (v i) (u i) (slab I)) :
    OK (HSlab m I) l v d :=
  hu.imp (he.mono fun _ hi _ h => h.congr hi)

lemma m_congr (hu : OK (HMixed m k I) l u d) (hI : IsOpen I)
    (he : ∀ᶠ i in l, EqOn (v i) (u i) (slab I)) :
    OK (HMixed m k I) l v d :=
  hu.imp (he.mono fun _ hi _ h => h.congr hI hi)

lemma m_slice (hu : OK (HMixed m k I) l u d) {t : ℝ} (ht : t ∈ I) :
    OK (HBall m) l (fun i => slice (u i) t) d :=
  hu.imp (Eventually.of_forall fun _ _ h => h.ball t ht)

lemma m_stationary [FiniteDimensional ℝ E] {f : ι → X → E}
    (hf : OK (HBall m) l f d) (hm : 3 ≤ m) :
    OK (HMixed m k I) l (fun i y => f i (sp y)) d :=
  hf.imp (Eventually.of_forall fun _ _ h => h.stationary hm)

lemma m_diff (hu : OK (HMixed m k I) l u d) (hk : 1 ≤ k) :
    ∀ᶠ i in l, ∀ y ∈ slab I, DifferentiableAt ℝ (u i) y := by
  obtain ⟨_, _, h⟩ := hu
  exact h.mono fun _ hi _ hy => hi.differentiableAt hk hy

lemma m_dt (hu : OK (HMixed m (k + 1) I) l u d) :
    OK (HMixed (m - 1) k I) l (fun i => pd 0 (u i)) d :=
  hu.imp (Eventually.of_forall fun _ _ h => (hMixed_succ.mp h).2.2)

lemma m_succ_iff (hI : IsOpen I) :
    OK (HMixed m (k + 1) I) l u d ↔
      OK (HSlab m I) l u d ∧
      (∀ᶠ i in l, ∀ y ∈ slab I, DifferentiableAt ℝ (u i) y) ∧
      OK (HMixed (m - 1) k I) l (fun i => pd 0 (u i)) d := by
  constructor
  · exact fun h => ⟨h.m_slab, h.m_diff (Nat.succ_pos k), h.m_dt⟩
  · rintro ⟨hu, hd, hdt⟩
    exact hu.imp₂ hdt (hd.mono fun _ hi _ h h' => (hMixed_succ_of_open hI).mpr ⟨h, hi, h'⟩)

lemma m_const {z : ι → E} (hz : OK NormBall l z d) :
    OK (HMixed m k I) l (fun i _ => z i) d :=
  hz.imp (Eventually.of_forall fun _ _ h => (HMixed.const ..).mono h)

lemma m_good_const (z : E) : Good (HMixed m k I) l (fun _ _ => z) :=
  of_bound (Eventually.of_forall fun _ => HMixed.const ..)

lemma m_clm (hu : OK (HMixed m k I) l u d) (L : E →L[ℝ] F) :
    OK (HMixed m k I) l (fun i y => L (u i y)) d := by
  apply hu.imp_mul (C := max ‖L‖ 1) (zero_lt_one.trans_le (le_max_right ..))
  exact Eventually.of_forall fun _ _ h => h.clm_of_le L (le_max_left ..)

lemma m_prodMk (hu : OK (HMixed m k I) l u d) (hw : OK (HMixed m k I) l w d) :
    OK (HMixed m k I) l (fun i y => (u i y, w i y)) d :=
  hu.imp₂ hw (Eventually.of_forall fun _ _ => HMixed.prodMk_same)

lemma m_fst (hp : OK (HMixed m k I) l p d) :
    OK (HMixed m k I) l (fun i y => (p i y).1) d :=
  hp.imp (Eventually.of_forall fun _ _ => HMixed.fst)

lemma m_snd (hp : OK (HMixed m k I) l p d) :
    OK (HMixed m k I) l (fun i y => (p i y).2) d :=
  hp.imp (Eventually.of_forall fun _ _ => HMixed.snd)

lemma m_pi [Nonempty α] (h : ∀ a, OK (HMixed m k I) l (fun i y => g i y a) d) :
    OK (HMixed m k I) l g d := by
  obtain ⟨C, hC, h'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.mpr fun a => (h a).large)).exists
  exact ⟨C, hC, (eventually_all.mpr h').mono fun _ hi => HMixed.pi hi⟩

lemma m_apply (hg : OK (HMixed m k I) l g d) (a : α) :
    OK (HMixed m k I) l (fun i y => g i y a) d :=
  hg.imp (Eventually.of_forall fun _ _ h => h.apply a)

lemma m_norm (hu : OK (HMixed m k I) l u d) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∀ y ∈ slab I, ‖u i y‖ ≤ C * d i := by
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨_, mul_pos embConst_pos hC, ?_⟩
  filter_upwards [h] with i hi y hy
  rw [mul_assoc]
  exact hi.norm_le hm hy

lemma m_small (hu : OK (HMixed m k I) l u d) (hd : Tendsto d l (𝓝 0)) (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y ∈ slab I, ‖u i y‖ ≤ ε := by
  filter_upwards [hu.small hd (div_pos hε embConst_pos)] with i hi y hy
  exact (hi.norm_le hm hy).trans_eq (mul_div_cancel₀ _ embConst_pos.ne')

variable [FiniteDimensional ℝ E]

lemma m_compact (hu : Good (HMixed m k I) l u) (hm : 2 ≤ m) :
    ∃ K : Set E, IsCompact K ∧ ∀ᶠ i in l, MapsTo (u i) (slab I) K := by
  obtain ⟨C, _, h⟩ := hu.bound
  let := FiniteDimensional.proper_real E
  refine ⟨_, isCompact_closedBall 0 (embConst * C), ?_⟩
  filter_upwards [h] with i hi y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hi.norm_le hm hy

/-- If `v` takes values in a fixed compact subset of `U`, we still have such
range control (possibly enlarged) after an o(1) perturbation. -/
lemma m_mapsTo (huv : OK (HMixed m k I) l (fun i => u i - v i) d)
    (hd : Tendsto d l (𝓝 0)) (hm : 2 ≤ m)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hv : ∀ᶠ i in l, MapsTo (v i) (slab I) K) :
    ∃ K' : Set E, IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ U ∧ ∀ᶠ i in l, MapsTo (u i) (slab I) K' := by
  obtain ⟨ε, hε, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  let := FiniteDimensional.proper_real E
  refine ⟨_, hK.cthickening, Metric.self_subset_cthickening K, hsub, ?_⟩
  filter_upwards [hv, huv.m_small hd hm hε] with i hvi hi y hy
  exact Metric.mem_cthickening_of_dist_le _ _ _ _ (hvi hy)
    ((dist_eq_norm ..).trans_le (hi y hy))

end OK

end Linear

/-! ## Bilinear products -/

section Products

variable {e : ι → ℝ}

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma HSlab.mul_estimate (L : E →L[ℝ] F →L[ℝ] G) (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃I : Set ℝ⦄ ⦃u : Y → E⦄ ⦃v : Y → F⦄ ⦃r s : ℝ⦄,
      HSlab m I u r → HSlab m I v s →
        HSlab m I (fun y => L (u y) (v y)) (C * r * s) := by
  obtain ⟨C, hC, h⟩ := PDE.mul_estimate L (le_refl m) le_rfl (Nat.add_le_add_left hm m)
  refine ⟨C, hC, fun _ _ _ _ _ hu hv =>
    ⟨mul_nonneg (mul_nonneg hC.le hu.nonneg) hv.nonneg, ?_, fun t ht => ?_⟩⟩
  · exact (L.continuous.comp_continuousOn hu.continuousOn).clm_apply hv.continuousOn
  · exact h (hu.ball t ht) (hv.ball t ht)

lemma HMixed.mul_estimate (L : E →L[ℝ] F →L[ℝ] G) (hm : k + 3 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃I : Set ℝ⦄ ⦃u : Y → E⦄ ⦃v : Y → F⦄ ⦃r s : ℝ⦄,
      HMixed m k I u r → HMixed m k I v s →
        HMixed m k I (fun y => L (u y) (v y)) (C * r * s) := by
  induction k generalizing m with
  | zero =>
    simpa only [hMixed_zero] using HSlab.mul_estimate L hm
  | succ k ih =>
    obtain ⟨A, hA, hsl⟩ := HSlab.mul_estimate L (show 3 ≤ m by omega)
    obtain ⟨B, _, h⟩ := ih (show k + 3 ≤ m - 1 by omega)
    let C := max A (B + B)
    refine ⟨C, hA.trans_le (le_max_left ..), fun I u v r s hu hv => ?_⟩
    obtain ⟨_, hdu, hu'⟩ := hMixed_succ.mp hu
    obtain ⟨_, hdv, hv'⟩ := hMixed_succ.mp hv
    have hr {D} (hD : D ≤ C) : D * r * s ≤ C * r * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hu.nonneg) hv.nonneg
    refine hMixed_succ.mpr ⟨(hsl hu.hSlab hv.hSlab).mono (hr (le_max_left ..)), ?_, ?_⟩
    · intro y hy
      filter_upwards [hdu y hy, hdv y hy] with z huz hvz
      exact (L.differentiableAt.comp z huz).clm_apply hvz
    · -- Apply induction to each term in the product rule.
      refine HMixed.mono ?_ (hr (le_max_right ..))
      rw [add_mul, add_mul]
      have h₁ := h hu' (hv.lower (Nat.sub_le ..) (Nat.le_succ k))
      have h₂ := h (hu.lower (Nat.sub_le ..) (Nat.le_succ k)) hv'
      refine (h₁.add h₂).congr_nhds fun y hy => ?_
      filter_upwards [hdu y hy, hdv y hy] with z huz hvz
      exact pd_bilinear L huz hvz

variable {u : ι → Y → E} {v : ι → Y → F}

lemma OK.m_mul (hu : OK (HMixed m k I) l u d) (hv : OK (HMixed m k I) l v e)
    (L : E →L[ℝ] F →L[ℝ] G) (hm : k + 3 ≤ m) :
    OK (HMixed m k I) l (fun i y => L (u i y) (v i y)) (fun i => d i * e i) := by
  obtain ⟨_, hC, h⟩ := HMixed.mul_estimate L hm
  exact hu.imp_prod hv hC (Eventually.of_forall fun _ _ _ hu' => h hu')

lemma OK.m_mul_good (hu : OK (HMixed m k I) l u d) (hv : Good (HMixed m k I) l v)
    (L : E →L[ℝ] F →L[ℝ] G) (hm : k + 3 ≤ m) :
    OK (HMixed m k I) l (fun i y => L (u i y) (v i y)) d := by
  simpa only [mul_one] using hu.m_mul hv L hm

lemma OK.m_good_mul (hu : Good (HMixed m k I) l u) (hv : OK (HMixed m k I) l v d)
    (L : E →L[ℝ] F →L[ℝ] G) (hm : k + 3 ≤ m) :
    OK (HMixed m k I) l (fun i y => L (u i y) (v i y)) d := by
  simpa only [one_mul] using hu.m_mul hv L hm

end Products

/-! ## Composition -/

section Composition

variable {E F : Type v₁}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Set E} {Φ : E → F}

lemma HSlab.comp_compact_estimate (hm : 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ m Φ x) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃I : Set ℝ⦄ ⦃u : Y → E⦄, HSlab m I u r → MapsTo u (slab I) K →
      HSlab m I (fun y => Φ (u y)) C := by
  obtain ⟨C, hC, h⟩ := PDE.comp_compact_estimate hm hK hΦ r
  have hc : ContinuousOn Φ K := fun _ hx => (hΦ _ hx).continuousAt.continuousWithinAt
  refine ⟨C, hC, fun I u hu hKu =>
    ⟨hC.le, hc.comp hu.continuousOn hKu, fun t ht => ?_⟩⟩
  exact h (hu.ball t ht) fun x => hKu ((tx_mem_slab t x).mpr ht)

lemma HMixed.comp_compact_estimate (hm : k + 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ m Φ x) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃I : Set ℝ⦄ ⦃u : Y → E⦄, HMixed m k I u r → MapsTo u (slab I) K →
      HMixed m k I (fun y => Φ (u y)) C := by
  induction k generalizing m F with
  | zero =>
    simpa only [hMixed_zero] using HSlab.comp_compact_estimate hm hK hΦ r
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨A, hA, hsl⟩ := HSlab.comp_compact_estimate (by omega) hK hΦ r
      have hD (x) (hx : x ∈ K) : ContDiffAt ℝ m (fderiv ℝ Φ) x :=
        (hΦ x hx).fderiv_right (Nat.cast_succ _).symm.le
      obtain ⟨B, _, h⟩ := ih (show k + 4 ≤ m by omega) hD
      obtain ⟨C, _, hmul⟩ := HMixed.mul_estimate (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
        (show k + 3 ≤ m by omega)
      refine ⟨max A (C * B * r), hA.trans_le (le_max_left ..), fun I u hu hKu => ?_⟩
      obtain ⟨_, hd, hu'⟩ := hMixed_succ.mp hu
      have he (y : Y) (hy : y ∈ slab I) : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ Φ (u z) := by
        apply (hd y hy).self_of_nhds.continuousAt.eventually
        apply ((hΦ _ (hKu hy)).eventually (by simp)).mono
        exact fun _ hz => hz.differentiableAt (by simp)
      refine hMixed_succ.mpr ⟨(hsl hu.hSlab hKu).mono (le_max_left ..), ?_, ?_⟩
      · intro y hy
        -- Differentiability holds near each slab point.
        filter_upwards [hd y hy, he y hy] with z hz hΦz
        exact hΦz.comp z hz
      · -- Apply induction to DΦ(u), then the bilinear estimate to DΦ(u)[∂ₜu].
        refine HMixed.mono ?_ (le_max_right ..)
        have low := h (hu.lower (Nat.le_succ m) (Nat.le_succ k)) hKu
        refine (hmul low hu').congr_nhds fun y hy => ?_
        filter_upwards [hd y hy, he y hy] with z hz hΦz
        exact pd_fun_comp hΦz hz

/-- Composition is Lipschitz on bounded sets with range in a fixed compact
subset of the domain; as for spatial balls, no convexity is needed. -/
lemma HMixed.comp_lip_estimate (hm : k + 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ ((m : ℕ∞ω) + 1) Φ x) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃I : Set ℝ⦄ ⦃u v : Y → E⦄ ⦃d : ℝ⦄, IsOpen I →
      HMixed m k I u r → HMixed m k I v r →
      MapsTo u (slab I) K → MapsTo v (slab I) K →
      HMixed m k I (u - v) d →
      HMixed m k I (fun y => Φ (u y) - Φ (v y)) (C * d) := by
  obtain ⟨S, hS, hs, -⟩ := exists_secant m hK hΦ
  obtain ⟨A, hA, h⟩ := HMixed.comp_compact_estimate hm (hK.prod hK)
    (fun _ _ => hS.contDiffAt) r
  obtain ⟨B, hB, hmul⟩ := HMixed.mul_estimate (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (show k + 3 ≤ m by omega)
  refine ⟨B * A, mul_pos hB hA, fun I u v d hI hu hv hKu hKv hd => ?_⟩
  exact (hmul (h (hu.prodMk_same hv) fun _ hy => ⟨hKu hy, hKv hy⟩) hd).congr hI
    fun _ hy => hs _ (hKu hy) _ (hKv hy)

variable {u v : ι → Y → E}

lemma OK.m_comp (hu : Good (HMixed m k I) l u) (hm : k + 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ m Φ x) (hr : ∀ᶠ i in l, MapsTo (u i) (slab I) K) :
    Good (HMixed m k I) l (fun i y => Φ (u i y)) := by
  obtain ⟨r, _, hu⟩ := hu.bound
  obtain ⟨_, _, h⟩ := HMixed.comp_compact_estimate hm hK hΦ r
  exact of_bound ((hu.and hr).mono fun _ hi => h hi.1 hi.2)

lemma OK.m_comp_sub (hu : Good (HMixed m k I) l u) (hv : Good (HMixed m k I) l v)
    (hd : OK (HMixed m k I) l (fun i => u i - v i) d)
    (hI : IsOpen I) (hm : k + 4 ≤ m) (hK : IsCompact K)
    (hΦ : ∀ x ∈ K, ContDiffAt ℝ ((m : ℕ∞ω) + 1) Φ x)
    (hu' : ∀ᶠ i in l, MapsTo (u i) (slab I) K) (hv' : ∀ᶠ i in l, MapsTo (v i) (slab I) K) :
    OK (HMixed m k I) l (fun i y => Φ (u i y) - Φ (v i y)) d := by
  obtain ⟨r, _, h⟩ := hu.bound₂ hv
  simp only [mul_one] at h
  obtain ⟨_, hC, h'⟩ := HMixed.comp_lip_estimate hm hK hΦ r
  apply hd.imp_mul hC
  filter_upwards [h, hu', hv'] with i hi hui hvi
  exact fun _ => h' hI hi.1 hi.2 hui hvi

end Composition

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
