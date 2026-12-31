module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusPull -- internal
import Mathlib.Analysis.Real.Pi.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusTrace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace -- internal
import Mathlib.Analysis.InnerProductSpace.EuclideanDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

-- internal

/-!
# Integrals, moments and trace on DSS fields

Estimates uniform in period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

open scoped Accelerate FastAdditive

open MeasureTheory

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false

public section
noncomputable section

variable {d : ℕ} {E : Type} {k : ℕ}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t r q : ℝ} {φ : X d → ℝ} {f g : X d → E} {x : X d}

/-! ## Period integral

`periodIntegral`: integral against scale-invariant measure on
a fundamental domain (when period length positive).
-/

-- begin internal

private abbrev shell (d k : ℕ) := {x : X d | len x ∈ Ico 1 (2 ^ k)}

private lemma measurable_shell (d k : ℕ) : MeasurableSet (shell d k) :=
  measurableSet_Ico.preimage continuous_len.measurable

private lemma ne_shell (hx : x ∈ shell d k) : x ≠ 0 :=
  len_pos.mp (lt_of_lt_of_le zero_lt_one hx.1)

private lemma compact_len (d : ℕ) (a b : ℝ) : IsCompact {x : X d | len x ∈ Icc a b} :=
  (isCompact_closedBall 0 b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_len) fun x hx =>
    mem_closedBall_zero_iff.mpr ((norm_le_len x).trans hx.2)

-- end internal

lemma periodIntegral_congr (k : ℕ) (h : ∀ x, x ≠ 0 → f x = g x) :
    periodIntegral k f = periodIntegral k g := /-impl-/ by
  apply setIntegral_congr_fun (measurable_shell _ _)
  exact fun x hx => by rw [h x (ne_shell hx)]

lemma period_integrable (k : ℕ) (hf : ∀ x, x ≠ 0 → ContinuousAt f x) :
    Integrable (fun x => (len x ^ d)⁻¹ • f x)
      (volume.restrict {x | len x ∈ Ico 1 (2 ^ k)}) := /-impl-/ by
  refine (ContinuousOn.integrableOn_compact (compact_len d 1 (2 ^ k)) ?_).mono_set
    (fun _ h => Ico_subset_Icc_self h)
  intro x hx
  have hp := lt_of_lt_of_le zero_lt_one hx.1
  exact (((continuous_len.continuousAt.pow _).inv₀ (pow_ne_zero _ hp.ne')).smul
    (hf x (len_pos.mp hp))).continuousWithinAt

lemma periodIntegral_zero (k : ℕ) : periodIntegral k (0 : X d → E) = 0 := /-impl-/ by
  simp [periodIntegral]

lemma periodIntegral_smul (k : ℕ) (a : ℝ) (f : X d → E) :
    periodIntegral k (a • f) = a • periodIntegral k f := /-impl-/ by
  unfold periodIntegral; rw [← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x => smul_comm _ _ _)

lemma periodIntegral_add (k : ℕ)
    (hf : ∀ x, x ≠ 0 → ContinuousAt f x)
    (hg : ∀ x, x ≠ 0 → ContinuousAt g x) :
    periodIntegral k (f + g) = periodIntegral k f + periodIntegral k g := /-impl-/ by
  simpa only [periodIntegral, Pi.add_apply, smul_add] using
    integral_add (period_integrable k hf) (period_integrable k hg)

lemma periodIntegral_sub (k : ℕ)
    (hf : ∀ x, x ≠ 0 → ContinuousAt f x)
    (hg : ∀ x, x ≠ 0 → ContinuousAt g x) :
    periodIntegral k (f - g) = periodIntegral k f - periodIntegral k g := /-impl-/ by
  simpa only [periodIntegral, Pi.sub_apply, smul_sub] using
    integral_sub (period_integrable k hf) (period_integrable k hg)

lemma periodIntegral_sum {ι : Type*} (k : ℕ) (s : Finset ι) (u : ι → X d → E)
    (h : ∀ i ∈ s, ∀ x, x ≠ 0 → ContinuousAt (u i) x) :
    periodIntegral k (∑ i ∈ s, u i) = ∑ i ∈ s, periodIntegral k (u i) := /-impl-/ by
  simpa only [periodIntegral, Finset.sum_apply, Finset.smul_sum] using
    integral_finsetSum s (fun i hi => period_integrable k (h i hi))

lemma periodIntegral_mono (k : ℕ) {f g : X d → ℝ}
    (hf : ∀ x, x ≠ 0 → ContinuousAt f x)
    (hg : ∀ x, x ≠ 0 → ContinuousAt g x)
    (h : ∀ x, x ≠ 0 → f x ≤ g x) :
    periodIntegral k f ≤ periodIntegral k g := /-impl-/ by
  apply setIntegral_mono_on (period_integrable k hf) (period_integrable k hg) (measurable_shell _ _)
  exact fun x hx => mul_le_mul_of_nonneg_left (h x (ne_shell hx))
    (inv_nonneg.mpr (pow_nonneg (len_nonneg x) d))

-- begin internal

private abbrev dens (f : X d → E) (x : X d) := (len x ^ d)⁻¹ • f x

private lemma dens_scale (f : X d → E) {a : ℝ} (ha : 0 < a) :
    dens (fun x => f (a • x)) = fun x => a ^ d • dens f (a • x) := by
  funext x; unfold dens
  rw [len_smul, abs_of_pos ha, mul_pow, mul_inv, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

private lemma integral_dens_scale (f : X d → E) {a : ℝ} (ha : 0 < a) :
    ∫ x, dens (fun y => f (a • y)) x = ∫ x, dens f x := by
  rw [dens_scale f ha, integral_smul,
    Measure.integral_comp_smul_of_nonneg volume (dens f) a (hR := ha.le)]
  simp [X, smul_smul, ha.ne']

omit [NormedSpace ℝ E] in
private lemma integrable_supported {K : Set (X d)} (hK : IsCompact K)
    (hs : Function.support f ⊆ K) (hc : ContinuousOn f K) :
    Integrable f :=
  (integrableOn_iff_integrable_of_support_subset hs).mp (hc.integrableOn_compact hK)

private lemma integrable_dens {K : Set (X d)} (hK : IsCompact K) (h0 : 0 ∉ K)
    (hf : Integrable f) (hs : Function.support f ⊆ K) :
    Integrable (dens f) := by
  have hc : ContinuousOn (fun x => (len x ^ d)⁻¹) K :=
    (continuous_len.pow d).continuousOn.inv₀ fun x hx =>
      pow_ne_zero _ (len_ne_zero.mpr (ne_of_mem_of_not_mem hx h0))
  rw [← integrableOn_iff_integrable_of_support_subset (s := K)]
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact (hf.restrict (s := K)).bdd_smul C (hc.aestronglyMeasurable hK.measurableSet)
      ((ae_restrict_mem hK.measurableSet).mono hC)
  · exact fun x hx => hs (right_ne_zero_of_smul hx)

-- end internal

/-! Integrating an annular decomposition of a periodic field reduces to
integrating its patches. Indeed on changing variables in term `i`,
the period-domain indicator becomes a condition on `i`: the indices
allowed, for fixed nonzero point, run over a complete period. -/

-- begin internal

private lemma consecutive (k : ℕ) (hx : x ≠ 0) :
    ∃ n : ℤ, ∀ i : ℤ, (2 : ℝ) ^ i • x ∈ shell d k ↔ n ≤ i ∧ i < n + k := by
  obtain ⟨m, h, h'⟩ := exists_mem_Ico_zpow (len_pos.mpr hx) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨-m, fun i => ?_⟩
  have key (j : ℤ) : 2 ^ j ≤ 2 ^ i * len x ↔ j - i ≤ m := by
    rw [← div_le_iff₀' (by positivity), ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hm := zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)
    exact ⟨fun hj => Int.lt_add_one_iff.mp (hm.lt_iff_lt.mp (hj.trans_lt h')),
           fun hj => (hm.monotone hj).trans h⟩
  rw [shell, mem_ofPred, mem_Ico, len_smul, abs_of_pos (by positivity),
    ← not_le, ← zpow_natCast, key, ← zpow_zero (2 : ℝ), key]
  omega

private def restrictShell (k : ℕ) (u : ℤ → X d → E) (i : ℤ) : X d → E :=
  {x | (2 : ℝ) ^ i • x ∈ shell d k}.indicator (u i)

omit [NormedSpace ℝ E] in
private lemma sum_restrictShell (u : ℤ → X d → E)
    (hp : Function.Periodic u (k : ℤ)) (h0 : ∀ i, u i 0 = 0) (x : X d) :
    ∑' i, restrictShell k u i x = ∑ i ∈ Finset.range k, u i x := by
  by_cases hx : x = 0
  · simp [hx, restrictShell, indicator, h0]
  obtain ⟨n, hn⟩ := consecutive k hx
  rw [← period_sum_shift (a := fun i => u i x) (fun i => congrFun (hp i) _) n,
    tsum_eq_sum (s := (Finset.range k).image fun i : ℕ => i + n)]
  · rw [Finset.sum_image (by intro i _ j _ e; dsimp at e; omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    apply indicator_of_mem
    exact (hn _).mpr (by have := Finset.mem_range.mp hi; omega)
  intro i hi
  apply indicator_of_notMem
  refine (hn _).not.mpr (fun _ =>
    hi (Finset.mem_image.mpr ⟨(i - n).toNat, Finset.mem_range.mpr ?_, ?_⟩)) <;> omega

-- end internal

lemma periodIntegral_identity' (k : ℕ) (f : X d → E) (u : ℤ → X d → E)
    (hu : ∀ i, Integrable (u i))
    (K : Set (X d)) (hK : IsCompact K) (h0 : 0 ∉ K)
    (hsupp : ∀ i, Function.support (u i) ⊆ K)
    (hp : Function.Periodic u (k : ℤ))
    (hid : ∀ x, x ≠ 0 → f x = ∑' i, u i ((2 : ℝ) ^ (-i) • x)) :
    periodIntegral k f =
      ∑ i ∈ Finset.range k, ∫ x, (len x ^ d)⁻¹ • u i x := /-impl-/ by
  let v := restrictShell k u
  -- v_i: patch as restricted by choice of fundamental domain.
  -- By proper discontinuity only finitely many i contribute.
  have hfin := finite_overlap hK h0 (compact_len d 1 (2 ^ k)) (by simp)
  let S := hfin.toFinset
  have hv i x (h : v i x ≠ 0) : x ∈ K ∧ i ∈ S := by
    obtain ⟨h1, h2⟩ := indicator_apply_ne_zero.mp h
    exact ⟨hsupp i h2, hfin.mem_toFinset.mpr ⟨x, hsupp i h2, Ico_subset_Icc_self h1⟩⟩
  have hout i (hi : i ∉ S) x : v i x = 0 := not_ne_iff.mp fun h => hi (hv i x h).2
  have iv i : Integrable (dens (v i)) :=
    integrable_dens hK h0 ((hu i).indicator ((measurable_shell d k).preimage (by fun_prop)))
      fun x h => (hv i x h).1
  have split x :
      (shell d k).indicator f x = ∑ i ∈ S, patch (-i) (v i) x := by
    rw [← tsum_eq_sum (L := .unconditional _) (f := fun i => patch (-i) (v i) x)
      (fun i hi => hout i hi _)]
    have aux i : patch (-i) (v i) x =
        (shell d k).indicator (patch (-i) (u i)) x := by
      simp only [patch, v, restrictShell, indicator, mem_ofPred, zpow_neg,
        smul_inv_smul₀ (show (2 : ℝ) ^ i ≠ 0 by positivity)]
    simp_rw [aux]
    by_cases hx : x ∈ shell d k
    · simp only [indicator_of_mem hx]
      exact hid x (ne_shell hx)
    simp only [indicator_of_notMem hx, tsum_zero]
  have pv i : Integrable (dens (patch (-i) (v i))) := by
    unfold patch; rw [dens_scale _ (by positivity)]
    exact ((iv i).comp_smul (by positivity)).smul _
  calc
    _ = ∑ i ∈ S, ∫ x, dens (patch (-i) (v i)) x := by
      rw [periodIntegral, ← integral_indicator (measurable_shell d k),
        ← integral_finsetSum S (fun i _ => pv i)]
      congr 1
      funext x
      rw [indicator_smul_apply _ (fun y => (len y ^ d)⁻¹) f x, split, Finset.smul_sum]
    _ = ∑ i ∈ S, ∫ x, dens (v i) x := Finset.sum_congr rfl fun i _ =>
      integral_dens_scale (v i) (by positivity)
    _ = _ := by
      rw [← integral_finsetSum S (fun i _ => iv i),
        ← integral_finsetSum (Finset.range k) (fun i _ => integrable_dens hK h0 (hu i) (hsupp i))]
      congr 1; funext x
      simp only [dens, ← Finset.smul_sum]
      rw [← tsum_eq_sum (L := .unconditional _) (fun i hi => hout i hi x),
        sum_restrictShell u hp (fun i => not_ne_iff.mp fun h => h0 (hsupp i h)) x]

lemma periodIntegral_identity (k : ℕ) (f : X d → E) (u : ℤ → X d → E)
    (hc : ∀ i, Continuous (u i))
    (hsupp : ∀ i x, u i x ≠ 0 → len x ∈ Icc (1 / 4) 3)
    (hp : Function.Periodic u (k : ℤ))
    (hid : ∀ x, x ≠ 0 → f x = ∑' i, u i ((2 : ℝ) ^ (-i) • x)) :
    periodIntegral k f =
      ∑ i ∈ Finset.range k, ∫ x, (len x ^ d)⁻¹ • u i x := /-impl-/ by
  refine periodIntegral_identity' k f u ?_ _ (compact_len _ _ _) (by norm_num)
    (fun i x hx => hsupp i x hx) hp hid
  exact fun i => integrable_supported (compact_len ..)
    (fun x hx => hsupp i x hx) (hc i).continuousOn

-- begin internal
-- Annular summands for the standard window decomposition.

private def tile (f : X d → E) (i : ℤ) (x : X d) := χ x • loc χ i f x

private lemma tile_supp (f : X d → E) (i : ℤ) :
    tsupport (tile f i) ⊆ tsupport χ :=
  closure_mono fun _ hx => left_ne_zero_of_smul hx

private lemma tile_per (hp : Per k f) : Function.Periodic (tile f) (k : ℤ) :=
  fun i => congrArg (fun u x => χ x • u x) (hp.loc_periodic χ i)

private lemma tile_eq (f : X d → E) (i : ℤ) (x : X d) :
    tile f i x = χ x ^ 2 • patch i f x := by
  by_cases hx : χ x = 0
  · simp [tile, hx]
  rw [tile, window_χ.loc_apply _ _ (window_χ.in_cube (subset_tsupport _ hx)),
    smul_smul, sq]

private lemma tile_formula (hp : Per k f)
    (hf : ∀ x, x ≠ 0 → ContinuousAt f x) {a : ℝ} (ha : 0 < a) :
    periodIntegral k (fun x => f (a • x)) =
      ∑ i ∈ Finset.range k, ∫ x, dens (tile f i) x := by
  let u i x := tile f i (a • x)
  let K := (a⁻¹ • ·) '' (tsupport χ : Set (X d))
  have hK : IsCompact K := window_χ.compact.image (by fun_prop)
  have hs i : Function.support (u i) ⊆ K := fun x h =>
    ⟨_, tile_supp f i (subset_tsupport (tile f i) h), inv_smul_smul₀ ha.ne' _⟩
  have hu i : Continuous (u i) :=
    (window_χ.smooth.continuous.smul (window_χ.continuous_loc i hf)).comp (by fun_prop)
  have hint i := integrable_supported hK (hs i) (hu i).continuousOn
  rw [periodIntegral_identity' _ _ _ hint _ hK _ hs]
  · exact Finset.sum_congr rfl fun i _ => integral_dens_scale _ ha
  · intro i; unfold u; rw [tile_per hp i]
  · intro x hx
    simp_rw [u, smul_comm a]
    exact (glue_loc f (smul_ne_zero ha.ne' hx)).symm
  · rintro ⟨x, hx, h⟩
    exact smul_ne_zero (inv_ne_zero ha.ne') (window_χ.supp hx).2 h

-- end internal

lemma periodIntegral_partition (hp : Per k f)
    (hf : ∀ x, x ≠ 0 → ContinuousAt f x) :
    periodIntegral k f =
      ∑ i ∈ Finset.range k, ∫ x, ((len x ^ d)⁻¹ * χ x ^ 2) • patch i f x := /-impl-/ by
  simpa [dens, tile_eq, smul_smul] using tile_formula hp hf one_pos

lemma periodIntegral_dilate (hp : Per k f)
    (hf : ∀ x, x ≠ 0 → ContinuousAt f x) {a : ℝ} (ha : 0 < a) :
    periodIntegral k (fun x => f (a • x)) = periodIntegral k f := /-impl-/ by
  rw [tile_formula hp hf ha]
  simpa using (tile_formula hp hf one_pos).symm

lemma Window.density (hw : Window φ) :
    Window (fun x => (len x ^ d)⁻¹ * φ x) := /-impl-/ by
  simp_rw [mul_comm _ (φ _)]
  apply hw.mul_right
  exact fun x hx => (((contDiffAt_len hx).pow d).inv
    (pow_ne_zero _ (len_ne_zero.mpr hx)))

/-- Adjointness of gluing and localization (with density factor). -/
lemma Window.periodIntegral_glue (hw : Window φ)
    (hp : Per k f) (hf : ∀ x, x ≠ 0 → ContinuousAt f x)
    {u : ℤ → X d → F}
    (hu : Function.Periodic u (k : ℤ)) (hc : ∀ i, Continuous (u i))
    (B : E →L[ℝ] F →L[ℝ] ℝ) :
    periodIntegral k (fun x => B (f x) (glue φ u x)) =
      ∑ i ∈ Finset.range k, ∫ x in Torus.cube d,
        B (loc (fun y => (len y ^ d)⁻¹ * φ y) i f x) (u i x) := /-impl-/ by
  let v (i : ℤ) (x : X d) := B (patch i f x) (φ x • u i x)
  have hs i : Function.support (v i) ⊆ tsupport φ := by
    intro x h; apply subset_tsupport; intro he
    exact h (by simp [v, show φ x = 0 from he])
  have iv i : Integrable (v i) := by
    refine integrable_supported hw.compact (hs i) (fun x hx => ?_)
    have hfi : ContinuousAt (patch i f) x :=
      (hf _ (smul_ne_zero (by positivity) (hw.supp hx).2)).comp (by fun_prop)
    exact ((B.continuous.continuousAt.comp hfi).clm_apply
      (hw.smooth.continuous.smul (hc i)).continuousAt).continuousWithinAt
  rw [periodIntegral_identity' _ _ v iv _ hw.compact (fun h => (hw.supp h).2 rfl) hs]
  · apply Finset.sum_congr rfl
    intro i _
    rw [← integral_indicator (Torus.measurableSet_cube d)]
    congr 1; funext x
    by_cases hx : x ∈ Torus.cube d
    · rw [indicator_of_mem hx, hw.density.loc_apply _ _ hx]
      simp [v, mul_assoc]
    · rw [indicator_of_notMem hx, show v i x = 0 from
        not_ne_iff.mp fun h => hx (hw.in_cube (hs i h)), smul_zero]
  · intro i; unfold v; rw [show patch _ f = _ from hp.patch_periodic i, hu i]
  · intro x _
    rw [glue, (B (f x)).map_tsum]
    · exact tsum_congr fun i => by
        simp only [v, patch, zpow_neg, smul_inv_smul₀ (show (2 : ℝ) ^ i ≠ 0 by positivity)]
    · apply summable_of_hasFiniteSupport
      exact ((hw.finite x).preimage neg_injective.injOn).subset
        fun _ h => left_ne_zero_of_smul h

/-! ## Integration by parts (also on a half-space)

Since `periodIntegral_identity'` works for any annular decomposition,
it suffices to do integration by parts for each tile (on ordinary
Euclidean space with boundary). Tile both the bulk term and the boundary
term using the *bulk* windows.
-/

section half
open Extensions

/-- Half-space version of the period integral. -/
@[expose] def periodHalf (k : ℕ) (σ : ℝ) (u : X (d + 1) → ℝ) : ℝ :=
  periodIntegral k ({x | 0 ≤ σ * x 0}.indicator u)

variable {σ : ℝ} {u v : X (d + 1) → ℝ}

-- begin internal

private abbrev side (d : ℕ) (σ : ℝ) := {x : X (d + 1) | 0 ≤ σ * x 0}

private lemma measurable_side (d : ℕ) (σ : ℝ) : MeasurableSet (side d σ) :=
  measurableSet_le measurable_const (by fun_prop)

private lemma half_form (k : ℕ) (σ : ℝ) (u : X (d + 1) → ℝ) :
    periodHalf k σ u = ∫ x in side d σ ∩ shell (d + 1) k, dens u x := by
  rw [← Measure.restrict_restrict (measurable_side _ _),
    ← integral_indicator (measurable_side _ _)]
  unfold periodHalf periodIntegral
  congr 1; funext x; simp [indicator, side, dens]

private lemma half_int (k : ℕ) (σ : ℝ) (hu : ∀ x, x ≠ 0 → ContinuousAt u x) :
    IntegrableOn (dens u) (side d σ ∩ shell (d + 1) k) :=
  IntegrableOn.mono_set (period_integrable k hu) inter_subset_right

-- end internal

lemma periodIntegral_eq_half_add (k : ℕ) (hu : ∀ x, x ≠ 0 → ContinuousAt u x) :
    periodIntegral k u = periodHalf k 1 u + periodHalf k (-1) u := /-impl-/ by
  have he : side d 1 ∪ side d (-1) = univ := by
    ext x; simpa [side] using le_total 0 (x 0)
  rw [half_form, half_form, ← setIntegral_union₀ _ _ (half_int k _ hu) (half_int k _ hu),
    ← union_inter_distrib_right, he, univ_inter]
  · rfl
  · have h : volume {x : X (d + 1) | x 0 = 0} = 0 :=
      Measure.pi_hyperplane (fun _ => volume) 0 0
    refine measure_mono_null (fun x hx => ?_) h
    exact le_antisymm (by simpa [side] using hx.2.1) (by simpa [side] using hx.1.1)
  · exact ((measurable_side _ _).inter (measurable_shell _ _)).nullMeasurableSet

lemma periodHalf_congr (k : ℕ) (σ : ℝ)
    (h : ∀ x : X (d + 1), x ≠ 0 → 0 ≤ σ * x 0 → u x = v x) :
    periodHalf k σ u = periodHalf k σ v := /-impl-/ by
  rw [half_form, half_form]
  apply setIntegral_congr_fun ((measurable_side _ _).inter (measurable_shell _ _))
  exact fun x hx => by rw [dens, dens, h x (ne_shell hx.2) hx.1]

lemma periodHalf_mono (k : ℕ) (σ : ℝ)
    (hu : ∀ x, x ≠ 0 → ContinuousAt u x)
    (hv : ∀ x, x ≠ 0 → ContinuousAt v x)
    (h : ∀ x : X (d + 1), x ≠ 0 → 0 ≤ σ * x 0 → u x ≤ v x) :
    periodHalf k σ u ≤ periodHalf k σ v := /-impl-/ by
  rw [half_form, half_form]
  apply setIntegral_mono_on (half_int k σ hu) (half_int k σ hv)
    ((measurable_side _ _).inter (measurable_shell _ _))
  exact fun x hx => mul_le_mul_of_nonneg_left (h x (ne_shell hx.2) hx.1)
    (inv_nonneg.mpr (pow_nonneg (len_nonneg x) _))

lemma periodHalf_add (k : ℕ) (σ : ℝ)
    (hu : ∀ x, x ≠ 0 → ContinuousAt u x)
    (hv : ∀ x, x ≠ 0 → ContinuousAt v x) :
    periodHalf k σ (u + v) = periodHalf k σ u + periodHalf k σ v := /-impl-/ by
  simpa only [half_form, dens, Pi.add_apply, smul_add] using
    integral_add (half_int k σ hu) (half_int k σ hv)

lemma periodHalf_sum {ι : Type*} (k : ℕ) (σ : ℝ)
    (s : Finset ι) (u : ι → X (d + 1) → ℝ)
    (h : ∀ i ∈ s, ∀ x, x ≠ 0 → ContinuousAt (u i) x) :
    periodHalf k σ (∑ i ∈ s, u i) = ∑ i ∈ s, periodHalf k σ (u i) := /-impl-/ by
  simpa only [half_form, dens, Finset.sum_apply, Finset.smul_sum] using
    integral_finsetSum s (fun i hi => half_int k σ (h i hi))

lemma periodHalf_smul (k : ℕ) (σ a : ℝ) (u : X (d + 1) → ℝ) :
    periodHalf k σ (a • u) = a * periodHalf k σ u := /-impl-/ by
  rw [half_form, half_form, ← integral_const_mul]
  congr 1; funext x; simp [dens, mul_left_comm]

/-- Differentiate a half-space period integral under the integral sign. -/
lemma periodHalf_deriv (k : ℕ) (σ t : ℝ) {p : ℝ → X (d+1) → ℝ}
    (h : ∀ y, y ≠ 0 → CAt 1 (Function.uncurry p) (t, y)) :
    HasDerivAt (fun s => periodHalf k σ (p s))
      (periodHalf k σ (fun y => deriv (fun s => p s y) t)) t := /-impl-/ by
  let A := side d σ ∩ shell (d+1) k
  have m : MeasurableSet A := (measurable_side ..).inter (measurable_shell ..)
  have c := compact_len (d+1) 1 (2^k)
  have hs : A ⊆ {x | len x ∈ Icc 1 (2^k)} := fun _ h => Ico_subset_Icc_self h.2
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hs).trans_lt c.measure_lt_top).ne
  have j : IntJet 1 (volume.restrict A) (fun s => dens (p s)) t := by
    refine intJet_compact_measure c ((ae_restrict_mem m).mono hs) fun y hy => ?_
    have pos := zero_lt_one.trans_le hy.1
    have ne := len_pos.mp pos
    exact ((((contDiffAt_len ne).comp _ contDiffAt_snd).pow _).inv (pow_ne_zero _ pos.ne')).smul
      (h y ne)
  simp only [half_form]
  have hd := (j.reg.diff le_rfl).hasDerivAt
  have e := j.pds [()] le_rfl
  simp only [pds_cons, pds_nil, pd_real, dens, smul_eq_mul, deriv_const_mul_field] at e
  exact e ▸ hd

-- begin internal
-- Flat IBP. Normal derivative: Fubini and FTC. Tangential: use full-space
-- line IBP; in that direction the indicator has derivative zero.

private lemma half_plain (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hσ : |σ| = 1) (j : Fin (d + 1)) :
    ∫ x, (side d σ).indicator (pd j u) x =
      if j = 0 then -σ * ∫ x, u (X.cons 0 x) else 0 := by
  have hd := hu.differentiable one_ne_zero
  have hp : Continuous (pd j u) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : Integrable ((side d σ).indicator (pd j u)) :=
    (hp.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)).indicator (measurable_side d σ)
  split
  next hj =>
    subst j
    rw [integral_cons_symm hint, ← integral_const_mul]
    congr 1; funext x
    let g t := u (X.cons t x)
    have hr : ContDiff ℝ 1 (fun t => X.cons t x) := contDiff_id.xcons contDiff_const
    have hg : ContDiff ℝ 1 g := hu.comp hr
    have cg : HasCompactSupport g := hc.comp_isClosedEmbedding
      (Function.LeftInverse.isClosedEmbedding (fun t => X.cons_zero t x)
        (continuous_apply 0) hr.continuous)
    have dg t : pd 0 u (X.cons t x) = deriv g t := (hd _).along_time.deriv.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hσ with rfl | rfl
    · have he : (fun t => (side d 1).indicator (pd 0 u) (X.cons t x)) =
          (Ici 0).indicator (deriv g) := by funext t; simp [indicator, side, dg]
      rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        cg.integral_Ioi_deriv_eq hg]; simp [g]
    · have he : (fun t => (side d (-1)).indicator (pd 0 u) (X.cons t x)) =
          (Iic 0).indicator (deriv g) := by funext t; simp [indicator, side, dg]
      rw [he, integral_indicator measurableSet_Iic, cg.integral_Iic_deriv_eq hg]; simp [g]
  next hj =>
    let a := (side d σ).indicator (fun _ => (1 : ℝ))
    let B := ContinuousLinearMap.mul ℝ ℝ
    have ha x : HasLineDerivAt ℝ a 0 x (axis _ j) := by
      have he : ∀ t : ℝ, a (x + t • axis _ j) = a x := fun t => by
        simp [a, indicator, side, axis_pi, Ne.symm hj]
      simp only [HasLineDerivAt, he]
      exact hasDerivAt_const _ _
    have ind (f : X (d + 1) → ℝ) :
        (side d σ).indicator f = fun x => B (a x) (f x) := by
      funext x; simp [B, a, indicator]
    rw [ind, integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := B) (μ := volume) (g' := pd j u) (f' := fun _ => 0) (g := u) _ _ _ (fun x _ => ha x)
      (fun x _ => (hd x).hasFDerivAt.hasLineDerivAt _)]
    · simp
    · simp
    · rwa [← ind]
    · rw [← ind]
      exact (hu.continuous.integrable_of_hasCompactSupport hc).indicator (measurable_side d σ)

-- Invariant divergence term; after density weighting a plain derivative.

private def flux (j : Fin (d + 1)) (u : X (d + 1) → ℝ) (x : X (d + 1)) :=
  rpd j u x - d * (x j / len x) * u x

private lemma cont_flux (hu : COn 1 u {0}ᶜ) (j : Fin (d + 1)) (x) (hx : x ≠ 0) :
    ContinuousAt (flux j u) x :=
  (continuous_len.continuousAt.smul ((hu x hx).pd j (show 0 + 1 ≤ 1 by simp)).continuousAt).sub
    ((continuousAt_const.mul ((continuous_apply j).continuousAt.div continuous_len.continuousAt
      (len_ne_zero.mpr hx))).mul (hu x hx).continuousAt)

private lemma flux_zero (j : Fin (d + 1)) {x} (h : u =ᶠ[𝓝 x] 0) : flux j u x = 0 := by
  rw [flux, rpd, pd_congr j (show u =ᶠ[𝓝 x] fun _ => 0 from h), h.eq_of_nhds]
  simp

private lemma tile_reg (hu : COn 1 u {0}ᶜ) (i : ℤ) :
    ContDiff ℝ 1 (tile u i) :=
  (window_χ.smooth.of_le (by simp)).smul (window_χ.contDiff_loc hu i)

-- By local finiteness can take divergence through the tiling.

private lemma flux_tiles (hu : COn 1 u {0}ᶜ) (j : Fin (d + 1)) {x} (hx : x ≠ 0) :
    flux j u x = ∑' i, patch (-i) (flux j (tile u i)) x := by
  obtain ⟨K, hK, hxK, h0⟩ := exists_compact_subset isClosed_singleton.isOpen_compl
    (show x ∈ ({0} : Set (X (d + 1)))ᶜ from hx)
  obtain ⟨S, h1, h2⟩ := window_χ.glue_compact (E := ℝ) hK (fun h => h0 h rfl)
  have h : u =ᶠ[𝓝 x] fun y => ∑ i ∈ S, patch (-i) (tile u i) y := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hxK] with y hy
    exact (glue_loc u (h0 hy)).symm.trans (h2 y hy _)
  have ct i : COn 1 (tile u i) {0}ᶜ := fun _ _ => (tile_reg hu i).contDiffAt
  have he i : patch (-i) (flux j (tile u i)) x = flux j (patch (-i) (tile u i)) x := by
    rw [patch, flux, flux, ← patch_rpd (ct i)]
    rw [len_smul, abs_of_pos (by positivity), Pi.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ (by positivity)]
    rfl
  simp_rw [he]
  rw [tsum_eq_sum (s := S)]
  · unfold flux rpd
    rw [pd_congr j h, h.eq_of_nhds, pd_sum, Finset.smul_sum, Finset.mul_sum,
      Finset.sum_sub_distrib]
    exact fun i _ => (cOn_patch _ (ct i) x hx).differentiableAt one_ne_zero
  · intro i hi; apply flux_zero
    filter_upwards [mem_interior_iff_mem_nhds.mp hxK] with y hy
    have hz := h1 y hy i hi
    unfold patch at hz
    rw [patch, tile, hz, zero_smul]; rfl

private lemma cons0_smul (a : ℝ) (x : X d) : X.cons 0 (a • x) = a • X.cons 0 x := by
  simpa using X.cons_smul a 0 x

private lemma len_cons0 (x : X d) : len (X.cons 0 x) = len x := by
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  simp [X.len_sq_cons]

private lemma trace_tiles (hp : Per k u) (hu : COn 1 u {0}ᶜ) :
    periodIntegral k (fun x => u (X.cons 0 x)) =
      ∑ i ∈ Finset.range k, ∫ x, (len x ^ d)⁻¹ • tile u i (X.cons 0 x) := by
  apply periodIntegral_identity k _ (fun i x => tile u i (X.cons 0 x))
  · exact fun i => (tile_reg hu i).continuous.comp (continuous_const.xcons continuous_id)
  · intro i x hx
    rw [← len_cons0]
    have h := tsupport_χ (tile_supp u i (subset_tsupport _ hx))
    exact Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self h)
  · intro i; dsimp only; rw [tile_per hp i]
  · intro x hx
    simp_rw [cons0_smul]
    exact (glue_loc u (len_ne_zero.mp (by rw [len_cons0]; exact len_ne_zero.mpr hx))).symm

private lemma half_local (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hz : u =ᶠ[𝓝 0] 0)
    (hσ : |σ| = 1) (j : Fin (d + 1)) :
    ∫ x, dens ((side d σ).indicator (flux j u)) x =
      if j = 0 then -σ * ∫ x, dens (fun y => u (X.cons 0 y)) x else 0 := by
  let w (x : X (d + 1)) := len x ^ (-(d : ℤ))
  let f x := w x * u x
  have cw {x} (hx : x ≠ 0) : ContDiffAt ℝ 1 w x := by
    simp only [w, zpow_neg, zpow_natCast]
    exact ((contDiffAt_len hx).pow d).inv (pow_ne_zero _ (len_ne_zero.mpr hx))
  have hf0 : f =ᶠ[𝓝 0] fun _ => 0 := hz.mono fun y hy => by simp [f, hy]
  have cf : ContDiff ℝ 1 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x; by_cases hx : x = 0
    · subst x; exact contDiffAt_const.congr_of_eventuallyEq hf0
    exact (cw hx).mul hu.contDiffAt
  have dp x : pd j f x = dens (flux j u) x := by
    by_cases hx : x = 0
    · subst x; rw [pd_congr j hf0, dens, flux_zero _ hz]; simp
    have hp := len_ne_zero.mpr hx
    rw [pd_mul j ((cw hx).differentiableAt one_ne_zero) (hu.differentiable one_ne_zero x)]
    have hlen : pd j len x = x j / len x := by
      rw [pd, fderiv_len hx, axis_pi]
      simp
    unfold w
    rw [pd_scalar j (hasDerivAt_zpow _ _ (.inl hp)) (differentiableAt_len hx), hlen, zpow_sub₀ hp]
    simp only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, zpow_one,
      dens, flux, rpd, smul_eq_mul, pow_succ]
    field_simp
    ring
  have he : dens ((side d σ).indicator (flux j u)) = (side d σ).indicator (pd j f) := by
    funext x
    simp [indicator, dp, dens]
  rw [he, half_plain cf hc.mul_left hσ]
  simp [f, w, len_cons0, dens]

-- end internal

lemma periodHalf_ibp (hσ : |σ| = 1) (hp : Per k u)
    (hu : COn 1 u {0}ᶜ) (j : Fin (d + 1)) :
    periodHalf k σ (fun x => rpd j u x - d * (x j / len x) * u x) =
      if j = 0 then -σ * periodIntegral k (fun x => u (X.cons 0 x)) else 0 := /-impl-/ by
  let v i := (side d σ).indicator (flux j (tile u i))
  have supp i : Function.support (flux j (tile u i)) ⊆ tsupport χ := by
    intro x h
    by_contra hx
    exact h (flux_zero j (notMem_tsupport_iff_eventuallyEq.mp (fun he => hx (tile_supp u i he))))
  have h0 : 0 ∉ tsupport (χ (d := d + 1)) := fun h => (window_χ.supp h).2 rfl
  have iv i : Integrable (v i) := by
    apply Integrable.indicator _ (measurable_side _ _)
    apply integrable_supported window_χ.compact (supp i)
    exact fun x hx => (cont_flux (fun _ _ => (tile_reg hu i).contDiffAt) j x
      (ne_of_mem_of_not_mem hx h0)).continuousWithinAt
  change periodIntegral k ((side d σ).indicator (flux j u)) = _
  rw [periodIntegral_identity' k _ v iv _ window_χ.compact h0
    (fun i x h => supp i (indicator_apply_ne_zero.mp h).2), trace_tiles hp hu]
  · have e i : ∫ x, (len x ^ (d + 1))⁻¹ • v i x =
        if j = 0 then -σ * ∫ x, (len x ^ d)⁻¹ • tile u i (X.cons 0 x) else 0 :=
      half_local (tile_reg hu i)
        (window_χ.compact.of_isClosed_subset (isClosed_tsupport _) (tile_supp u i))
        (notMem_tsupport_iff_eventuallyEq.mp fun h => h0 (tile_supp u i h)) hσ j
    simp_rw [e]
    split <;> simp [Finset.mul_sum]
  · intro i; unfold v; rw [tile_per hp i]
  · intro x hx
    have hm (i : ℤ) : (2 : ℝ) ^ (-i) • x ∈ side d σ ↔ x ∈ side d σ := by
      rw [side, mem_ofPred, mem_ofPred, Pi.smul_apply, smul_eq_mul, mul_left_comm σ,
        mul_nonneg_iff_of_pos_left (by positivity)]
    unfold v
    by_cases h : x ∈ side d σ
    · rw [indicator_of_mem h]
      simp_rw [indicator_of_mem ((hm _).mpr h)]
      exact flux_tiles hu j hx
    · rw [indicator_of_notMem h]
      simp_rw [indicator_of_notMem ((hm _).not.mpr h), tsum_zero]

lemma periodIntegral_ibp {f : X d → ℝ} (hp : Per k f)
    (hf : COn 1 f {0}ᶜ) (j : Fin d) :
    periodIntegral k (fun x => rpd j f x + (1 - (d : ℝ)) * (x j / len x) * f x) = 0 := /-impl-/ by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    rw [show (fun x => rpd j f x + (1 - ((d + 1 : ℕ) : ℝ)) * (x j / len x) * f x) = flux j f by
      funext; unfold flux; push_cast; ring, periodIntegral_eq_half_add k (cont_flux hf j)]
    unfold flux
    rw [periodHalf_ibp (by norm_num) hp hf, periodHalf_ibp (by norm_num) hp hf]
    split <;> simp

end half

/-! ## Pairing and order-zero norm -/

-- begin internal

open Torus in
private lemma cube_int {u : X d → ℝ} (hu : Torus.Bd s u r) :
    |∫ x in cube d, u x| ≤ (cvol d)⁻¹ * r := by
  rw [le_inv_mul_iff₀ (cvol_pos d), ← abs_of_pos (cvol_pos d), ← abs_mul,
    ← smul_eq_mul, ← integral_μ]
  have h : wt 0 ^ s * ‖fcr u 0‖ ≤ r := hu.fcr.coord (0 : Z d)
  simpa [fcr, fc_apply_zero, integral_complex_ofReal] using h

-- end internal

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

-- On each patch, product estimate with very low output order: enough
-- to bound the integral. Then Cauchy–Schwarz.

variable (d) in
lemma periodIntegral_bilin (s : ℝ) (B : E →L[ℝ] F →L[ℝ] ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃g r q⦄, Bd k s f r → Bd k (-s) g q →
      |periodIntegral k (fun x => B (f x) (g x))| ≤ C * r * q := /-impl-/ by
  let t := min (min s (-s)) (-(d : ℝ) / 2 - 1)
  obtain ⟨C, hC, h⟩ := Torus.bd_bilin (E := E) (F := F) (G := ℝ) d s (-s) t
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) (by linarith)
    (by linarith [show t ≤ _ from min_le_right _ _])
  obtain ⟨D, hD, hd⟩ := (window_χ (d := d)).density.stripNorm_bound E s
  let P := (Torus.cvol d)⁻¹ * C * ‖B‖
  have hp : 0 ≤ P := by unfold P; have := Torus.cvol_pos d; positivity
  refine ⟨P * D + 1, by positivity, ?_⟩
  intro k f g r q hf hg
  have he := window_χ.periodIntegral_glue hf.has.per hf.has.cont
    (hg.has.per.loc_periodic χ) (fun i => (hg.has.has i).cont) B
  rw [← periodIntegral_congr k (fun x hx => congrArg (B (f x)) (glue_loc g hx)), he]
  let a i := stripNorm (fun x => (len x ^ d)⁻¹ * χ x) i s f
  let b := locEnv (-s) g
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ P * ∑ i ∈ Finset.range k, a i * b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ =>
          (cube_int (h B (hf.has.stripBd window_χ.density _) (hg.has.base i))).trans ?_
        exact le_of_eq (by unfold P a b; ring)
    _ ≤ P * ((D * r) * q) := mul_le_mul_of_nonneg_left
        ((periodNorm_cauchy k a b).trans
          (mul_le_mul (hd hf) hg.le (periodNorm_nonneg ..) (mul_nonneg hD.le hf.nonneg))) hp
    _ ≤ _ := by linarith only [mul_nonneg hf.nonneg hg.nonneg]

-- begin internal
-- Parseval on one patch: test with linear functionals of norm ≤1,
-- compare densities on support of χ.

omit [FiniteDimensional ℝ E] in
open Torus in
private lemma tile_sq_lower (hf : Has k 0 f) (i : ℤ) :
    locEnv 0 f i ^ 2 ≤
      cvol d * 2 ^ d * ∫ x, ((len x ^ d)⁻¹ * χ x ^ 2) * ‖patch i f x‖ ^ 2 := by
  let v x := ((len x ^ d)⁻¹ * χ x ^ 2) * ‖patch i f x‖ ^ 2
  have cn := (hf.has i).cont
  have iv : Integrable v := by
    apply integrable_supported window_χ.compact
    · intro x hx; apply subset_tsupport; intro hz
      exact hx (by simp [v, show χ x = 0 from hz])
    intro x hx
    have h0 := (window_χ.supp hx).2
    have cp : ContinuousAt (patch i f) x :=
      (hf.cont _ (smul_ne_zero (by positivity) h0)).comp (by fun_prop)
    have ci := ((continuous_len.pow d).continuousAt.inv₀
      (pow_ne_zero _ (len_ne_zero.mpr h0)))
    exact ((ci.mul (window_χ.smooth.continuous.continuousAt.pow _)).mul
      (cp.norm.pow _)).continuousWithinAt
  have hv x : 0 ≤ v x := by unfold v; have := len_nonneg x; positivity
  apply (Real.le_sqrt (Torus.hnorm_nonneg ..) (mul_nonneg
    (mul_nonneg (cvol_pos d).le (by positivity)) (integral_nonneg hv))).mp
  apply Torus.Bd.le
  apply bd_of_proj (per_loc _ _ _) cn
  intro L hL
  have hl := (hf.has i).clm L
  have hm := memLp_μ hl.cont 2
  refine hl.fcr.bd.mono ?_
  rw [norm_fcr hm, integral_μ, smul_eq_mul, mul_assoc]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (cvol_pos d).le
  rw [← integral_indicator (measurableSet_cube d), ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (indicator_nonneg (fun x _ => sq_nonneg _)))
    (iv.const_mul _) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ cube d
  · rw [indicator_of_mem hx, window_χ.loc_apply _ _ hx, map_smul, smul_eq_mul, mul_pow]
    by_cases hz : χ x = 0
    · simp [hz, v]
    obtain ⟨a, b⟩ := tsupport_χ (subset_tsupport _ hz)
    have hx0 : 0 < len x := (by norm_num : (0 : ℝ) < 1 / 2).trans a
    have hh : 1 ≤ 2 ^ d * (len x ^ d)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hx0.le b.le d
    dsimp only [v]; rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul (le_mul_of_one_le_left (sq_nonneg _) hh) (sq_le_sq.mpr ?_)
      (sq_nonneg _) (by positivity)
    simpa using L.le_of_opNorm_le hL (patch i f x)
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (by positivity) (hv x)

omit [FiniteDimensional ℝ E] in
private lemma exists_form {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : E ≃L[ℝ] H) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ x, ‖x‖^2 ≤ B x x := by
  let g := e.symm.toContinuousLinearMap
  refine ⟨‖g‖^2 • (innerSL ℝ).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap,
    fun x => ?_⟩
  have h := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (g.le_opNorm (e x))
  simpa [g, real_inner_self_eq_norm_sq, mul_pow] using h

-- end internal

variable (d E) in
lemma periodIntegral_norm_sq :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄, Has k 0 f →
      hnorm k 0 f ^ 2 ≤ C * periodIntegral k (fun x => ‖f x‖^2) ∧
      periodIntegral k (fun x => ‖f x‖^2) ≤ C * hnorm k 0 f ^ 2 := /-impl-/ by
  obtain ⟨B, hB⟩ := exists_form (toEuclidean (E := E))
  obtain ⟨C, hC, h⟩ := periodIntegral_bilin d 0 B
  let D := Torus.cvol d * 2 ^ d
  refine ⟨max C D, hC.trans_le (le_max_left ..), ?_⟩
  intro k f hf
  have hc x (hx : x ≠ 0) : ContinuousAt (fun x => ‖f x‖^2) x := (hf.cont x hx).norm.pow 2
  constructor
  · have hn : 0 ≤ periodIntegral k (fun x => ‖f x‖ ^ 2) := integral_nonneg fun x =>
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (len_nonneg x) _)) (sq_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right C D) hn)
    rw [periodIntegral_partition _ hc, Finset.mul_sum, hnorm, periodNorm_sq]
    · exact Finset.sum_le_sum fun i _ => tile_sq_lower hf i
    · intro x; simp only [hf.per x]
  · rw [neg_zero] at h
    refine (periodIntegral_mono k hc
      (fun x hx => (B.continuous.continuousAt.comp (hf.cont x hx)).clm_apply (hf.cont x hx))
      (fun x _ => hB _)).trans ?_
    refine (le_trans (le_abs_self _) (h hf.bd hf.bd)).trans ?_
    rw [mul_assoc, ← sq]
    gcongr; exact le_max_left _ _

/-! ## Lift, moment and trace

Pass between base `X d` and total space `X (d+e)` (fiber `X e`):

* Lift multiplied by a mask (support in a cone where the two radii
  are comparable): bounded at the same Sobolev order.
* Moment (normalized fiber integral) of fields with that kind of cone
  support: bounded at the same order.
* Trace to a coordinate hyperplane (first coordinate zero): half-order loss.

We reduce all three to estimates on the torus. To get the localization
on one annulus it suffices to use one input localization at a possibly
shifted scale (`LocalEstimate`).
-/

variable {e : ℕ}

structure ConeMask (d e : ℕ) (ψ : X (d + e) → ℝ) : Prop where
  smooth : COn ⊤ ψ {0}ᶜ
  css (a : ℝ) (ha : 0 < a) (x : X (d + e)) : ψ (a • x) = ψ x
  cone : ∃ C : ℝ, ∀ x, ψ x ≠ 0 →
    len (X.snd x : X e) ≤ C * len (X.fst x : X d)

@[expose] def lift (ψ : X (d + e) → ℝ) (f : X d → E) (x : X (d + e)) : E :=
  ψ x • f (X.fst x)

@[expose] def moment (e : ℕ) (g : X (d + e) → E) (x : X d) : E :=
  (len x ^ e)⁻¹ • ∫ y, g (X.append x y)

variable {ψ : X (d + e) → ℝ}

-- Keep uniform finite-dimensional assumptions.

set_option linter.unusedSectionVars false

-- begin internal

private def LocalEstimate (s t : ℝ) (T : (X d → E) → X e → E)
    (P : (X d → E) → Prop := fun _ => True) :=
  (∀ ⦃k f⦄, Per k f → Per k (T f)) ∧
  ∃ (φ : X d → ℝ) (n : ℤ), Window φ ∧
    ∃ C > (0 : ℝ), ∀ f, P f → ∀ i r, Torus.Bd s (loc φ (i + n) f) r →
      Torus.Bd t (loc χ i (T f)) (C * r)

variable {P : (X d → E) → Prop} {T : (X d → E) → X e → E}

private lemma LocalEstimate.bd (h : LocalEstimate s t T P) :
    ∃ C > (0 : ℝ), ∀ ⦃k f r⦄, Bd k s f r → P f → Bd k t (T f) (C * r) := by
  obtain ⟨hp, φ, n, w, C, hC, h⟩ := h
  obtain ⟨D, hD, hd⟩ := w.stripNorm_bound E s
  refine ⟨C * D, by positivity, fun k f r hf pf => ?_⟩
  apply (bd_of_loc (hp hf.has.per)
    (fun i => h f pf i _ (hf.has.stripBd w _))).mono
  rw [periodNorm_mul' k hC.le, periodNorm_shift (hf.has.per.stripNorm_periodic φ s) n, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd hf) hC.le

private lemma LocalEstimate.ub (h : LocalEstimate s t T P) :
    ∃ C > (0 : ℝ), ∀ ⦃f r⦄, Ub s f r → P f → Ub t (T f) (C * r) := by
  obtain ⟨_, φ, n, w, C, hC, h⟩ := h
  obtain ⟨D, hD, hd⟩ := w.loc_ub E s
  refine ⟨C * D, by positivity, fun f r hf pf i => ?_⟩
  rw [mul_assoc]; exact h f pf i _ (hd hf _)

private lemma LocalEstimate.has (h : LocalEstimate s t T P) (hf : Has k s f) (p : P f) :
    Has k t (T f) :=
  let ⟨_, _, H⟩ := h.bd; (H hf.bd p).has

private lemma lift_est (hw : ConeMask d e ψ) (s : ℝ) :
    LocalEstimate s s (lift ψ (E := E)) := by
  constructor
  · intro k f hf x
    rw [lift, lift, hw.css _ (by positivity), X.fst_smul, hf]
  obtain ⟨A, hA⟩ := hw.cone
  let w := window_χ.mul_right hw.smooth
  obtain ⟨φ, wφ, hφ⟩ := exists_larger_window (w.compact.image X.continuous_fst) (by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(X.norm_fst_le x).trans_lt (w.supp hx).1, fun hz => (w.supp hx).2 ?_⟩
    have hh : len (X.snd x) ≤ A * len (X.fst x) :=
      closure_minimal (t := {x : X (d + e) | len (X.snd x) ≤ A * len (X.fst x)})
        (fun y hy => hA y (right_ne_zero_of_mul hy)) (isClosed_le (by fun_prop) (by fun_prop)) hx
    rw [hz, len_zero, mul_zero] at hh
    exact X.ext_append hz (len_eq_zero.mp (hh.antisymm (len_nonneg _))))
  obtain ⟨C, hC, H⟩ := w.roll_bound E s
  refine ⟨φ, 0, wφ, C, hC, fun f _ i r hf => ?_⟩
  rw [add_zero] at hf
  convert H (hf.lift_fst e) using 1
  rw [loc]; congr 1; funext x
  rw [patch, lift, hw.css _ (by positivity), X.fst_smul, smul_smul]
  by_cases hz : χ x * ψ x = 0
  · simp [hz]
  rw [(wφ.loc_eq_patch i f (hφ _ ⟨x, subset_tsupport _ hz, rfl⟩)).eq_of_nhds]
  rfl

private lemma trace_est (hs : 1 / 2 < s) :
    LocalEstimate s (s - 1 / 2) (fun (g : X (d + 1) → E) x => g (X.cons 0 x)) := by
  obtain ⟨C, hC, H⟩ := (window_χ (d := d)).roll_bound E (s - 1 / 2)
  have := Torus.traceCost_nonneg 1 s
  refine ⟨fun k f hf x => by dsimp only; rw [cons0_smul, hf], χBig, 0, window_χBig,
    C * (Torus.traceCost 1 s + 1), by positivity, fun f _ i r hf => ?_⟩
  rw [add_zero] at hf
  rw [loc_of_big (u := fun x => loc χBig i f (X.cons 0 x))]
  · rw [mul_assoc]
    refine (H (hf.trace_cons hs 0)).mono ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hf.nonneg) hC.le
  · intro x hx
    have hx' : len (X.cons 0 x) ∈ Icc (1 / 3) (5 / 2) := by
      rw [len_cons0]
      exact Icc_subset_Icc (by norm_num) (by norm_num) (Ioo_subset_Icc_self (tsupport_χ hx))
    rw [(window_χBig.loc_eq_patch _ _ (χBig_one hx')).eq_of_nhds]
    simp only [patch, cons0_smul]

private lemma patch_moment (g : X (d + e) → E) (i : ℤ) :
    patch i (moment e g) = moment e (patch i g) := by
  funext x
  conv_rhs =>
    rw [moment]
    arg 2
    simp only [patch, ← X.append_smul]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun y => g (X.append ((2 : ℝ) ^ i • x) y)) _ (hR := by positivity),
    patch, moment, len_smul, abs_of_pos (by positivity), mul_pow, mul_inv, smul_smul]
  simp [X, mul_comm]

private def InCone (A : ℝ) (g : X (d + e) → E) :=
  ∀ (x : X d) (y : X e), g (X.append x y) ≠ 0 → len y ≤ A * len x

private lemma InCone.patch {A : ℝ} {g : X (d + e) → E} (h : InCone A g) (i : ℤ) :
    InCone A (patch i g) := by
  intro x y hh
  rw [DSS.patch, ← X.append_smul] at hh
  have := h _ _ hh
  rw [len_smul, len_smul, mul_left_comm A] at this
  exact le_of_mul_le_mul_left this (by positivity)

-- Fit the part of the fibers allowed by the cone into one cube by a dilation.
-- Can read the patch there from a single window; outside the cube it's zero.

variable (d E e) in
private lemma fiber_chart (A : ℝ) :
    ∃ (m : ℤ) (φ : X (d + e) → ℝ), Window φ ∧ ∀ {g : X (d + e) → E}, InCone A g →
      ∀ (i : ℤ) (x : X d), x ∈ tsupport χ →
      let z := (2 : ℝ) ^ (-m) • x
      (Torus.cube e).indicator (fun y => loc φ i g (X.append z y)) =
        fun y => patch i g (X.append z y) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|A| * 2) (by norm_num : (1 : ℝ) < 2)
  let a := (2 : ℝ) ^ (-(m : ℤ))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    simp only [a, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have small x (hx : (x : X d) ∈ tsupport χ) : A * len (a • x) ≤ 1 := by
    rw [len_smul, abs_of_pos ha, mul_left_comm A]
    simp only [a, zpow_neg, zpow_natCast]
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact (mul_le_mul (le_abs_self _) (tsupport_χ hx).2.le (len_nonneg _) (abs_nonneg _)).trans
      hm.le
  have fit x (hx : (x : X d) ∈ tsupport χ) : ‖a • x‖ < Real.pi := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans_lt (window_χ.supp hx).1
  have hpi : 1 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
  obtain ⟨φ, wφ, hφ⟩ := exists_larger_window
    ((((window_χ (d := d)).compact.image (continuous_const (y := a) |>.smul continuous_id)).prod
      (isCompact_closedBall (0 : X e) 1)).image X.continuous_append) (by
        rintro _ ⟨⟨_, y⟩, ⟨⟨x, hx, rfl⟩, hy⟩, rfl⟩
        refine ⟨?_, fun he => smul_ne_zero ha.ne' (window_χ.supp hx).2 ?_⟩
        · rw [X.norm_append]
          exact max_lt (fit x hx) ((mem_closedBall_zero_iff.mp hy).trans_lt hpi)
        · simpa using congrArg X.fst he)
  refine ⟨m, φ, wφ, fun {g} hg i x hx => ?_⟩
  change (Torus.cube e).indicator (fun y => loc φ i g (X.append (a • x) y)) =
    fun y => patch i g (X.append (a • x) y)
  funext y
  have hyc (hy : y ∈ Torus.cube e) := wφ.loc_apply i g
    ((Torus.append_cube _ _).mpr ⟨Torus.mem_cube_of_lt (fit x hx), hy⟩)
  by_cases hu : patch i g (X.append (a • x) y) = 0
  · by_cases hy : y ∈ Torus.cube e
    · rw [indicator_of_mem hy, hyc hy, hu, smul_zero]
    · rw [indicator_of_notMem hy, hu]
  have hy := (norm_le_len y).trans ((hg.patch _ _ _ hu).trans (small x hx))
  rw [indicator_of_mem (Torus.mem_cube_of_lt (hy.trans_lt hpi))]
  exact (wφ.loc_eq_patch _ _ (hφ _
    ⟨(_, y), ⟨⟨x, hx, rfl⟩, mem_closedBall_zero_iff.mpr hy⟩, rfl⟩)).eq_of_nhds

private lemma moment_est (s A : ℝ) :
    LocalEstimate s s (moment (d := d) (E := E) e) (InCone A) := by
  constructor
  · intro k g hg x
    have h : patch k g = g := by funext; rw [patch, zpow_natCast, hg]
    simpa [patch] using congrFun ((patch_moment g k).trans (congrArg _ h)) x
  obtain ⟨m, φ, wφ, read⟩ := fiber_chart d E e A
  let a := (2 : ℝ) ^ (-m)
  have ha : 0 < a := by unfold a; positivity
  -- Use scale i+m on the total space. Take torus fiber average there,
  -- then roll back at scale i; β accounts for the moment weight
  -- and for converting torus average to torus integral.
  let β (x : X d) := χ x * ((len (a • x) ^ e)⁻¹ * (Torus.cvol e)⁻¹)
  have wβ : Window β := window_χ.mul_right fun x hx =>
    ((((contDiffAt_len (smul_ne_zero ha.ne' hx)).comp x (by fun_prop)).pow e).inv
      (pow_ne_zero _ (len_ne_zero.mpr (smul_ne_zero ha.ne' hx)))).mul contDiffAt_const
  obtain ⟨C, hC, H⟩ := Torus.roll_dilate_bound E s
    (I := {a}) isCompact_singleton (by simpa using ha)
    (φ := fun p => β p.2) (fun _ _ => (wβ.smooth.comp contDiff_snd).contDiffAt)
    wβ.compact (fun _ _ => subset_tsupport _)
  refine ⟨φ, m, wφ, C, hC, fun g hg i r hi => ?_⟩
  convert H a rfl hi.avg_snd using 1
  rw [loc]; congr 1; funext x
  by_cases hz : χ x = 0
  · simp [β, hz]
  have hx := subset_tsupport _ hz
  have he : patch i (moment e g) x = moment e (patch (i + m) g) (a • x) := by
    rw [← patch_moment]
    change _ = patch (-m) (patch (i + m) (moment e g)) x
    rw [patch_patch, show -m + (i + m) = i by abel]
  rw [he, moment, Torus.integral_μ, ← integral_indicator (Torus.measurableSet_cube _)]
  rw [read hg _ x hx]
  simp [β, a, smul_smul, mul_assoc, (Torus.cvol_pos _).ne']

-- end internal

lemma ConeMask.has_lift (hw : ConeMask d e ψ) (hf : Has k s f) :
    Has k s (lift ψ f) := /-impl-/ by
  exact (lift_est hw s).has hf trivial

lemma Has.moment {g : X (d + e) → E} (hg : Has k s g)
    (A : ℝ) (hsupp : ∀ (x : X d) (y : X e), g (X.append x y) ≠ 0 → len y ≤ A * len x) :
    Has k s (moment e g) := /-impl-/ by
  exact (moment_est s A).has hg hsupp

lemma Has.trace {g : X (d + 1) → E} (hg : Has k s g) (hs : 1 / 2 < s) :
    Has k (s - 1 / 2) (fun x => g (X.cons 0 x)) := /-impl-/ by
  exact (trace_est hs).has hg trivial

variable (E) in
lemma ConeMask.bd_lift (hw : ConeMask d e ψ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃f : X d → E⦄ ⦃r⦄, Bd k s f r →
      Bd k s (lift ψ f) (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := (lift_est (E := E) hw s).bd
  exact ⟨C, hC, fun _ _ _ hf => H hf trivial⟩

variable (d E) in
lemma bd_moment (e : ℕ) (s A : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃g : X (d + e) → E⦄ ⦃r⦄, Bd k s g r →
      (∀ (x : X d) (y : X e), g (X.append x y) ≠ 0 → len y ≤ A * len x) →
      Bd k s (moment e g) (C * r) := /-impl-/ by
  exact (moment_est s A).bd

variable (E) in
lemma ConeMask.ub_lift (hw : ConeMask d e ψ) (s : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃f : X d → E⦄ ⦃r⦄, Ub s f r →
      Ub s (lift ψ f) (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := (lift_est (E := E) hw s).ub
  exact ⟨C, hC, fun _ _ hf => H hf trivial⟩

variable (d E) in
lemma ub_moment (e : ℕ) (s A : ℝ) :
    ∃ C > (0 : ℝ), ∀ ⦃g : X (d + e) → E⦄ ⦃r⦄, Ub s g r →
      (∀ (x : X d) (y : X e), g (X.append x y) ≠ 0 → len y ≤ A * len x) →
      Ub s (moment e g) (C * r) := /-impl-/ by
  exact (moment_est s A).ub

variable (d E) in
lemma bd_trace (s : ℝ) (hs : 1 / 2 < s) :
    ∃ C > (0 : ℝ), ∀ ⦃k⦄ ⦃g : X (d + 1) → E⦄ ⦃r⦄, Bd k s g r →
      Bd k (s - 1 / 2) (fun x => g (X.cons 0 x)) (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := (trace_est (d := d) (E := E) hs).bd
  exact ⟨C, hC, fun _ _ _ hf => H hf trivial⟩

variable (d E) in
lemma ub_trace (s : ℝ) (hs : 1 / 2 < s) :
    ∃ C > (0 : ℝ), ∀ ⦃g : X (d + 1) → E⦄ ⦃r⦄, Ub s g r →
      Ub (s - 1 / 2) (fun x => g (X.cons 0 x)) (C * r) := /-impl-/ by
  obtain ⟨C, hC, H⟩ := (trace_est (d := d) (E := E) hs).ub
  exact ⟨C, hC, fun _ _ hf => H hf trivial⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
