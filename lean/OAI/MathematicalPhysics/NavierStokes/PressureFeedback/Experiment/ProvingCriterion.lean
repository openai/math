module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CriterionAtFixedViscosity
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.FamilyDefs
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Experiment.SmoothSolutionMapAtOneChamber
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Proving the criterion

Work with the smooth solution map (`Device`) to show that the
linearized performance (`Passes`) gives both experimental results.

* Transmission through a calculus for `Tracks`.
* Dual signals to control tests.
* Transversality at sufficiently nearby references as well.
* Applying both at once on an augmented signal space.

## Score calculus and transmission

Use the same scorecard `Tracks` for derivatives, nonlinear errors
and the actual increments, working in any model `Device`.

* Scores respect linear combinations.
* Any small error in history space can be absorbed at an arbitrarily
  small price in all estimates.
* Choosing launch coordinates through the criterion on basis vectors
  gives control of scores on arbitrary signals.
* Combine with noise and small nonlinear errors to get transmission.
-/

open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter _root_.MeasureTheory
open scoped Topology ContDiff

namespace PressureFeedback.Experiment
open scoped FastNormed FastVector FastRealJet

section

open Module

variable {d count : ℕ} {B : Bench d} {ε M H δ N : ℝ} {κ : ℝ → ℝ}

variable {P G X : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : G →ₗ[ℝ] VF} {β : G →ₗ[ℝ] ℝ → VJet d}

namespace Bench

lemma Leak.add {w v : ℝ → VF} (hw : B.Leak w ε) (hv : B.Leak v δ) :
    B.Leak (w + v) (ε + δ) :=
  fun _ ht _ hx => (norm_add_le ..).trans (add_le_add (hw _ ht _ hx) (hv _ ht _ hx))

structure Conditions (B : Bench d) (κ : ℝ → ℝ) (N : ℝ) : Prop where
  size : B.Size N
  ge : ∀ s, 1 ≤ κ s

/-! ### Linear combinations -/

namespace Lens

variable {L : Lens B X} {x y : X} {M' H' : ℝ} {a b : ℝ → VJet d} {sharp : Prop}

abbrev Scores (L : Lens B X) (κ : ℝ → ℝ) (x : X) := B.Tracks κ (L.raw x)

namespace Scores

lemma grow (hx : L.Scores κ x a ε M H sharp) (h : B.Conditions κ N)
    (le : ε ≤ δ) (le' : M ≤ M') (high : H ≤ H') :
    L.Scores κ x a δ M' H' sharp where
  leak := hx.leak.mono le
  inner c := Primitive.mono (hx.inner c) le
  precise p c s hs := (hx.precise p c s hs).trans
    (mul_le_mul_of_nonneg_right le (zero_le_one.trans (h.ge s)))
  outer t ht := (hx.outer t ht).trans le'
  peak_in c s hs := (hx.peak_in c s hs).trans high
  peak_out t ht := (hx.peak_out t ht).trans high

lemma weaken (hx : L.Scores κ x a ε M H sharp) : L.Scores κ x a ε M H False :=
  { hx with precise := False.elim }

lemma outside_add (x y : X) {t} (ht : t ∈ B.obs) :
    B.outside (L.raw (x + y)) t = B.outside (L.raw x) t + B.outside (L.raw y) t := by
  lift t to B.obs using ht
  rw [← L.outer_eq, ← L.outer_eq, ← L.outer_eq, map_add]
  rfl

lemma outside_smul (r : ℝ) (x) {t} (ht : t ∈ B.obs) :
    B.outside (L.raw (r • x)) t = r • B.outside (L.raw x) t := by
  lift t to B.obs using ht
  rw [← L.outer_eq, ← L.outer_eq, map_smul]
  rfl

lemma inside_add (x y : X) (c) {s} (hs : s ∈ B.child) :
    B.inside c (L.raw (x + y)) s = B.inside c (L.raw x) s + B.inside c (L.raw y) s := by
  lift s to B.child using hs
  rw [← L.inner_eq, ← L.inner_eq, ← L.inner_eq, map_add]
  rfl

lemma inside_smul (r : ℝ) (x) (c) {s} (hs : s ∈ B.child) :
    B.inside c (L.raw (r • x)) s = r • B.inside c (L.raw x) s := by
  lift s to B.child using hs
  rw [← L.inner_eq, ← L.inner_eq, map_smul]
  rfl

lemma plus {x y z : VJet d} (eq : z = x + y) (h : ‖x‖ ≤ M) (k : ‖y‖ ≤ M') : ‖z‖ ≤ M + M' :=
  eq ▸ (norm_add_le ..).trans (add_le_add h k)

lemma scale {x z : VJet d} {r : ℝ} (eq : z = r • x) (h : ‖x‖ ≤ M) : ‖z‖ ≤ |r| * M := by
  rw [eq, norm_smul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

lemma add (hx : L.Scores κ x a ε M H sharp) (hy : L.Scores κ y b δ M' H' sharp)
    (h : B.Conditions κ N) :
    L.Scores κ (x + y) (a + b) (ε + δ) (M + M') (H + H') sharp where
  leak := by rw [map_add]; exact hx.leak.add hy.leak
  inner c := Primitive.congr h.size.E₀ (Primitive.add (hx.inner c) (hy.inner c)) fun s hs => by
    simp only [Pi.add_apply, inside_add _ _ c hs]
    exact add_add_add_comm ..
  precise q c s hs := by
    rw [add_mul, inside_add _ _ c (h.size.unit (Ioo_subset_Icc_self hs)), Pi.add_apply]
    exact plus (add_add_add_comm ..) (hx.precise q c s hs) (hy.precise q c s hs)
  outer t ht := plus (outside_add _ _ ht.1) (hx.outer t ht) (hy.outer t ht)
  peak_in c s hs := plus (inside_add _ _ c hs) (hx.peak_in c s hs) (hy.peak_in c s hs)
  peak_out t ht := plus (outside_add _ _ ht) (hx.peak_out t ht) (hy.peak_out t ht)

lemma smul (hx : L.Scores κ x a ε M H sharp) (r : ℝ) (h : B.Conditions κ N) :
    L.Scores κ (r • x) (r • a) (|r| * ε) (|r| * M) (|r| * H) sharp where
  leak t ht z hz := by
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hx.leak t ht z hz) (abs_nonneg _)
  inner c := Primitive.congr h.size.E₀ (Primitive.smul (hx.inner c) r) fun s hs => by
    simp only [Pi.add_apply, Pi.smul_apply, inside_smul _ _ c hs, smul_add]
  precise q c s hs := by
    rw [mul_assoc, inside_smul _ _ c (h.size.unit (Ioo_subset_Icc_self hs)), Pi.smul_apply]
    exact scale (smul_add ..).symm (hx.precise q c s hs)
  outer t ht := scale (outside_smul _ _ ht.1) (hx.outer t ht)
  peak_in c s hs := scale (inside_smul _ _ c hs) (hx.peak_in c s hs)
  peak_out t ht := scale (outside_smul _ _ ht) (hx.peak_out t ht)

/-- Small residuals get arbitrarily small scores (for zero net). -/
lemma tiny (L : Lens B X) (h : B.Conditions κ N) :
    ∃ K > 0, ∀ {x ε sharp}, K * ‖x‖ ≤ ε → L.Scores κ x 0 ε ε ε sharp := by
  obtain ⟨A, hA⟩ := (Set.finite_range (fun c => ‖L.inner c‖)).bddAbove
  let K := max (max 1 (B.E * A)) ‖L.outer‖
  have one : 1 ≤ K := (le_max_left ..).trans (le_max_left ..)
  have ea : B.E * A ≤ K := (le_max_right ..).trans (le_max_left ..)
  refine ⟨K, one_pos.trans_le one, ?_⟩
  intro x ε sharp hx
  have nx : ‖x‖ ≤ ε := (le_mul_of_one_le_left (norm_nonneg _) one).trans hx
  have bd c s (hs : s ∈ B.child) : ‖B.inside c (L.raw x) s‖ ≤ A * ‖x‖ := by
    lift s to B.child using hs
    rw [← L.inner_eq]
    exact ((L.inner c x).norm_coe_le_norm s).trans ((L.inner c).le_of_opNorm_le
      (hA (mem_range_self _)) x)
  have sc : B.E * (A * ‖x‖) ≤ ε := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ea (norm_nonneg _)).trans hx
  have peak c s (hs : s ∈ B.child) : ‖B.inside c (L.raw x) s‖ ≤ ε :=
    calc
      _ ≤ B.E * ‖B.inside c (L.raw x) s‖ := le_mul_of_one_le_left (norm_nonneg _) h.size.E
      _ ≤ ε := (mul_le_mul_of_nonneg_left (bd c s hs) h.size.E₀).trans sc
  have ext t (ht : t ∈ B.obs) : ‖B.outside (L.raw x) t‖ ≤ ε := by
    lift t to B.obs using ht
    rw [← L.outer_eq]
    exact (L.outer _).norm_coe_le_norm t |>.trans
      ((L.outer.le_of_opNorm_le (le_max_right ..) x).trans hx)
  refine ⟨fun t ht z _ => (L.bound x _ (h.size.observe ht) z).trans nx,
    fun c => ?_, fun _ c s hs => ?_, fun t ht => ext t ht.1, peak, ext⟩
  · rw [add_zero]
    exact Primitive.mono (Primitive.bdd
      ((L.continuousOn c x).intervalIntegrable_of_Icc h.size.E₀) (bd c)) sc
  · rw [Pi.zero_apply, add_zero]
    exact (peak c s (h.size.unit (Ioo_subset_Icc_self hs))).trans
      (le_mul_of_one_le_right ((norm_nonneg _).trans nx) (h.ge s))

lemma zero (h : B.Conditions κ N) : L.Scores κ 0 0 0 0 0 sharp := by
  obtain ⟨_, _, k⟩ := tiny L h
  exact k (by simp)

lemma sum (h : B.Conditions κ N) {ι : Type*} {s : Finset ι} {u : ι → X}
    {v : ι → ℝ → VJet d} {m n k : ι → ℝ}
    (hu : ∀ i ∈ s, L.Scores κ (u i) (v i) (m i) (n i) (k i) sharp) :
    L.Scores κ (∑ i ∈ s, u i) (∑ i ∈ s, v i) (∑ i ∈ s, m i) (∑ i ∈ s, n i)
      (∑ i ∈ s, k i) sharp := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (L := L) (sharp := sharp) h)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hu _ (Finset.mem_insert_of_mem hj))) h

end Scores
end Lens

/-! ### Basis and budget

We can ask for *any* finite set of signals in the criterion.
Ask for signals so large that no basis-conversion factor need enter
our ledger: every unit signal has coefficient cost at most one.
-/

section Basis

variable (a : Basis (Fin count) ℝ G)

def Wide : Prop :=
  ∀ z, ‖z‖ ≤ 1 → ∑ i, |a.repr z i| ≤ 1

lemma wide_basis (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] :
    ∃ (count : ℕ) (a : Basis (Fin count) ℝ G), Wide a := by
  let b := finBasis ℝ G
  let f (z : G) := ∑ i, |b.repr z i|
  have fc : Continuous f :=
    continuous_finsetSum _ fun i _ =>
      (b.coord i).continuous_of_finiteDimensional.abs
  obtain ⟨C, h⟩ := ((isCompact_closedBall 0 1).image fc).bddAbove
  let A := max 1 C
  have hp : 0 < A := one_pos.trans_le (le_max_left _ _)
  refine ⟨_, b.unitsSMul (fun _ => Units.mk0 A hp.ne'), fun z hz => ?_⟩
  simp only [Basis.repr_unitsSMul, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
    smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp, ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hp, mul_one]
  exact (h (mem_image_of_mem f (mem_closedBall_zero_iff.mpr hz))).trans (le_max_right _ _)

variable {a}

lemma Wide.bill (b : Wide a) {z : G} (hz : ‖z‖ ≤ 1) (he : 0 ≤ ε) :
    ∑ i, |a.repr z i| * ε ≤ ε := by
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left he (b _ hz)

end Basis
end Bench

namespace Budget

variable (b : Budget ε M H δ N)
include b

lemma twice : ε + ε ≤ δ := by
  linarith only [b.error, b.small.1]

lemma old_le : M ≤ N :=
  (le_mul_of_one_le_left (zero_le_one.trans b.old) (by norm_num : (1 : ℝ) ≤ 3)).trans b.exterior

lemma pulse (p : B.Pulses (ε / B.n ^ 2 / H)) :
    B.Pulses (δ / B.n ^ 2 / (3 * H)) := by
  apply LocalControl.Brief.mono p Subset.rfl
  rw [div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans b.height)
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' (by norm_num)).mpr b.error) (sq_nonneg _)

end Budget

namespace Bench

/-! ### Choosing launch coordinates -/

namespace Device

variable (D : Device B f P X)

/-- Control of scores on unit signals. -/
def Shapes (β : G →ₗ[ℝ] ℝ → VJet d) (κ : ℝ → ℝ) (ε M H : ℝ) :=
  ∀ z, ‖z‖ ≤ 1 →
    D.lens.Scores κ (D.dot (0, z)) (-β z) ε M H True

lemma shape {b : Basis (Fin count) ℝ G} (wide : Wide b)
    (h : B.Conditions κ N) (budget : Budget ε M H δ N)
    (shape : ∀ i, B.Tracks κ (B.response (f (b i)) 0) (-β (b i)) ε M H True) :
    D.Shapes β κ ε M H := by
  intro z hz
  let l := D.dot.comp (ContinuousLinearMap.inr ..)
  have sc i : D.lens.Scores κ (l (b i)) (-β (b i)) ε M H True :=
    (shape i).congr h.size (D.dot_response 0 _)
  have sum := Lens.Scores.sum h (s := Finset.univ)
    (fun i _ => (sc i).smul (b.repr z i) h)
  change D.lens.Scores κ (l z) _ _ _ _ _
  rw [← b.sum_repr z, map_sum, map_sum]
  simp only [smul_neg, Finset.sum_neg_distrib] at sum
  simp only [map_smul]
  exact sum.grow h
    (wide.bill hz budget.small.1.le)
    (wide.bill hz (zero_le_one.trans budget.old))
    (wide.bill hz (zero_le_one.trans budget.height))

/-! ### Leakage at the new reference -/

variable {p : P} {v : VF} {W : ℝ → VF}

lemma base (hp : D.rep p v W) (good : (p, 0) ∈ D.region) :
    (B.around v W).Success v 0 ∧
    EqOn (D.lens.raw (D.sol (p, 0))) (B.around v W).baseline B.times := by
  simpa only [map_zero, add_zero] using! D.correct (g := 0) (z := 0) good hp

lemma leak (h : B.Size N) (he : 0 < ε) (hl : B.Leak B.baseline ε) :
    ∀ᶠ p in 𝓝 0, ∀ {v W}, D.rep p v W → (p, 0) ∈ D.region →
      (B.around v W).Leak (B.around v W).baseline (ε + ε) := by
  have t : Tendsto (fun p => D.sol (p, 0)) (𝓝 0) (𝓝 (D.sol 0)) :=
    (D.smooth 0 D.origin).continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have start : B.Leak (D.lens.raw (D.sol 0)) ε :=
    hl.congr h (D.base D.zero D.origin).2
  filter_upwards [t (Metric.closedBall_mem_nhds _ he)] with p hp v W rep good
  have tail : B.Leak (D.lens.raw (D.sol (p, 0) - D.sol 0)) ε :=
    fun _ ht _ _ => (D.lens.bound _ _ (h.observe ht) _).trans
      (by rw [← dist_eq_norm_sub]; exact hp)
  have both := start.add tail
  rw [← map_add, add_sub_cancel] at both
  exact both.congr h (D.base rep good).2.symm

/-! ### Score the increment -/

variable {signals : Fin count → ℝ → VJet d}

-- Add three scores: signal, noise, error. Also handle the special
-- case of no signal with exterior disturbances only.
lemma increment (h : B.Conditions κ N) (b : Budget ε M H δ N)
    (shape : D.Shapes β κ ε M H) (passes : B.Passes κ signals ε M H)
    {x : X} {α : ℝ} {z} (hz : ‖z‖ ≤ 1) {g : Noise d} (hg : B.Admissible g)
    (err : D.lens.Scores κ (x - α • D.dot (g, z)) 0 (|α| * ε) (|α| * ε) (|α| * ε) False) :
    D.lens.Scores κ x (α • (-β z + B.direct g))
      (δ * |α|) (N * |α|) (3 * H * |α|) False ∧
    (z = 0 → (∀ v, (g v).1 = 0) →
      ∀ t ∈ B.obs \ B.Z, ‖B.outside (D.lens.raw x) t‖ ≤
        |α| * (N * (∫ v in (1 : ℝ)..t, ‖(g v).2‖) + δ)) := by
  have eq := D.dot_response g 0
  rw [map_zero] at eq
  constructor
  · have noise : D.lens.Scores κ (D.dot (g, 0)) (B.direct g) ε M H False :=
      (passes.disturbance g hg).toTracks.congr h.size eq
    have both := ((shape z hz).weaken.add noise h).smul α h
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero] at both
    have sum := both.add err h
    rw [add_sub_cancel, add_zero] at sum
    have charge {u v} (hu : ε ≤ u) (hv : 3 * u ≤ v) :
        |α| * (u + u) + |α| * ε ≤ v * |α| := by
      rw [← mul_add, mul_comm v]
      exact mul_le_mul_of_nonneg_left (by linarith only [hu, hv]) (abs_nonneg _)
    exact sum.grow h (charge le_rfl b.error)
      (charge (b.small.2.trans b.old) b.exterior)
      (charge (b.small.2.trans b.height) le_rfl)
  · rintro rfl pure t ht
    rw [← add_sub_cancel (α • D.dot (g, 0)) x, Lens.Scores.outside_add _ _ ht.1,
      Lens.Scores.outside_smul _ _ ht.1, outside_congr h.size eq ht.1]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (passes.exterior g hg pure _ ht)
      (abs_nonneg _)) (err.outer _ ht)).trans ?_
    rw [← mul_add, add_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right b.old_le
        (intervalIntegral.integral_nonneg ht.1.1 (fun _ _ => norm_nonneg _)))
      b.twice) (abs_nonneg _)

/-! ### Decode and conclude -/

/-- Transmission also for nearby references. -/
lemma transmission (hf : ∀ z, B.Seed (f z))
    (h : B.Conditions κ N) (b : Budget ε M H δ N)
    (shape : D.Shapes β κ ε M H) (passes : B.Passes κ signals ε M H) :
    ∃ r, ∀ᶠ p in 𝓝 0, ∀ {v W}, D.rep p v W →
      Transmits (B.around v W) N δ β f r := by
  obtain ⟨K, k, tiny⟩ := Lens.Scores.tiny D.lens h
  obtain ⟨r, hr, near⟩ := D.first_order (div_pos b.small.1 k)
  refine ⟨r, ?_⟩
  filter_upwards [near, D.leak h.size b.small.1 passes.leak]
    with p ⟨good, hp⟩ leak v W rep
  obtain ⟨start, base⟩ := D.base rep good
  refine ⟨hf, hr, start, (leak rep good).mono b.twice,
    3 * H, one_le_mul_of_one_le_of_one_le (by norm_num) b.height, b.pulse passes.pulses, ?_⟩
  intro z hz g hg α ha w₀ w δout
  -- score the change in history space
  let g' : Noise d := MeasHist.ofBound hg.measurable hg.bounded
  let u := α • (g', z)
  obtain ⟨gu, est⟩ := hp (g', z) (max_le (MeasHist.norm_le hg.bounded) hz) α ha
  have small : K * ‖D.change p u - α • D.dot (g', z)‖ ≤ |α| * ε := by
    refine (mul_le_mul_of_nonneg_left est k.le).trans ?_
    rw [mul_left_comm, mul_div_cancel₀ _ k.ne']
  obtain ⟨sc, pure⟩ := D.increment h b shape passes hz (g := g') { hg with } (tiny small)
  -- read this as estimates on the actual changes
  have run := D.correct (g := α • g') (z := α • z) gu rep
  rw [map_smul] at run
  have now : EqOn (D.lens.raw (D.sol (p, u))) w B.times := run.2
  have out : EqOn δout (B.outside (D.lens.raw (D.change p u))) B.obs := by
    intro t ht
    lift t to B.obs using ht
    rw [← D.lens.outer_eq, change, map_sub, ContinuousMap.sub_apply,
      D.lens.outer_eq, D.lens.outer_eq, outside_congr h.size now t.property,
      outside_congr h.size base t.property]
    rfl
  refine ⟨run.1, sc.leak.congr h.size ?_, ?_, ?_, ?_⟩
  · rw [change, map_sub]
    exact fun _ ht => congrArg₂ (· - ·) (now.symm ht) (base.symm ht)
  · intro c δin
    have eq : EqOn δin (B.inside c (D.lens.raw (D.change p u))) B.child := by
      intro s hs
      lift s to B.child using hs
      rw [← D.lens.inner_eq, change, map_sub, ContinuousMap.sub_apply,
        D.lens.inner_eq, D.lens.inner_eq, inside_congr h.size now c s.property,
        inside_congr h.size base c s.property]
      rfl
    refine ⟨fun s hs => (congrArg norm (eq hs)).trans_le (sc.peak_in c s hs),
      Primitive.congr h.size.E₀ (sc.inner c) ?_⟩
    rw [sub_eq_add_neg, add_comm _ δin, add_assoc, add_comm (α • (B.around v W).direct g),
      ← smul_neg, ← smul_add]
    exact fun _ hs => congrArg₂ (· + ·) (eq hs) rfl
  · exact fun t ht => (congrArg norm (out ht)).trans_le (sc.peak_out t ht)
  · intro t ht
    rw [out ht.1]
    exact ⟨sc.outer t ht, fun h k => pure h k t ht⟩

end Device
end Bench

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Send just the first family of signals. -/
lemma Transmits.left {γ : F →ₗ[ℝ] ℝ → VJet d} {f : (G × F) →ₗ[ℝ] VF} {r}
    (h : Transmits B N δ (β.coprod γ) f r) :
    Transmits B N δ β (f.comp (LinearMap.inl ..)) r := by
  obtain ⟨P, lo, pulses, send⟩ := h.send
  refine ⟨fun _ => h.seed _, h.pos, h.start, h.leak, P, lo, pulses, ?_⟩
  intro z hz g hg α ha w₀ w out
  have k := send (z, 0) (max_le hz (by simp)) g hg α ha
  rw [show β.coprod γ (z, 0) = β z by simp] at k
  obtain ⟨ok, leak, inn, peak, ext⟩ := k
  exact ⟨ok, leak, inn, peak, fun t ht => ⟨(ext t ht).1, fun eq => (ext t ht).2 (by rw [eq]; rfl)⟩⟩

end

/-!
## Concluding the criterion: transversality

In addition to transmission we get exact control (also for perturbed
references) using the same smooth solution map. This yields
`Bench.Performs` in a fixed chamber, under the criterion.

Test readings have linearized control by the scorecard plus the envelope
inequality. We augment signals with dual signals to ensure transversality:
response on pure signals has to fit well on the whole measurement interval
(even pointwise, up to tolerance times envelope there). This is so the
readings against test measures, which may be singular, also fit.
-/

/-! ### Test readings and dual signals

We begin a little more generally (arbitrary normed spaces for signals
and measure values; arbitrary separating pairing). To get surjectivity
we use dominated convergence: test on an arbitrary open-set indicator
by approximation, then use independence of the measures. -/

namespace Tests

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Smooth signals
def S : Submodule ℝ (ℝ → E) where
  carrier := {f | ContDiff ℝ ∞ f ∧ tsupport f ⊆ OpenUnit}
  zero_mem' := ⟨contDiff_const, by simp⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,
    (tsupport_add ..).trans (union_subset hf.2 hg.2)⟩
  smul_mem' c _ hf := ⟨contDiff_const.smul hf.1,
    (tsupport_smul_subset_right (fun _ => c) _).trans hf.2⟩

-- Restriction to closed unit interval
def rest : S E →ₗ[ℝ] C(unitInterval, E) where
  toFun f := ⟨_, f.property.1.continuous.comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def emb : OpenUnit → unitInterval := inclusion Ioo_subset_Icc_self

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma integrable (μ : VectorMeasure OpenUnit F) [hfin : IsFiniteMeasure μ.variation]
    (f : C(unitInterval, E)) :
    μ.Integrable (fun x => f (emb x)) :=
  Integrable.of_bound
    (f.continuous.comp (continuous_inclusion Ioo_subset_Icc_self)).aestronglyMeasurable
    ‖f‖ (Eventually.of_forall fun _ => f.norm_coe_le_norm _)

variable (B : E →L[ℝ] F →L[ℝ] ℝ)

def eval (μ : VectorMeasure OpenUnit F) [hfin : IsFiniteMeasure μ.variation] :
    C(unitInterval, E) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ᵛ x, f (emb x) ∂[B; μ]
      map_add' := fun f g => VectorMeasure.integral_fun_add (integrable μ f) (integrable μ g)
      map_smul' := fun _ _ => VectorMeasure.integral_fun_smul .. }
    (‖B‖ * μ.variation.real univ)
    (fun f => by
      rw [mul_comm _ ‖f‖, ← mul_assoc]
      exact VectorMeasure.norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun _ => f.norm_coe_le_norm _))

omit [NormedSpace ℝ F] in
lemma zero_open (μ : VectorMeasure OpenUnit F)
    (h : ∀ U, IsOpen U → μ U = 0) : μ = 0 := by
  refine VectorMeasure.ext fun s hs => ?_
  change μ s = 0
  induction s, hs using MeasurableSpace.induction_on_inter
      (BorelSpace.measurable_eq (α := OpenUnit)) isPiSystem_isOpen with
  | empty => exact μ.empty
  | basic U hU => exact h U hU
  | compl s hs hi => rw [VectorMeasure.of_compl hs, h _ isOpen_univ, hi, sub_self]
  | iUnion f hd hm hi => rw [VectorMeasure.of_disjoint_iUnion hm hd]; simp [hi]

-- Bounded pointwise approximation of open-set indicators by smooth signals.
lemma approx {U : Set OpenUnit} (hU : IsOpen U) (v : E) :
    ∃ f : ℕ → S E, (∀ n x, ‖(f n).1 x‖ ≤ ‖v‖) ∧
      ∀ x : OpenUnit, Tendsto (fun n => (f n).1 x) atTop (𝓝 (U.indicator (fun _ => v) x)) := by
  obtain ⟨g, supp, smooth, range⟩ :=
    (isOpen_Ioo.isOpenMap_subtype_val U hU).exists_contDiff_support_eq (n := ⊤)
  let f (n : ℕ) x := Real.smoothTransition (n * g x - 1) • v
  have off n {x} (h : g x = 0) : f n =ᶠ[𝓝 x] 0 := by
    filter_upwards [((continuous_const.mul smooth.continuous).continuousAt (x := x)).eventually
      (gt_mem_nhds (by simp [h] : n * g x < 1))] with y hy
    change n * g y < 1 at hy
    unfold f
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le), zero_smul]
    rfl
  have hf n : f n ∈ S E := by
    refine ⟨(Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul smooth).sub contDiff_const)).smul contDiff_const, fun x hx => ?_⟩
    have hn : x ∈ Function.support g :=
      fun h => notMem_tsupport_iff_eventuallyEq.mpr (off n h) hx
    rw [supp] at hn
    obtain ⟨z, -, rfl⟩ := hn
    exact z.property
  refine ⟨fun n => ⟨_, hf n⟩, fun n x => ?_, fun x => ?_⟩
  · change ‖Real.smoothTransition _ • v‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · have he : g x ≠ 0 ↔ x ∈ U := by
      rw [← Function.mem_support, supp, Subtype.val_injective.mem_set_image]
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ U
    · have hpos := lt_of_le_of_ne (range (mem_range_self x.val)).1 (he.mpr hx).symm
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually
        (eventually_ge_atTop (1 + 1))] with n hn
      change U.indicator _ x = Real.smoothTransition _ • v
      rw [Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr hn),
        one_smul, indicator_of_mem hx]
    · refine Eventually.of_forall fun n => ?_
      exact (indicator_of_notMem hx _).trans
        (off n (not_ne_iff.mp (he.not.mpr hx))).eq_of_nhds.symm

variable {ι : Type*} [Fintype ι]

lemma surj (μ : ι → VectorMeasure OpenUnit F) [hfin : ∀ i, IsFiniteMeasure (μ i).variation]
    (hi : LinearIndependent ℝ μ)
    (sep : ∀ w, (∀ v, B v w = 0) → w = 0) :
    ∃ β : (ι → ℝ) →ₗ[ℝ] S E, ∀ z i, eval B (μ i) (rest E (β z)) = z i := by
  -- Test vectors attainable with smooth signals form the range of L.
  let L := LinearMap.pi fun i => (eval B (μ i)).toLinearMap.comp (rest E)
  suffices L.range = ⊤ by
    obtain ⟨β, h⟩ := L.exists_rightInverse_of_surjective this
    exact ⟨β, fun z i => congrFun (LinearMap.congr_fun h z) i⟩
  by_contra h
  obtain ⟨a, ha, ak⟩ := L.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  -- A nonzero annihilator would give a dependence of the measures.
  let c i := a ((Pi.basisFun ℝ ι) i)
  suffices ∑ i, c i • μ i = 0 by
    exact ha ((Pi.basisFun ℝ ι).ext (Fintype.linearIndependent_iff.mp hi c this))
  refine zero_open _ fun U hU => sep _ fun v => ?_
  let z i := B v (μ i U)
  suffices z ∈ L.range by
    have az := LinearMap.mem_ker.mp (ak this)
    rw [← (Pi.basisFun ℝ ι).sum_repr z] at az
    rw [sum_apply, map_sum]
    simp only [map_sum, Pi.basisFun_repr, smul_apply, map_smul, smul_eq_mul] at az ⊢
    simpa only [z, c, mul_comm] using az
  -- Key point: by dominated convergence z is indeed attainable.
  obtain ⟨f, bound, lim⟩ := approx hU v
  suffices Tendsto (L ∘ f) atTop (𝓝 z) from
    L.range.closed_of_finiteDimensional.mem_of_tendsto this
      (Eventually.of_forall fun n => ⟨f n, rfl⟩)
  refine tendsto_pi_nhds.mpr fun i => ?_
  change Tendsto (fun n => ∫ᵛ x, (f n).1 x ∂[B; μ i]) atTop (𝓝 (B v (μ i U)))
  rw [← VectorMeasure.integral_indicator_const _ hU.measurableSet]
  exact VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => ‖v‖)
    (fun n => ((f n).property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => bound n x)
    (Eventually.of_forall lim)

lemma error (hB : ‖B‖ ≤ 1)
    (μ : VectorMeasure OpenUnit F) [hfin : IsFiniteMeasure μ.variation]
    {σ : Measure OpenUnit} {κ : ℝ → ℝ} (hle : μ.variation ≤ σ) (he : Envelope σ κ)
    {f : C(unitInterval, E)} {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ t : OpenUnit, ‖f (emb t)‖ ≤ ε * κ t) :
    ‖eval B μ f‖ ≤ ε * (1 + σ.real univ) := calc
  _ ≤ ‖B‖ * ∫ t, ‖f (emb t)‖ ∂μ.variation := VectorMeasure.norm_integral_le_integral_norm
  _ ≤ ∫ t, ‖f (emb t)‖ ∂μ.variation :=
    mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hB
  _ ≤ ∫ t : OpenUnit, ε * κ t ∂μ.variation :=
    integral_mono (integrable μ f).norm ((he.integrable.mono_measure hle).const_mul _) hf
  _ ≤ ∫ t : OpenUnit, ε * κ t ∂σ :=
    integral_mono_measure hle
      (Eventually.of_forall fun _ => mul_nonneg hε (zero_le_one.trans (he.ge _)))
      (he.integrable.const_mul _)
  _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left he.integral hε

end Tests

variable {d m : ℕ}

/-- Independent tests admit smooth dual signals in the open unit interval. -/
theorem Test.dualSignals {μ : Fin m → Test d}
    (hf : ∀ i, (μ i).Finite) (hi : LinearIndependent ℝ μ) :
    ∃ β : (Fin m → ℝ) →ₗ[ℝ] ℝ → VJet d, (∀ z, Signal (β z)) ∧
      ∀ z i, reading (μ i) (β z) = z i := by
  obtain ⟨β, hβ⟩ := Tests.surj (E := VJet d) (F := VJet d →L[ℝ] ℝ)
    (ContinuousLinearMap.apply ℝ ℝ) μ (hfin := hf) hi (fun _ h => ContinuousLinearMap.ext h)
  exact ⟨(Tests.S _).subtype.comp β, fun z => (β z).property, hβ⟩

namespace Test.Finite

variable {μ : Test d}

/-- Reading against a finite test, as functional on continuous curves. -/
def eval (hf : μ.Finite) : C(unitInterval, VJet d) →L[ℝ] ℝ :=
  Tests.eval (F := VJet d →L[ℝ] ℝ) (ContinuousLinearMap.apply ℝ ℝ) μ (hfin := hf)

theorem eval_eq (hf : μ.Finite)
    {f : C(unitInterval, VJet d)} {g : ℝ → VJet d} (h : ∀ t, f t = g t) :
    hf.eval f = reading μ g := by
  have he : (fun t => f (Tests.emb t)) = fun t : OpenUnit => g t := funext fun t => h (Tests.emb t)
  unfold reading
  rw [← he]
  rfl

theorem eval_le (hf : μ.Finite)
    {σ : Measure OpenUnit} {κ : ℝ → ℝ} (hle : μ.variation ≤ σ) (he : Envelope σ κ)
    {f : C(unitInterval, VJet d)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t : OpenUnit, ‖f (Tests.emb t)‖ ≤ ε * κ t) :
    ‖hf.eval f‖ ≤ ε * (1 + σ.real univ) :=
  Tests.error (F := VJet d →L[ℝ] ℝ) (ContinuousLinearMap.apply ℝ ℝ)
    ((ContinuousLinearMap.opNorm_flip _).trans_le ContinuousLinearMap.norm_id_le)
    μ (hfin := hf) hle he hε h

end Test.Finite

namespace Bench

variable {B : Bench d}
  {P X G : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {κ : ℝ → ℝ} {ε N : ℝ} {μ : Fin m → Test d} {σ : Measure OpenUnit}
  {γ : Values m →ₗ[ℝ] ℝ → VJet d}

/-! ### Linear estimate after applying test readings -/

lemma matrix
    (fin : ∀ i, (μ i).Finite) (dom : ∀ i, (μ i).variation ≤ σ)
    (dual : ∀ z i, reading (μ i) (γ z) = z i)
    (hγ : ∀ z, Signal (γ z))
    (env : Envelope σ κ) (he : 0 ≤ ε)
    (A : Values m →L[ℝ] C(unitInterval, VJet d))
    (approx : ∀ z, ‖z‖ ≤ 1 → ∀ t : OpenUnit, ‖A z (Tests.emb t) - γ z t‖ ≤ ε * κ t) :
    ‖(ContinuousLinearMap.pi (fun i => (fin i).eval)).comp A - 1‖ ≤
      ε * (1 + σ.real univ) := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) (fun z hz => ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  change ‖(fin i).eval (A z) - z i‖ ≤ _
  let g : C(unitInterval, VJet d) :=
    ⟨_, (hγ z).1.continuous.comp continuous_subtype_val⟩
  rw [← dual z i, ← (fin i).eval_eq (f := g) (g := γ z) (fun _ => rfl), ← map_sub]
  exact (fin i).eval_le (dom i) env he (approx z hz.le)

/-! ### Smoothness and transversality at nearby references -/

def onUnit (h : B.Size N) : C(unitInterval, B.child) :=
  ⟨_, continuous_subtype_val.subtype_mk (fun t => h.unit t.property)⟩

namespace Lens

variable (L : Lens B X) (h : B.Size N) (fin : ∀ i, (μ i).Finite)

def curve (c) := (ContinuousMap.compCLM ℝ _ (onUnit h)).comp (L.inner c)

def tests (c) := (ContinuousLinearMap.pi (fun i => (fin i).eval)).comp (L.curve h c)

lemma tests_eq {x w} (eq : EqOn (L.raw x) w B.times) (c) (i) :
    L.tests h fin c x i = reading (μ i) (B.inside c w) :=
  (fin i).eval_eq (f := L.curve h c x) (fun t =>
    (L.inner_eq c x (onUnit h t)).trans (inside_congr h eq c (onUnit h t).property))

end Lens

namespace Device

variable {f : G →ₗ[ℝ] VF}
  (D : Device B f P X) (h : B.Size N) (fin : ∀ i, (μ i).Finite)
  (i : Values m →L[ℝ] G)

-- Observation matrix at a perturbed reference. i injects the
-- control chart into the device's full launch coordinates.
def tangent (p : P) :=
  (vertical D.sol (p, 0)).comp ((ContinuousLinearMap.inr ..).comp i)

def jac (c : Bool) (p : P) :=
  (D.lens.tests h fin c).comp (D.tangent i p)

lemma jac_continuous (c) : ContinuousAt (D.jac h fin i c) 0 :=
  continuousAt_const.clm_comp
    (((vertical.continuous (D.smooth 0 D.origin)).comp (f := fun p => (p, 0))
      (continuousAt_id.prodMk continuousAt_const)).clm_comp continuousAt_const)

lemma probe_ok {p : P} (good : (p, 0) ∈ D.region) {v W} (rep : D.rep p v W) (c) :
    let B' := B.around v W
    let u := f.comp i.toLinearMap
    (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (B'.probe μ u c) x ∧ B'.Success (v + u x.2) x.1) ∧
    fderiv ℝ (fun z => B'.probe μ u c (0, z)) 0 = D.jac h fin i c p := by
  intro B' u
  let read := D.lens.tests h fin c
  let sol (x) := D.sol (p, x)
  let ι (x : Noise d × Values m) := (x.1, i x.2)
  have ins : ContDiff ℝ ∞ ι := contDiff_fst.prodMk (i.contDiff.comp contDiff_snd)
  have tends : Tendsto (fun x => (p, ι x)) (𝓝 0) (𝓝 (p, 0)) := by
    have e : ι 0 = 0 := by simp [ι]
    exact tendsto_const_nhds.prodMk_nhds (e ▸ ins.continuous.tendsto 0)
  have near : ∀ᶠ x in 𝓝 0, (p, ι x) ∈ D.region :=
    eventually_mem_set.mpr (tends (D.neighborhood _ good))
  have eq : B'.probe μ u c =ᶠ[𝓝 0] read ∘ sol ∘ ι :=
    near.mono fun _ gx =>
      funext fun _ => (D.lens.tests_eq h fin (D.correct gx rep).2 _ _).symm
  constructor
  · filter_upwards [near, eq.eventually_nhds] with x gx eqx
    refine ⟨?_, (D.correct gx rep).1⟩
    have sm : ContDiffAt ℝ ∞ (sol ∘ ι) x :=
      (D.smooth _ gx).comp x (f := fun x => (p, ι x)) (contDiffAt_const.prodMk ins.contDiffAt)
    exact (read.contDiff.contDiffAt.comp x sm).congr_of_eventuallyEq eqx
  · let a := (ContinuousLinearMap.inr ℝ (Noise d) G).comp i
    have der : HasFDerivAt sol (vertical D.sol (p, 0)) (a 0) := by
      rw [map_zero]
      exact vertical.has (D.smooth _ good)
    have t : Tendsto (fun z : Values m => ((0 : Noise d), z)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    refine HasFDerivAt.fderiv
      ((read.hasFDerivAt.comp _ (der.comp _ a.hasFDerivAt)).congr_of_eventuallyEq ?_)
    exact eq.comp_tendsto t

include h fin in
/-- Use matrix estimate at origin, then continuity. -/
lemma access (hf : ∀ z, B.Seed (f z))
    (dom : ∀ j, (μ j).variation ≤ σ)
    (hγ : ∀ z, Signal (γ z)) (dual : ∀ z j, reading (μ j) (γ z) = z j)
    (env : Envelope σ κ) (he : 0 ≤ ε) (small : ε * (1 + σ.real univ) < 1 / 2)
    {M H : ℝ} (shape : ∀ z, ‖z‖ ≤ 1 →
      D.lens.Scores κ (D.dot (0, i z)) (-γ z) ε M H True) :
    ∀ᶠ p in 𝓝 0, ∀ {v W}, D.rep p v W →
      ExactControl (B.around v W) μ (f.comp i.toLinearMap) := by
  have close (c) : ‖D.jac h fin i c 0 - 1‖ < 1 / 2 := by
    let A := (D.lens.curve h c).comp (D.tangent i 0)
    refine (matrix fin dom dual hγ env he A ?_).trans_lt small
    intro z hz t
    change ‖D.lens.inner c (D.dot (0, i z)) (onUnit h (Tests.emb t)) - γ z t‖ ≤ _
    rw [D.lens.inner_eq, sub_eq_add_neg]
    exact (shape z hz).precise trivial c t t.property
  -- Both central and fitted.
  have persist : ∀ᶠ p in 𝓝 0, ∀ c, ‖D.jac h fin i c p - 1‖ < 1 / 2 :=
    eventually_all.mpr fun c =>
      ((D.jac_continuous h fin i c).sub continuousAt_const).norm.eventually
        (gt_mem_nhds (close c))
  have t : Tendsto (fun p => (p, (0 : Noise d × G))) (𝓝 (0 : P)) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t D.nhds, persist] with p good close_p v W rep
  have ok := D.probe_ok h fin i good rep
  exact ExactControl.of_transverse (fun _ => hf _) (fun c => (ok c).1)
    fun c => by rw [(ok c).2]; exact close_p c

end Device
end Bench

/-! ## Joint conclusion -/

open Chamber Module Bench

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {β : F →ₗ[ℝ] ℝ → VJet d} {γ : G →ₗ[ℝ] ℝ → VJet d}

lemma signal_coprod (hβ : ∀ z, Signal (β z)) (hγ : ∀ z, Signal (γ z)) (z) :
    Signal (β.coprod γ z) :=
  (Tests.S _).add_mem (hβ z.1) (hγ z.2)

lemma dominates {μ : Fin m → Test d} (hf : ∀ i, (μ i).Finite) :
    ∃ σ : Measure OpenUnit, IsFiniteMeasure σ ∧ ∀ i, (μ i).variation ≤ σ := by
  have : ∀ i, IsFiniteMeasure (μ i).variation := hf
  exact ⟨∑ i, (μ i).variation, by infer_instance,
    fun i => Finset.single_le_sum (f := fun i => (μ i).variation)
      (fun _ _ => bot_le) (Finset.mem_univ i)⟩

public theorem criterion [KernelTheory] [HarmFrame] [Families] [ViscousTheory] :
    Criterion := by
  constructor
  intro d F _ _ _ β hβ m μ fin hi
  obtain ⟨γ, hγ, dual⟩ := Test.dualSignals fin hi
  obtain ⟨σ, hσ, dom⟩ := dominates fin
  obtain ⟨count, b, wide⟩ := wide_basis (F × Values m)
  refine ⟨_, fun j => β.coprod γ (b j), σ,
    fun _ => signal_coprod hβ hγ _, hσ, ?_⟩
  intro B ε M H δ N budget small setup κ env passes
  have h : B.Conditions κ N := ⟨setup.toSize, env.ge⟩
  obtain ⟨f, hf, score⟩ := passes.chart b
  obtain ⟨P, X, _, _, _, _, ⟨D⟩⟩ := device setup passes.reference hf
  have shape := D.shape wide h budget score
  -- Two experiments
  obtain ⟨r, tr⟩ := D.transmission hf h budget shape passes
  let i := ContinuousLinearMap.inr ℝ F (Values m)
  have ex := D.access (M := M) (H := H) h.size fin i hf dom hγ dual env
    budget.small.1.le small
    (fun z hz => by
      simpa only [show β.coprod γ (i z) = γ z by simp [i]]
        using shape (i z) (by simpa [i] using hz))
  obtain ⟨η, hη, near⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (tr.and ex)
  refine ⟨setup, _, r, _, (tr.self_of_nhds D.zero).left, ex.self_of_nhds D.zero,
    η, hη, fun v W loc => ?_⟩
  obtain ⟨p, hp, rep⟩ := D.localize hη.le loc
  obtain ⟨send, control⟩ := near (mem_closedBall_zero_iff.mpr hp)
  exact ⟨(send rep).left, control rep⟩

end PressureFeedback.Experiment

end

end OAI.MathematicalPhysics.NavierStokes
