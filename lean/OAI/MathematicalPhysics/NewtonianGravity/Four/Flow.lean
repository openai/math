module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import Mathlib.Analysis.ODE.ExistUnique
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Set MeasureTheory Filter
open scoped NNReal unitInterval

namespace OAI.MathematicalPhysics.NewtonianGravity.Four
-- Cache for instance search on these concrete spaces.
public instance {d : ℕ} : EffNormedSpace (V d) := inferInstance

namespace EffectiveFlow

open scoped FastNormed

section Integration

/-! ## Riemann sum certificate for effective integration -/

variable {E : Type} [NormedAddCommGroup E]

/-- Oscillation test at mesh width `1/n`. If the test passes, integration by left-endpoint
sampling has error at most `ε`. This test is semidecidable by effective compactness of
the unit interval (the disjuncts are strict inequalities). -/
def Osc (f : ℝ → E) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ s t : I, 1 / (n : ℝ) < dist (s : ℝ) (t : ℝ) ∨ dist (f s) (f t) < ε

lemma exists_osc {f : ℝ → E} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, Osc f (n + 1) ε := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := I) hf.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  rw [← Nat.cast_add_one] at hn
  exact ⟨n, fun s t => or_iff_not_imp_left.mpr fun hst =>
    h s s.2 t t.2 ((not_lt.mp hst).trans_lt hn)⟩

variable [NormedSpace ℝ E] [CompleteSpace E]

def riemann (f : ℝ → E) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (1 / (n : ℝ)) • f (k / (n : ℝ))

lemma dist_riemann {f : ℝ → E} (hf : Continuous f) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (h : Osc f n ε) :
    dist (∫ t in (0 : ℝ)..1, f t) (riemann f n) ≤ ε := by
  let a (k : ℕ) := k / (n : ℝ)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have a0 : a 0 = 0 := by unfold a; rw [Nat.cast_zero, zero_div]
  have an : a n = 1 := div_self hn'.ne'
  have am : Monotone a := fun _ _ h =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hn'.le
  rw [← a0, ← an, ← intervalIntegral.sum_integral_adjacent_intervals
    (fun _ _ => hf.intervalIntegrable _ _), dist_eq_norm, riemann, ← Finset.sum_sub_distrib]
  have total : ∑ _ ∈ Finset.range n, ε * (1 / (n : ℝ)) = ε := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div, mul_div_cancel₀ ε hn'.ne']
  refine (norm_sum_le_of_le _ ?_).trans_eq total
  intro k hk
  have ak0 := a0 ▸ am (Nat.zero_le k)
  have ak1 := an ▸ am (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
  have ak := am (Nat.le_succ k)
  have diff : a (k + 1) - a k = 1 / n := by
    unfold a
    rw [Nat.cast_add_one, add_div, add_sub_cancel_left]
  change ‖_ - _ • f (a k)‖ ≤ _
  rw [← diff, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans_eq ?_
  · rw [uIoc_of_le ak]
    intro t ht
    have d : dist t (a k) ≤ 1 / n := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le), ← diff]
      exact sub_le_sub ht.2 le_rfl
    rw [← dist_eq_norm]
    exact ((h ⟨t, ak0.trans ht.1.le, ht.2.trans ak1⟩
      ⟨a k, ak0, ak.trans ak1⟩).resolve_left d.not_gt).le
  · rw [abs_of_nonneg (sub_nonneg.mpr ak)]

variable [Rep E] [EffNormedSpace E]
  {α : Type} [Rep α] {o : Oracle} {f : α → ℝ → E}

theorem comp_integral_unit (hf : Comp o f) (hc : ∀ x, Continuous (f x)) :
    Comp o (fun x => ∫ t in (0 : ℝ)..1, f x t) := by
  refine EffMetric.approx
    (s := {p : α × ℚ × ℕ | Osc (f p.1) (p.2.2 + 1) p.2.1})
    (g := fun p => riemann (f p.val.1) (p.val.2.2 + 1)) ?_ ?_ ?_ ?_
  · unfold Osc
    effective
    intro; positivity
  · unfold riemann
    effective <;> intro <;> positivity
  · exact fun x q hq => exists_osc (hc x) (Rat.cast_pos.mpr hq)
  · exact fun p => dist_riemann (hc _) (Nat.succ_pos _) p.2

theorem comp_primitive {t : α → ℝ} (hf : Comp o f) (ht : Comp o t)
    (hc : ∀ x, Continuous (f x)) :
    Comp o (fun x => ∫ s in (0 : ℝ)..t x, f x s) := by
  have h : Comp o (fun x => ∫ s in (0 : ℝ)..1, f x (s * t x)) :=
    comp_integral_unit (f := fun x s => f x (s * t x)) (by effective)
      (fun x => (hc x).comp (continuous_id'.mul continuous_const))
  refine Comp.congr (f := fun x => t x • ∫ s in (0 : ℝ)..1, f x (s * t x)) (by effective) ?_
  intro x
  rw [intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]

end Integration

/-!
## Weighted Picard

We want effective evolution for normalized time on `[0,1]` given initial state,
right-hand side and global Lipschitz bound. We make Picard a 1/2-contraction by
evolving in the weighted variable

`x(s) = exp(-(2 K s)) • y(s)`.

The fixed point in `C(I,E)` can be computed by the usual iteration and error estimate;
undoing the weight gives the solution path.
-/

/-- Data for the normalized-time IVP `y' = F(y), y(0) = z` on `[0,1]`. -/
structure Data (E : Type) [NormedAddCommGroup E] where
  F : E → E
  z : E
  K : ℝ
  nonneg : 0 ≤ K
  lip : LipschitzWith (⟨K, nonneg⟩ : ℝ≥0) F

namespace Data

variable {E : Type} [NormedAddCommGroup E]

section
variable (p : Data E)

/-- Exponential weight. -/
def weight (s : ℝ) := Real.exp (2 * p.K * s)

lemma weight_pos (s : ℝ) : 0 < p.weight s := Real.exp_pos _

lemma weight_cont : Continuous p.weight :=
  (continuous_const.mul continuous_id').rexp

lemma integral_bound (t : ℝ) :
    (∫ s in (0 : ℝ)..t, p.K * p.weight s) ≤ p.weight t / 2 := by
  have d (s : ℝ) : HasDerivAt (fun u => p.weight u / 2) (p.K * p.weight s) s := by
    refine ((((hasDerivAt_id' s).const_mul (2 * p.K)).exp).div_const 2).congr_deriv ?_
    rw [mul_one, mul_div_assoc, mul_div_cancel_left₀ _ two_ne_zero]
    exact mul_comm _ _
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s)
    ((continuous_const.mul p.weight_cont).intervalIntegrable _ _)).trans_le
    (sub_le_self _ (half_pos (p.weight_pos _)).le)

end

variable [NormedSpace ℝ E]

section
variable (p : Data E)

/-- Velocity as function of weighted iterate, extended continuously off `[0,1]`. -/
def velocity (x : C(I, E)) (s : ℝ) :=
  p.F (p.weight s • x (projIcc 0 1 zero_le_one s))

lemma velocity_cont (x : C(I, E)) : Continuous (p.velocity x) :=
  p.lip.continuous.comp (p.weight_cont.smul (x.continuous.comp continuous_projIcc))

lemma velocity_bound (x y : C(I, E)) (s : ℝ) :
    ‖p.velocity x s - p.velocity y s‖ ≤ p.K * p.weight s * dist x y := by
  rw [← dist_eq_norm]
  refine (p.lip.dist_le_mul _ _).trans ?_
  rw [dist_smul₀, Real.norm_of_nonneg (p.weight_pos s).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _)
    (mul_nonneg p.nonneg (p.weight_pos s).le)

/-- Undo the weight, then take one step of Picard. -/
def update (x : C(I, E)) (s : ℝ) :=
  p.z + ∫ u in (0 : ℝ)..s, p.velocity x u

lemma update_bound (x y : C(I, E)) (s : ℝ) (hs : 0 ≤ s) :
    dist (p.update x s) (p.update y s) ≤ p.weight s / 2 * dist x y := by
  unfold update
  rw [dist_add_left, dist_eq_norm, ← intervalIntegral.integral_sub
    ((p.velocity_cont x).intervalIntegrable _ _) ((p.velocity_cont y).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le hs
    (Filter.Eventually.of_forall (fun u _ => p.velocity_bound x y u))
    (((continuous_const.mul p.weight_cont).mul continuous_const).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right (p.integral_bound s) dist_nonneg

end

variable [CompleteSpace E] (p : Data E)

lemma update_deriv (x : C(I, E)) (s : ℝ) :
    HasDerivAt (p.update x) (p.velocity x s) s :=
  ((p.velocity_cont x).integral_hasStrictDerivAt _ _).hasDerivAt.const_add _

/-- Picard step on weighted paths. -/
def step (x : C(I, E)) : C(I, E) :=
  ⟨fun s => (p.weight s)⁻¹ • p.update x s,
    ((p.weight_cont.inv₀ fun s => (p.weight_pos s).ne').smul
      (continuous_iff_continuousAt.mpr fun s => (p.update_deriv x s).continuousAt)).comp
      continuous_subtype_val⟩

lemma contracting : ContractingWith (1 / 2) p.step := by
  refine ⟨one_half_lt_one, LipschitzWith.of_dist_le_mul fun x y =>
    (ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr fun s => ?_⟩
  change dist ((p.weight s)⁻¹ • p.update x s) ((p.weight s)⁻¹ • p.update y s) ≤ _
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr (p.weight_pos s).le),
    inv_mul_le_iff₀ (p.weight_pos s)]
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← mul_assoc, mul_one_div]
  exact p.update_bound x y s s.2.1

/-- Weighted fixed point. -/
def fixed : C(I, E) := p.contracting.fixedPoint p.step

/-- The trajectory (derivative formula asserted only on `[0,1]`). -/
def path : ℝ → E := p.update p.fixed

lemma zero : p.path 0 = p.z := by
  unfold path update
  rw [intervalIntegral.integral_same, add_zero]

lemma deriv (s : ℝ) (hs : s ∈ I) : HasDerivAt p.path (p.F (p.path s)) s := by
  refine (p.update_deriv p.fixed s).congr_deriv (congrArg p.F ?_)
  have fix : p.step p.fixed = p.fixed := p.contracting.fixedPoint_isFixedPt
  rw [projIcc_of_mem _ hs, ← fix]
  exact smul_inv_smul₀ (p.weight_pos s).ne' _

lemma eq_of_solves (g : ℝ → E) (h0 : g 0 = p.z)
    (hg : ∀ s ∈ I, HasDerivAt g (p.F (g s)) s) :
    EqOn g p.path I :=
  ODE_solution_unique (v := fun _ => p.F) (fun _ => p.lip)
    (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => (p.deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (p.deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (h0.trans p.zero.symm)

end Data

namespace Data

variable {E : Type} [NormedAddCommGroup E] [Rep E]

/-! Encode just the data fields; solution is computable from them. The representation
semantics as usual is that we have to give a name of the solution when given a name of
the data. -/

def info (p : Data E) := (p.F, p.z, p.K)

instance : Rep (Data E) := Rep.via info

theorem presents_info : Presents (info (E := E)) :=
  Presents.via _

@[local effective] theorem comp_F : Comp 0 (F (E := E)) :=
  presents_info.comp.fst

@[local effective] theorem comp_z : Comp 0 (z (E := E)) :=
  presents_info.comp.snd.fst

@[local effective] theorem comp_K : Comp 0 (K (E := E)) :=
  presents_info.comp.snd.snd

@[local effective] theorem comp_weight : Comp 0 (weight (E := E)) := by
  unfold weight
  effective

@[local effective] theorem comp_clip :
    Comp 0 (projIcc (0 : ℝ) 1 zero_le_one) := by
  unfold projIcc
  effective

variable [NormedSpace ℝ E] [EffNormedSpace E]

@[local effective] theorem comp_velocity : Comp 0 (velocity (E := E)) := by
  unfold velocity
  effective

variable [CompleteSpace E]

@[local effective] theorem comp_update : Comp 0 (update (E := E)) := by
  apply Comp.curry
  apply Comp.curry
  let f (p : (Data E × C(I, E)) × ℝ) := p.1.1.velocity p.1.2
  have h := comp_primitive (f := f) (o := 0) (by unfold f; effective)
    Comp.prod_snd (fun p => velocity_cont _ _)
  change Comp 0 (fun p => p.1.1.z + ∫ s in (0 : ℝ)..p.2, f p s)
  effective

@[local effective] theorem comp_step : Comp 0 (step (E := E)) := by
  unfold step
  effective
  exact fun _ => (weight_pos _ _).ne'

@[local effective] theorem comp_fixed : Comp 0 (fixed (E := E)) := by
  let r : ℝ := ((1 / 2 : ℝ≥0) : ℝ)
  have hr0 : 0 ≤ r := NNReal.coe_nonneg _
  have hr1 : r < 1 := NNReal.coe_lt_one.mpr one_half_lt_one
  have hr : Comp 0 r := by
    unfold r
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    effective
    exact fun _ => two_ne_zero
  refine Comp.of_approx (s := fun p (n : ℕ) => p.step^[n] 0)
    (e := fun p n => dist 0 (p.step 0) * r ^ n / (1 - r)) (by effective) ?_ ?_ ?_
  · effective
    exact fun _ => sub_ne_zero.mpr hr1.ne'
  · intro p n
    rw [dist_comm]
    exact p.contracting.apriori_dist_iterate_fixedPoint_le 0 n
  · intro p ε hε
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (dist 0 (p.step 0))).div_const (1 - r)
    rw [mul_zero, zero_div] at h
    exact (h.eventually (gt_mem_nhds hε)).exists

theorem comp_path : Comp 0 (path (E := E)) := by
  unfold path
  effective

end Data

attribute [local effective] Data.comp_path

/-!
## Certifying survival

We work abstractly with a cutoff scheme. Each safe-region index `n` gives an open region
and corresponding Lipschitz equation data (`data`) agreeing there with the true equation,
rescaled to normalized time. The information we use (`info`) is just the region membership
test (semidecision) and the equation data, as functions of the inputs.

An index certifies survival if the solution path for its data stays in the safe region.
Conversely, any true surviving arc has compact range in the domain, so some region
contains it, and then the corresponding solution will agree throughout. Existence of
a certifying index is semidecidable by effective compactness over normalized time.
Any passing index gives the exact result, so we can use it for arbitrarily precise
approximation.
-/

/-- An increasing sequence of open safe regions, with corresponding global Lipschitz
cutoffs of the normalized equation. -/
structure Scheme (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  X : VF E
  safe : ℕ → Set E
  isOpen (n : ℕ) : IsOpen (safe n)
  mono : Monotone safe
  iUnion : ⋃ n, safe n = X.dom
  data : ℝ → E → ℕ → Data E
  init (t : ℝ) (z : E) (n : ℕ) : (data t z n).z = z
  agree (t : ℝ) (z : E) (n : ℕ) (x : E) (h : x ∈ safe n) :
    (data t z n).F x = t • X.vec x

namespace Scheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable [CompleteSpace E] (c : Scheme E) {t : ℝ} {z : E} {n : ℕ}

/-- Certify that the cutoff solution stays in the safe region. -/
def Cert (t : ℝ) (z : E) (n : ℕ) : Prop :=
  ∀ s : I, (c.data t z n).path s ∈ c.safe n

theorem certifies (h : c.Cert t z n) :
    z ∈ c.X.source t ∧ c.X.flow t z = (c.data t z n).path 1 := by
  refine c.X.flow_of_unit (f := (c.data t z n).path) ?_ ?_ ((c.data t z n).zero.trans (c.init ..))
  · rw [← c.iUnion]
    exact fun s hs => mem_iUnion.mpr ⟨n, h ⟨s, hs⟩⟩
  · intro s hs
    exact (((c.data t z n).deriv s hs).congr_deriv
      (c.agree t z n _ (h ⟨s, hs⟩))).hasDerivWithinAt

theorem exists_cert (ht : z ∈ c.X.source t) : ∃ n, c.Cert t z n := by
  let g (s : ℝ) := c.X.flow (s * t) z
  have ht' {s : ℝ} (h : s ∈ I) : s * t ∈ c.X.times z :=
    (c.X.ordConnected_times z).convex.smul_mem_of_zero_mem
      (c.X.uIcc_subset_times ht left_mem_uIcc) ht h
  have hd {s : ℝ} (h : s ∈ I) : HasDerivAt g (t • c.X.vec (g s)) s :=
    (c.X.hasDerivAt_flow (ht' h)).scomp (h := (· * t)) s
      (((hasDerivAt_id' s).mul_const t).congr_deriv (one_mul _))
  have hc : IsCompact (g '' I) :=
    isCompact_Icc.image_of_continuousOn fun _ h => (hd h).continuousAt.continuousWithinAt
  have hcov : g '' I ⊆ ⋃ n, c.safe n := by
    rw [c.iUnion]
    rintro _ ⟨_, h, rfl⟩
    exact c.X.flow_mem (ht' h)
  obtain ⟨n, hn⟩ := hc.elim_directed_cover c.safe c.isOpen hcov c.mono.directed_le
  have he : EqOn g (c.data t z n).path I := by
    apply Data.eq_of_solves
    · unfold g
      rw [zero_mul, VF.flow_zero, c.init]
    · exact fun s h => (hd h).congr_deriv (c.agree _ _ n _ (hn ⟨s, h, rfl⟩)).symm
  refine ⟨n, fun s => ?_⟩
  rw [← he s.2]
  exact hn ⟨_, s.2, rfl⟩

end

variable [Rep E]

def info (c : Scheme E) := (c.safe, c.data)

instance : Rep (Scheme E) := Rep.via info

theorem presents_info : Presents (info (E := E)) :=
  Presents.via _

@[local effective] theorem comp_safe : Comp 0 (safe (E := E)) :=
  presents_info.comp.fst

@[local effective] theorem comp_data : Comp 0 (data (E := E)) :=
  presents_info.comp.snd

variable [CompleteSpace E] [EffNormedSpace E]

@[local effective] theorem comp_cert : Comp 0 (Cert (E := E)) := by
  unfold Cert
  effective

variable {α : Type} [Rep α] {o : Oracle} {c : α → Scheme E}

theorem comp_source (hc : Comp o c) : Comp o (fun x => (c x).X.source) := by
  have eq (c : Scheme E) : c.X.source = fun t => {z | ∃ n, c.Cert t z n} := by
    ext t z
    exact ⟨c.exists_cert, fun ⟨_, h⟩ => (c.certifies h).1⟩
  simp only [eq]
  effective

theorem comp_flow {t : α → ℝ} {z : α → E} (hc : Comp o c) (ht : Comp o t) (hz : Comp o z)
    (hs : ∀ x, z x ∈ (c x).X.source (t x)) :
    Comp o (fun x => (c x).X.flow (t x) (z x)) := by
  refine EffMetric.approx (s := {p : α × ℚ × ℕ |
    0 < p.2.1 ∧ (c p.1).Cert (t p.1) (z p.1) p.2.2})
    (g := fun p => ((c p.val.1).data (t p.val.1) (z p.val.1) p.val.2.2).path 1)
    (by effective) (by effective) ?_ ?_
  · intro x q hq
    obtain ⟨n, hn⟩ := (c x).exists_cert (hs x)
    exact ⟨n, hq, hn⟩
  · intro p
    rw [((c p.val.1).certifies p.2.2).2, dist_self]
    exact (Rat.cast_pos.mpr p.2.1).le

end Scheme

/-! ## Newtonian cutoff -/

def threshold (n : ℕ) : ℝ≥0 :=
  ⟨1 / ((n : ℝ) + 1), by positivity⟩

theorem threshold_pos (n : ℕ) : 0 < (threshold n : ℝ) := by
  change 0 < 1 / ((n : ℝ) + 1)
  positivity

variable {ι : Type} {d : ℕ}

/-- Safe region: all pair distances exceed the threshold. -/
def safe (n : ℕ) : Set (Phase ι d) :=
  {x | ∀ i j, i = j ∨ (threshold n : ℝ) < ‖x.1 j - x.1 i‖}

theorem mono_safe : Monotone (@safe ι d) :=
  fun _ _ h _ hx i j => (hx i j).imp_right (lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl)))

section
variable [Fintype ι]

theorem open_safe (n : ℕ) : IsOpen (@safe ι d n) := by
  have hc (i : ι) : Continuous (fun x : Phase ι d => x.1 i) :=
    (continuous_apply i).comp continuous_fst
  simp only [safe, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_const.union (isOpen_lt continuous_const ((hc j).sub (hc i)).norm)

theorem iUnion_safe : (⋃ n, @safe ι d n) = ordinary := by
  ext x
  change x ∈ _ ↔ x.1 ∈ regularConfig
  rw [mem_iUnion, mem_regularConfig]
  constructor
  · rintro ⟨n, hn⟩ i j h
    exact sub_ne_zero.mp (norm_pos_iff.mp
      ((threshold_pos n).trans ((hn j i).resolve_left h.symm)))
  · intro hx
    suffices ∀ᶠ n in atTop, ∀ i j, i = j ∨ (threshold n : ℝ) < ‖x.1 j - x.1 i‖ from this.exists
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ => .inl h
    · have hp := norm_pos_iff.mpr (sub_ne_zero.mpr (hx (Ne.symm h)))
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hp)).mono fun _ hn => .inr hn

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One step: divide by the truncated distance to the origin while preserving Lipschitzness. -/
lemma div_step {δ L : ℝ≥0} (hδ : 0 < δ) {f : E → E} (hf : LipschitzWith L f)
    (hz : f 0 = 0) :
    LipschitzWith ((L + L) / δ) (fun x => (max ‖x‖ (δ : ℝ))⁻¹ • f x) := by
  let r (x : E) := max ‖x‖ (δ : ℝ)
  have lr : LipschitzWith 1 r := lipschitzWith_one_norm.max_const _
  have hr (x) : 0 < r x := (show (0 : ℝ) < δ from hδ).trans_le (le_max_right _ _)
  let g (x : E) := (r x)⁻¹ • f x
  have rg (x) : r x • g x = f x := smul_inv_smul₀ (hr x).ne' _
  have bg (x) : ‖g x‖ ≤ L := by
    have d := hf.dist_le_mul x 0
    rw [← rg x, hz, dist_zero_right, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (hr x).le] at d
    apply le_of_mul_le_mul_left _ (hr x)
    rw [mul_comm _ (L : ℝ)]
    exact d.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (g x) (g y) ≤ _
  rw [NNReal.coe_div, NNReal.coe_add, div_mul_eq_mul_div, le_div_iff₀' (show (0 : ℝ) < δ from hδ)]
  calc
    _ ≤ ‖r x‖ * dist (g x) (g y) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_abs_self _)) dist_nonneg
    _ = dist (r x • g x) (r x • g y) := (dist_smul₀ ..).symm
    _ ≤ _ := by
      rw [rg, add_mul]
      refine (dist_triangle _ (f y) _).trans (add_le_add (hf.dist_le_mul _ _) ?_)
      rw [dist_comm, ← rg, dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm,
        mul_comm (L : ℝ)]
      have d := lr.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at d
      exact mul_le_mul d (bg y) (norm_nonneg _) dist_nonneg

/-- Lipschitz constant for the regularized pair force kernel. -/
def forceLip (δ : ℝ≥0) : ℝ≥0 :=
  let step L := (L + L) / δ
  step (step (step 1))

lemma lip_force {δ : ℝ≥0} (hδ : 0 < δ) :
    LipschitzWith (forceLip δ)
      (fun x : E => ((max ‖x‖ (δ : ℝ))⁻¹ ^ 3) • x) := by
  simp only [pow_succ, pow_zero, mul_smul, one_smul]
  exact div_step hδ (div_step hδ (div_step (E := E) hδ LipschitzWith.id rfl) (smul_zero _))
    (by simp only [smul_zero])

end

def kernel (n : ℕ) (x : V d) : V d :=
  ((max ‖x‖ (threshold n : ℝ))⁻¹ ^ 3) • x

variable [Fintype ι]

/-- Acceleration cutoff. -/
def accel (n : ℕ) (m : Mass ι) (q : Config ι d) : Config ι d :=
  fun i => ∑ j, m j • kernel n (q j - q i)

theorem accel_eq {n : ℕ} (m : Mass ι) {x : Phase ι d} (h : x ∈ safe n) :
    accel n m x.1 = m.accel x.1 := by
  funext i
  unfold accel Mass.accel
  refine Finset.sum_congr rfl fun j _ => congrArg (fun v => m j • v) ?_
  unfold kernel grav
  rcases h i j with e | e
  · rw [e, sub_self, smul_zero, smul_zero]
  · rw [max_eq_left e.le, inv_pow]

def accelLip (n : ℕ) (m : Mass ι) : ℝ≥0 :=
  ∑ j, ‖m j‖₊ * (forceLip (threshold n) * (1 + 1))

theorem lip_sum {A B : Type} [PseudoMetricSpace A] [NormedAddCommGroup B]
    {L : ι → ℝ≥0} {f : ι → A → B} (hf : ∀ i, LipschitzWith (L i) (f i)) :
    LipschitzWith (∑ i, L i) (fun x => ∑ i, f i x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => (dist_sum_sum_le ..).trans ?_
  rw [NNReal.coe_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (hf i).dist_le_mul x y

theorem lip_accel (n : ℕ) (m : Mass ι) :
    LipschitzWith (accelLip n m) (accel (d := d) n m) := by
  have hk : LipschitzWith (forceLip (threshold n)) (kernel (d := d) n) :=
    lip_force (threshold_pos n)
  have he (i : ι) : LipschitzWith 1 (fun q : Config ι d => q i) :=
    LipschitzWith.eval i
  have hi (i : ι) : LipschitzWith (accelLip n m) (fun q : Config ι d => accel n m q i) :=
    lip_sum (L := fun j => ‖m j‖₊ * (forceLip (threshold n) * (1 + 1)))
      (f := fun j (q : Config ι d) => m j • kernel n (q j - q i)) fun j =>
      (lipschitzWith_smul (β := V d) (m j)).comp (hk.comp ((he j).sub (he i)))
  exact fun x y => edist_pi_le_iff.mpr fun i => hi i x y

def rhs (m : Mass ι) (t : ℝ) (n : ℕ) (x : Phase ι d) : Phase ι d :=
  t • (x.2, accel n m x.1)

def rhsLip (m : Mass ι) (t : ℝ) (n : ℕ) : ℝ≥0 :=
  ‖t‖₊ * max 1 (accelLip n m)

theorem lip_rhs (m : Mass ι) (t : ℝ) (n : ℕ) :
    LipschitzWith (rhsLip m t n) (rhs (d := d) m t n) := by
  have ha : LipschitzWith (accelLip n m) (fun x : Phase ι d => accel n m x.1) := by
    rw [← mul_one (accelLip n m)]
    exact (lip_accel (d := d) n m).comp (LipschitzWith.prod_fst (β := Config ι d))
  exact (lipschitzWith_smul (β := Phase ι d) t).comp
    (LipschitzWith.prod_snd.prodMk ha)

def data (m : Mass ι) (t : ℝ) (z : Phase ι d) (n : ℕ) : Data (Phase ι d) where
  F := rhs m t n
  z := z
  K := rhsLip m t n
  nonneg := NNReal.coe_nonneg _
  lip := lip_rhs m t n

def scheme (m : Mass ι) : Scheme (Phase ι d) where
  X := m.vf d
  safe := safe
  isOpen := open_safe
  mono := mono_safe
  iUnion := iUnion_safe
  data := data m
  init _ _ _ := rfl
  agree _ _ _ _ h := by
    change _ • (_, accel _ _ _) = _ • (_, m.accel _)
    rw [accel_eq m h]

variable {α : Type} [Rep α] {n : α → ℕ}

@[local effective] theorem comp_threshold (hn : Comp 0 n) :
    Comp 0 (fun x => (threshold (n x) : ℝ)) := by
  change Comp 0 (fun x => 1 / ((n x : ℝ) + 1))
  effective
  intro; positivity

@[local effective] theorem comp_forceLip (hn : Comp 0 n) :
    Comp 0 (fun x => (forceLip (threshold (n x)) : ℝ)) := by
  simp only [forceLip, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
  effective <;> exact fun _ => (threshold_pos _).ne'

@[local effective] theorem comp_kernel : Comp 0 (@kernel d) := by
  unfold kernel
  effective
  exact fun _ => ((threshold_pos _).trans_le (le_max_right ..)).ne'

variable [Rep ι] [Disc ι]

@[local effective] theorem comp_safe : Comp 0 (@safe ι d) := by
  unfold safe
  effective

@[local effective] theorem comp_accel_cutoff : Comp 0 (accel (ι := ι) (d := d)) := by
  unfold accel
  effective

@[local effective] theorem comp_rhs : Comp 0 (rhs (ι := ι) (d := d)) := by
  unfold rhs
  effective

@[local effective] theorem comp_rhsLip {m : α → Mass ι} {t : α → ℝ}
    (hm : Comp 0 m) (ht : Comp 0 t) (hn : Comp 0 n) :
    Comp 0 (fun x => (rhsLip (m x) (t x) (n x) : ℝ)) := by
  simp only [rhsLip, accelLip, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add,
    NNReal.coe_one, NNReal.coe_max, coe_nnnorm]
  effective

@[local effective] theorem comp_data : Comp 0 (data (ι := ι) (d := d)) := by
  apply Comp.curry
  apply Comp.curry
  apply Comp.curry
  apply Data.presents_info.pull
  simp only [Data.info, data]
  effective

@[local effective] theorem comp_scheme : Comp 0 (scheme (ι := ι) (d := d)) := by
  apply Scheme.presents_info.pull
  simp only [Scheme.info, scheme]
  effective

end EffectiveFlow

public section

open scoped ENNReal RealInnerProductSpace

/-! ## Flow API -/

variable {ι α : Type} [Fintype ι] [Rep ι] [Disc ι] [Rep α] {d : ℕ} {o : Oracle}
  {m : α → Mass ι} {z : α → Phase ι d}

@[effective] theorem comp_side_time (s : Side) : Comp o s.time := by
  cases s
  · exact Comp.id
  · exact EffReal.comp_neg

namespace Mechanics

section
open EffectiveFlow

@[effective] theorem comp_source (hm : Comp o m) :
    Comp o (fun x => ((m x).vf d).source) :=
  Scheme.comp_source ((comp_scheme (d := d)).lift.comp hm)

@[effective] theorem comp_flow {t : α → ℝ}
    (hm : Comp o m) (ht : Comp o t) (hz : Comp o z)
    (hs : ∀ x, z x ∈ ((m x).vf d).source (t x)) :
    Comp o (fun x => ((m x).vf d).flow (t x) (z x)) :=
  Scheme.comp_flow (comp_scheme.lift.comp hm) ht hz hs

end

@[effective] theorem comp_times (hm : Comp o m) :
    Comp o (fun x => ((m x).vf d).times) := by
  change Comp o (fun x z t => z ∈ ((m x).vf d).source t)
  effective

@[effective] theorem comp_domain (hm : Comp o m) :
    Comp o (fun x => ((m x).vf d).domain) := by
  unfold VF.domain
  effective

@[effective low] theorem lower_life (s : Side) (hm : Comp o m) (hz : Comp o z) :
    Comp o (fun x => lower (((m x).vf d).life s (z x))) := by
  change Comp o (fun x q => lower (((m x).vf d).life s (z x)) q)
  simp only [ennreal_lower, VF.life_eq, lt_iSup_iff]
  effective

@[effective low] theorem lower_Tplus (hm : Comp o m) (hz : Comp o z) :
    Comp o (fun x => lower (((m x).vf d).Tplus (z x))) :=
  lower_life _ hm hz

@[effective low] theorem lower_Tminus (hm : Comp o m) (hz : Comp o z) :
    Comp o (fun x => lower (((m x).vf d).Tminus (z x))) :=
  lower_life _ hm hz

/-! ## Expressions in phase variables -/

@[effective] theorem comp_pos : Comp o (@Mass.Pos ι) := by
  unfold Mass.Pos
  effective

@[effective] theorem comp_total (hm : Comp o m) : Comp o (fun x => (m x).total) := by
  unfold Mass.total Mass.weight
  effective

@[effective] theorem comp_regularConfig : Comp o (@regularConfig ι d) := by
  rw [show @regularConfig ι d =
    {q | ∀ i j, i = j ∨ 0 < dist (q i) (q j)} by
      ext q
      simp only [mem_regularConfig, Set.mem_ofPred, dist_pos, or_iff_not_imp_left]]
  effective

@[effective] theorem comp_ordinary : Comp o (@ordinary ι d) := by
  unfold ordinary
  effective

@[effective] theorem comp_dom (m : α → Mass ι) :
    Comp o (fun x => ((m x).vf d).dom) :=
  comp_ordinary.const

omit [Fintype ι] [Disc ι] in
@[effective] theorem comp_galilean : Comp o (@galilean ι d) := by
  unfold galilean
  effective

@[effective] theorem comp_reversePhase : Comp o (⇑(@reversePhase ι d)) := by
  change Comp o (fun z : Phase ι d => (z.1, -z.2))
  effective

@[effective] theorem comp_cm (hm : Comp o m) (ht : ∀ x, (m x).total ≠ 0) :
    Comp o (fun x => ⇑((m x).cm (d := d))) := by
  change Comp o (fun x q => (m x).cm (d := d) q)
  simp only [Mass.cm_apply]
  effective
  exact fun _ => ht _

@[effective] theorem comp_central (hm : Comp o m) (ht : ∀ x, (m x).total ≠ 0) :
    Comp o (fun x => ⇑((m x).central (d := d))) := by
  change Comp o (fun x (q : Config ι d) i => q i - (m x).cm q)
  effective
  exact fun _ => ht _

@[effective] theorem comp_centralPhase (hm : Comp o m) (ht : ∀ x, (m x).total ≠ 0) :
    Comp o (fun x => ⇑((m x).centralPhase (d := d))) := by
  change Comp o (fun x (w : Phase ι d) => ((m x).central w.1, (m x).central w.2))
  effective
  exact fun _ => ht _

@[effective] theorem comp_com (hm : Comp o m) (ht : ∀ x, (m x).total ≠ 0) :
    Comp o (fun x => ⇑((m x).com (d := d))) := by
  change Comp o (fun x w => (m x).com (d := d) w)
  simp only [Mass.com_apply]
  effective
  exact fun _ => ht _

@[effective] theorem comp_bivPair : Comp o (@bivPair d) :=
  Comp.of_finite _

@[effective] theorem comp_wedge {u : α → V d} (hu : Comp o u) :
    Comp o (fun x => ⇑(wedge (u x))) := by
  let det (x y z w : ℝ) := x * w - y * z
  have hc : Comp o det := by
    unfold det
    effective
  have h : ∀ u v : V d, wedge u v =
      WithLp.toLp 2 (fun k => det (u (bivPair k).1) (u (bivPair k).2)
        (v (bivPair k).1) (v (bivPair k).2)) := by
    intros
    ext k
    exact wedge_apply _ _ _
  change Comp o (fun x v => wedge (u x) v)
  simp only [h]
  effective

@[effective] theorem comp_J (hm : Comp o m) :
    Comp o (fun x => (m x).J (d := d)) := by
  change Comp o (fun x w => (m x).J (d := d) w)
  simp only [Mass.J_apply]
  effective

variable {q : α → Config ι d}

@[effective] theorem comp_inner : Comp o (inner ℝ : V d → V d → ℝ) := by
  change Comp o (fun x y : V d => ⟪x, y⟫)
  simp only [PiLp.inner_apply, Real.inner_apply]
  effective

@[effective] theorem comp_pairing (hm : Comp o m) (hq : Comp o q) :
    Comp o (fun x => ⇑((m x).pairing (q x))) := by
  change Comp o (fun x v => (m x).pairing (q x) v)
  simp only [Mass.pairing_apply]
  effective

@[effective] theorem comp_inertia (hm : Comp o m) :
    Comp o (fun x => (m x).inertia (d := d)) := by
  unfold Mass.inertia
  effective

@[effective] theorem comp_K (hm : Comp o m) :
    Comp o (fun x => (m x).K (d := d)) := by
  unfold Mass.K
  effective
  exact fun _ => two_ne_zero

@[effective] theorem comp_radius (hm : Comp o m) :
    Comp o (fun x => (m x).radius (d := d)) := by
  unfold Mass.radius
  effective

@[effective] theorem comp_radSpeed (hm : Comp o m) (hz : Comp o z)
    (hr : ∀ x, (m x).radius (z x).1 ≠ 0) :
    Comp o (fun x => (m x).radSpeed (z x)) := by
  unfold Mass.radSpeed
  effective
  exact hr

@[effective] theorem comp_U (hm : Comp o m) (hq : Comp o q)
    (hr : ∀ x, q x ∈ regularConfig) :
    Comp o (fun x => (m x).U (q x)) := by
  classical
  have h (m : Mass ι) (q : Config ι d) : m.U q =
      (∑ i, ∑ j, if _ : i = j then 0 else m i * m j / ‖q i - q j‖) / 2 := by
    unfold Mass.U
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split
    · next e => rw [e, sub_self, norm_zero, div_zero]
    · rfl
  simp only [h]
  effective
  · rintro ⟨⟨⟨x, i⟩, j⟩, hij⟩
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mem_regularConfig.mp (hr x) hij))
  · exact fun _ => two_ne_zero

@[effective] theorem comp_H (hm : Comp o m) (hz : Comp o z)
    (hr : ∀ x, z x ∈ ordinary) :
    Comp o (fun x => (m x).H (z x)) := by
  unfold Mass.H
  effective
  exact hr

attribute [local effective] EffectiveFlow.comp_safe EffectiveFlow.comp_accel_cutoff in
@[effective] theorem comp_accel (hm : Comp o m) (hq : Comp o q)
    (hr : ∀ x, q x ∈ regularConfig) :
    Comp o (fun x => (m x).accel (q x)) := by
  -- At each ordinary configuration some cutoff works.
  apply Comp.glue (fun x n => (q x, 0) ∈ EffectiveFlow.safe n) (by effective)
  · intro x
    rw [← mem_iUnion, EffectiveFlow.iUnion_safe]
    exact hr x
  · refine Comp.congr (f := fun p => EffectiveFlow.accel p.val.2 (m p.val.1) (q p.val.1))
      (by effective) ?_
    intro p
    exact EffectiveFlow.accel_eq _ (x := (q p.val.1, 0)) p.2

@[effective] theorem comp_diameter : Comp o (@diameter ι d) := by
  have h (q : Config ι d) : diameter q = ‖fun p : ι × ι => q p.1 - q p.2‖ := by
    apply le_antisymm
    · exact diameter_le q (norm_nonneg _) fun i j =>
        norm_le_pi_norm (fun p : ι × ι => q p.1 - q p.2) (i, j)
    · exact (pi_norm_le_iff_of_nonneg (diameter_nonneg q)).mpr fun p => le_diameter q p.1 p.2
  rw [funext h]
  effective

end Mechanics

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
