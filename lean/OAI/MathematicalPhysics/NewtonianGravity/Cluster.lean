module

public import OAI.MathematicalPhysics.NewtonianGravity.NBodyDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Mass.Center
import OAI.MathematicalPhysics.NewtonianGravity.Geometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Cluster calculus

Elementary cluster estimates and identities for the Newtonian problem in Paper I:
* Cluster variables
* Sites and pair interactions
* Cluster algebra
* Cluster potential and force
* Internal dynamics
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open Finset

/-!
## Cluster variables

Clusters are finite subsets of the labelling set. Masses are typically taken positive.
A cluster's internal variables such as angular momentum are centered at the cluster's own
center of mass, even when that cluster is the whole system.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {ι : Type} {d : ℕ}

/-- Diameter within cluster `s`. -/
def cDiam (s : Finset ι) (q : Config ι d) : ℝ := Metric.diam (q '' s)

namespace Mass

variable (m : Mass ι)

/-- Coordinates relative to cluster center (also defined outside the cluster). -/
def rel (s : Finset ι) : Config ι d →L[ℝ] Config ι d :=
  1 - ContinuousLinearMap.pi (fun _ => m.center s)

/-- Keep only the masses in `s`, i.e., set the other masses to zero. -/
def inMass (s : Finset ι) : Mass ι := (s : Set ι).indicator m

variable [Fintype ι]

/-- Internal moment of inertia. -/
def cI (s : Finset ι) (q : Config ι d) : ℝ :=
  (m.inMass s).inertia (m.rel s q)

/-- Internal angular momentum. -/
def cJ (s : Finset ι) (z : Phase ι d) : Biv d :=
  (m.inMass s).J (m.rel s z.1, m.rel s z.2)

/-- Internal kinetic energy. -/
def cK (s : Finset ι) (v : Config ι d) : ℝ :=
  m.cI s v / 2

/-- Internal force potential. -/
def cU (s : Finset ι) (q : Config ι d) : ℝ :=
  (m.inMass s).U q

/-- Internal energy. -/
def cH (s : Finset ι) (z : Phase ι d) : ℝ :=
  m.cK s z.2 - m.cU s z.1

/-- Acceleration due to forces from outside `s`. -/
def extAccel (s : Finset ι) (q : Config ι d) : Config ι d :=
  m.accel q - (m.inMass s).accel q

end Mass

end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Sites and pair interactions

An indexed family of clusters can be regarded as a new system of sites (cluster centers).
`cForce` and `crossU` are respectively the total inter-cluster force and potential, not
point-site approximations.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

variable {ι κ : Type} (m : Mass ι) {d : ℕ}

def lump (c : κ → Finset ι) : Mass κ := fun a => m.weight (c a)

def sites (c : κ → Finset ι) : Config ι d →L[ℝ] Config κ d :=
  ContinuousLinearMap.pi fun a => m.center (c a)

/-- Cross potential from pairs in `s × t`. -/
def crossU (s t : Finset ι) (q : Config ι d) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, m i * m j / ‖q i - q j‖

/-- Force on `s` from `t`. -/
def cForce (s t : Finset ι) (q : Config ι d) : V d :=
  ∑ i ∈ s, ∑ j ∈ t, (m i * m j) • grav (q j - q i)

/-- Half-rate of internal moment. -/
def cVir [Fintype ι] (s : Finset ι) (z : Phase ι d) : ℝ :=
  (m.inMass s).pairing (m.rel s z.1) (m.rel s z.2)

/-- External torque about the cluster center. -/
def torque [Fintype ι] (s : Finset ι) (q : Config ι d) : Biv d :=
  ∑ i ∈ s, m i • wedge (m.rel s q i) (m.extAccel s q i)

/-- Rate of external work relative to the cluster center. -/
def work [Fintype ι] (s : Finset ι) (z : Phase ι d) : ℝ :=
  ∑ i ∈ s, m i * ⟪m.rel s z.2 i, m.extAccel s z.1 i⟫

end OAI.MathematicalPhysics.NewtonianGravity.Mass

/-!
## Cluster algebra

We give decomposition identities for arbitrary finite clusters, disjoint unions, and
partitions, starting with diameter/center estimates and the covariance identity. We
prove general bilinear sum identities then specialize to moment of inertia/kinetic energy
and angular momentum. In particular:

* `cI_union`, `cJ_union`: split into the two internal terms and the reduced-mass relative
  term.
* `cI_biUnion`, `cJ_biUnion`: split into all the internal terms and the 'site system' term
  on cluster centers.

All valid even for empty clusters.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {ι κ : Type} {d : ℕ} {s t : Finset ι} {i j : ι}

section Diameter

variable (q : Config ι d)

lemma cDiam_nonneg (s : Finset ι) : 0 ≤ cDiam s q := Metric.diam_nonneg

lemma cDiam_eq (s : Finset ι) : cDiam s q = diameter (fun i : ↥s => q i) :=
  congrArg Metric.diam (Set.range_domRestrict q (s : Set ι)).symm

lemma norm_sub_le_cDiam (hi : i ∈ s) (hj : j ∈ s) : ‖q i - q j‖ ≤ cDiam s q := by
  rw [cDiam_eq]
  exact le_diameter (fun i : ↥s => q i) ⟨i, hi⟩ ⟨j, hj⟩

lemma exists_eq_cDiam (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j ∈ s, ‖q i - q j‖ = cDiam s q := by
  have : Nonempty ↥s := hs.to_subtype
  obtain ⟨i, j, h⟩ := exists_diameter (fun i : ↥s => q i)
  rw [cDiam_eq]
  exact ⟨i, i.2, j, j.2, h.symm⟩

lemma cDiam_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, ∀ j ∈ s, ‖q i - q j‖ ≤ r) :
    cDiam s q ≤ r := by
  rw [cDiam_eq]
  exact diameter_le _ hr fun i j => h i i.2 j j.2

lemma cDiam_mono (h : s ⊆ t) : cDiam s q ≤ cDiam t q :=
  cDiam_le q (cDiam_nonneg ..) fun _ hi _ hj => norm_sub_le_cDiam q (h hi) (h hj)

@[simp] lemma cDiam_univ [Fintype ι] : cDiam univ q = diameter q := by
  rw [cDiam, coe_univ, Set.image_univ, diameter]

@[simp] lemma cDiam_singleton (i : ι) : cDiam {i} q = 0 := by
  rw [cDiam, coe_singleton, Set.image_singleton, Metric.diam_singleton]

lemma cDiam_pair [DecidableEq ι] (i j : ι) : cDiam {i, j} q = ‖q i - q j‖ := by
  rw [cDiam, coe_insert, coe_singleton, Set.image_pair, Metric.diam_pair, dist_eq_norm]

lemma continuous_cDiam (s : Finset ι) : Continuous (cDiam (d := d) s) := by
  rw [show cDiam (d := d) s = _ from funext (fun q => cDiam_eq q s)]
  exact continuous_diameter.comp (continuous_pi fun _ => continuous_apply _)

end Diameter

namespace Mass

variable (m : Mass ι)

lemma sites_apply (c : κ → Finset ι) (q : Config ι d) (a : κ) :
    m.sites c q a = m.center (c a) q := rfl

lemma rel_apply (s : Finset ι) (q : Config ι d) (i : ι) :
    m.rel s q i = q i - m.center s q := rfl

lemma weight_biUnion [DecidableEq ι] {c : κ → Finset ι} {u : Finset κ}
    (h : (u : Set κ).PairwiseDisjoint c) :
    m.weight (u.biUnion c) = (m.lump c).weight u := sum_biUnion h

namespace Pos

variable {m} (hm : m.Pos)
include hm

lemma lump {c : κ → Finset ι} (hc : ∀ a, (c a).Nonempty) : (m.lump c).Pos :=
  fun a => hm.weight_pos (hc a)

lemma center_mem_convex (hs : s.Nonempty) {q : Config ι d}
    {C : Set (V d)} (hc : Convex ℝ C) (h : ∀ i ∈ s, q i ∈ C) : m.center s q ∈ C := by
  rw [center_apply]
  exact hc.centerMass_mem (fun i _ => (hm i).le) (hm.weight_pos hs) h

lemma inner_center_le (hs : s.Nonempty) {q : Config ι d}
    {v : V d} {r : ℝ} (h : ∀ i ∈ s, ⟪v, q i⟫ ≤ r) : ⟪v, m.center s q⟫ ≤ r :=
  hm.center_mem_convex hs (convex_halfSpace_le (innerSL ℝ v).isLinear r) h

lemma norm_rel_le (hi : i ∈ s) (q : Config ι d) : ‖m.rel s q i‖ ≤ cDiam s q := by
  rw [rel_apply]
  exact hm.norm_sub_center_le ⟨_, hi⟩ fun j hj => norm_sub_le_cDiam q hi hj

lemma smul_center_union [DecidableEq ι] (h : Disjoint s t) (q : Config ι d) :
    m.weight (s ∪ t) • m.center (s ∪ t) q =
      m.weight s • m.center s q + m.weight t • m.center t q := by
  rw [hm.smul_center, hm.smul_center, hm.smul_center, sum_union h]

lemma center_biUnion [DecidableEq ι] {c : κ → Finset ι} {u : Finset κ}
    (h : (u : Set κ).PairwiseDisjoint c) (q : Config ι d) :
    m.center (u.biUnion c) q = (m.lump c).center u (m.sites c q) := by
  rw [center_apply, center_apply, weight_biUnion m h, sum_biUnion h]
  exact congrArg _ (sum_congr rfl fun a _ => (hm.smul_center (c a) q).symm)

end Pos

lemma inMass_of_mem (hi : i ∈ s) : m.inMass s i = m i := Set.indicator_of_mem hi m

lemma inMass_of_notMem (hi : i ∉ s) : m.inMass s i = 0 := Set.indicator_of_notMem hi m

variable [Fintype ι]

@[simp] lemma inMass_univ : m.inMass univ = m := funext fun i => m.inMass_of_mem (mem_univ i)

lemma sum_inMass {E : Type*} [AddCommMonoid E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i, f i 0 = 0) :
    ∑ i, f i (m.inMass s i) = ∑ i ∈ s, f i (m i) := by
  classical
  symm
  refine sum_subset_zero_on_sdiff (subset_univ _) (fun i hi => ?_) (fun i hi => ?_)
  · rw [inMass_of_notMem m (mem_sdiff.mp hi).2, hf]
  · rw [inMass_of_mem m hi]

lemma sum_inMass_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (f : ι → E) :
    ∑ i, m.inMass s i • f i = ∑ i ∈ s, m i • f i :=
  m.sum_inMass s (fun i r => r • f i) (fun _ => zero_smul _ _)

lemma inMass_total (s : Finset ι) : (m.inMass s).total = m.weight s :=
  m.sum_inMass s (fun _ r => r) (fun _ => rfl)

lemma inMass_cm (s : Finset ι) :
    (m.inMass s).cm (d := d) = m.center s := by
  refine ContinuousLinearMap.ext fun q => ?_
  rw [cm_apply, center_apply, inMass_total, sum_inMass_smul]

lemma rel_univ : m.rel (d := d) univ = m.central := rfl

lemma inMass_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : V d →L[ℝ] V d →L[ℝ] E) (s : Finset ι) (x y : Config ι d) :
    (m.inMass s).form B x y = ∑ i ∈ s, m i • B (x i) (y i) := by
  rw [form_apply, sum_inMass_smul]

lemma cI_eq (s : Finset ι) (q : Config ι d) :
    m.cI s q = ∑ i ∈ s, m i * ‖m.rel s q i‖ ^ 2 := by
  rw [cI, inertia_apply]
  exact m.sum_inMass_smul s (fun i => ‖m.rel s q i‖ ^ 2)

lemma cVir_eq (s : Finset ι) (z : Phase ι d) :
    m.cVir s z = ∑ i ∈ s, m i * ⟪m.rel s z.1 i, m.rel s z.2 i⟫ :=
  m.inMass_form (innerSL ℝ) s _ _

lemma cJ_eq (s : Finset ι) (z : Phase ι d) :
    m.cJ s z = ∑ i ∈ s, m i • wedge (m.rel s z.1 i) (m.rel s z.2 i) :=
  m.inMass_form wedge s _ _

lemma cI_univ (q : Config ι d) : m.cI univ q = m.inertia (m.central q) := by
  rw [cI, inMass_univ, rel_univ]

lemma cK_univ (q : Config ι d) : m.cK univ q = m.K (m.central q) := by
  rw [cK, cI_univ, K]

lemma cJ_univ (z : Phase ι d) : m.cJ univ z = m.J (m.centralPhase z) := by
  rw [cJ, inMass_univ, rel_univ, centralPhase_apply]

namespace Pos

variable {m} (hm : m.Pos)
include hm

lemma cI_nonneg (s : Finset ι) (q : Config ι d) : 0 ≤ m.cI s q := by
  rw [cI_eq]
  exact sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)

lemma cI_singleton (i : ι) (q : Config ι d) : m.cI {i} q = 0 := by
  rw [cI_eq, sum_singleton, rel_apply, hm.center_singleton,
    sub_self, norm_zero, sq, zero_mul, mul_zero]

lemma cJ_singleton (i : ι) (z : Phase ι d) : m.cJ {i} z = 0 := by
  rw [cJ_eq, sum_singleton]
  rw [rel_apply m _ z.2, hm.center_singleton, sub_self, map_zero, smul_zero]

lemma mul_sq_le_cI (hi : i ∈ s) (q : Config ι d) :
    m i * ‖m.rel s q i‖ ^ 2 ≤ m.cI s q := by
  rw [cI_eq]
  exact single_le_sum (fun j _ => mul_nonneg (hm j).le (sq_nonneg ‖m.rel s q j‖)) hi

lemma cI_le (s : Finset ι) (q : Config ι d) :
    m.cI s q ≤ m.weight s * cDiam s q ^ 2 := by
  rw [cI_eq, weight, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hm.norm_rel_le hi q) _) (hm i).le

omit [Fintype ι] in
lemma sq_norm_weighted_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E} {a b : ι → ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ a i * b i) :
    ‖∑ i ∈ s, m i • f i‖ ^ 2 ≤ (∑ i ∈ s, m i * a i ^ 2) * ∑ i ∈ s, m i * b i ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
    (fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) (fun i hi => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hm i).le, mul_mul_mul_comm (m i) _ (m i),
    ← sq, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (hm i).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (h i hi) (hm i).le) _

lemma cVir_sq_le (s : Finset ι) (z : Phase ι d) :
    m.cVir s z ^ 2 ≤ m.cI s z.1 * m.cI s z.2 := by
  rw [← sq_abs, ← Real.norm_eq_abs, cVir_eq, cI_eq, cI_eq]
  exact hm.sq_norm_weighted_sum_le (fun i _ => norm_inner_le_norm ..)

lemma norm_cJ_sq_le (s : Finset ι) (z : Phase ι d) :
    ‖m.cJ s z‖ ^ 2 ≤ m.cI s z.1 * m.cI s z.2 := by
  rw [cJ_eq, cI_eq, cI_eq]
  exact hm.sq_norm_weighted_sum_le (fun i _ => norm_wedge_le ..)

section Covariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : V d →L[ℝ] V d →L[ℝ] E) (s : Finset ι) (x y : Config ι d)

lemma form_sub_rel (a : V d) :
    (m.inMass s).form B (x - fun _ => a) (m.rel s y) =
      (m.inMass s).form B x (m.rel s y) := by
  rw [map_sub, sub_apply, sub_eq_self, inMass_form]
  simpa only [map_sum, map_smul, map_zero] using! congrArg (B a) (hm.sum_rel s y)

lemma form_rel_sub (b : V d) :
    (m.inMass s).form B (m.rel s x) (y - fun _ => b) =
      (m.inMass s).form B (m.rel s x) y := by
  rw [map_sub, sub_eq_self, inMass_form]
  simpa only [map_sum, map_smul, map_zero] using! congrArg (B.flip b) (hm.sum_rel s x)

lemma form_rel_left :
    (m.inMass s).form B (m.rel s x) (m.rel s y) =
      (m.inMass s).form B x (m.rel s y) :=
  hm.form_sub_rel B s x y _

lemma form_rel_right :
    (m.inMass s).form B (m.rel s x) (m.rel s y) =
      (m.inMass s).form B (m.rel s x) y :=
  hm.form_rel_sub B s x y _

lemma shifted_covariance (a b : V d) :
    (m.inMass s).form B (x - fun _ => a) (y - fun _ => b) =
      (m.inMass s).form B (m.rel s x) (m.rel s y) +
      m.weight s • B (m.center s x - a) (m.center s y - b) := by
  have h : (x - fun _ => a) = m.rel s x + fun _ => m.center s x - a :=
    funext fun _ => (sub_add_sub_cancel ..).symm
  rw [h, map_add, add_apply, hm.form_rel_sub, ← hm.form_rel_right]
  rw [add_right_inj, inMass_form]
  have h' : m.weight s • (m.center s y - b) = ∑ i ∈ s, m i • (y i - b) := by
    simp only [smul_sub, sum_sub_distrib, hm.smul_center, ← sum_smul]
    rfl
  simpa only [map_sum, map_smul] using! congrArg (B (m.center s x - a)) h'.symm

end Covariance

lemma covariance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : V d →L[ℝ] V d →L[ℝ] E) (s : Finset ι) (x y : Config ι d) :
    (m.inMass s).form B x y =
      (m.inMass s).form B (m.rel s x) (m.rel s y) +
      m.weight s • B (m.center s x) (m.center s y) := by
  have h := hm.shifted_covariance B s x y 0 0
  rw [show (fun _ : ι => (0 : V d)) = 0 from rfl, sub_zero, sub_zero, sub_zero, sub_zero] at h
  exact h

section Union

variable [DecidableEq ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : V d →L[ℝ] V d →L[ℝ] E)

omit [Fintype ι] in
lemma center_sub_center_union (h : Disjoint s t) (y : Config ι d) :
    m.center t y - m.center (s ∪ t) y =
      (m.weight s / (m.weight s + m.weight t)) • (m.center t y - m.center s y) := by
  rw [← weight_union m h]
  rcases (s ∪ t).eq_empty_or_nonempty with hu | hu
  · obtain ⟨rfl, rfl⟩ := union_eq_empty.mp hu
    rw [union_empty, sub_self, smul_zero]
  · have h0 := (hm.weight_pos hu).ne'
    apply (smul_right_inj h0).mp
    rw [smul_smul, mul_div_cancel₀ _ h0, smul_sub, hm.smul_center_union h, weight_union m h,
      add_smul, add_sub_add_right_eq_sub, smul_sub]

lemma form_rel_union (h : Disjoint s t) (x y : Config ι d) :
    (m.inMass (s ∪ t)).form B (m.rel (s ∪ t) x) (m.rel (s ∪ t) y) =
      (m.inMass s).form B (m.rel s x) (m.rel s y) +
      (m.inMass t).form B (m.rel t x) (m.rel t y) +
      (m.weight s * m.weight t / (m.weight s + m.weight t)) •
        B (m.center t x - m.center s x) (m.center t y - m.center s y) := by
  rw [hm.form_rel_left, ← hm.form_sub_rel _ _ _ _ (m.center s x)]
  change (m.inMass (s ∪ t)).form B _ (y - fun _ => m.center (s ∪ t) y) = _
  rw [inMass_form, sum_union h, ← inMass_form, ← inMass_form, hm.shifted_covariance,
    sub_self, map_zero, zero_apply, smul_zero, add_zero, hm.shifted_covariance,
    hm.center_sub_center_union h, map_smul, smul_smul, ← mul_div_assoc,
    mul_comm (m.weight t), ← add_assoc]

lemma cI_union (h : Disjoint s t) (q : Config ι d) :
    m.cI (s ∪ t) q = m.cI s q + m.cI t q +
      m.weight s * m.weight t / (m.weight s + m.weight t) *
        ‖m.center t q - m.center s q‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact hm.form_rel_union (innerSL ℝ) h q q

lemma cJ_union (h : Disjoint s t) (z : Phase ι d) :
    m.cJ (s ∪ t) z = m.cJ s z + m.cJ t z +
      (m.weight s * m.weight t / (m.weight s + m.weight t)) •
        wedge (m.center t z.1 - m.center s z.1) (m.center t z.2 - m.center s z.2) :=
  hm.form_rel_union wedge h z.1 z.2

lemma cI_pair (h : i ≠ j) (q : Config ι d) :
    m.cI {i, j} q = m i * m j / (m i + m j) * ‖q j - q i‖ ^ 2 := by
  rw [← singleton_union, hm.cI_union (disjoint_singleton.mpr h), hm.cI_singleton,
    hm.cI_singleton, hm.center_singleton, hm.center_singleton, weight_singleton,
    weight_singleton, add_zero, zero_add]

lemma cJ_pair (h : i ≠ j) (z : Phase ι d) :
    m.cJ {i, j} z = (m i * m j / (m i + m j)) • wedge (z.1 j - z.1 i) (z.2 j - z.2 i) := by
  rw [← singleton_union, hm.cJ_union (disjoint_singleton.mpr h)]
  simp only [hm.cJ_singleton, hm.center_singleton, weight_singleton, zero_add]

variable [Fintype κ] {c : κ → Finset ι} {u : Finset κ}

lemma form_rel_biUnion (h : (u : Set κ).PairwiseDisjoint c) (x y : Config ι d) :
    (m.inMass (u.biUnion c)).form B (m.rel (u.biUnion c) x) (m.rel (u.biUnion c) y) =
      (∑ a ∈ u, (m.inMass (c a)).form B (m.rel (c a) x) (m.rel (c a) y)) +
      ((m.lump c).inMass u).form B
        ((m.lump c).rel u (m.sites c x)) ((m.lump c).rel u (m.sites c y)) := by
  rw [inMass_form, sum_biUnion h, (m.lump c).inMass_form, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← inMass_form, rel_apply, rel_apply, ← hm.center_biUnion h, ← hm.center_biUnion h]
  exact hm.shifted_covariance B (c a) x y _ _

lemma cI_biUnion (h : (u : Set κ).PairwiseDisjoint c) (q : Config ι d) :
    m.cI (u.biUnion c) q = (∑ a ∈ u, m.cI (c a) q) + (m.lump c).cI u (m.sites c q) :=
  hm.form_rel_biUnion (innerSL ℝ) h q q

lemma cK_biUnion (h : (u : Set κ).PairwiseDisjoint c) (v : Config ι d) :
    m.cK (u.biUnion c) v = (∑ a ∈ u, m.cK (c a) v) + (m.lump c).cK u (m.sites c v) := by
  unfold cK
  rw [hm.cI_biUnion h, add_div, sum_div]

lemma cJ_biUnion (h : (u : Set κ).PairwiseDisjoint c) (z : Phase ι d) :
    m.cJ (u.biUnion c) z = (∑ a ∈ u, m.cJ (c a) z) +
      (m.lump c).cJ u (m.sites c z.1, m.sites c z.2) :=
  hm.form_rel_biUnion wedge h z.1 z.2

lemma form_eq_sites (h : Pairwise (fun a b => Disjoint (c a) (c b)))
    (hcov : univ.biUnion c = univ) (x y : Config ι d) :
    m.form B x y =
      (∑ a, (m.inMass (c a)).form B (m.rel (c a) x) (m.rel (c a) y)) +
      (m.lump c).form B (m.sites c x) (m.sites c y) := by
  have h' : ((univ : Finset κ) : Set κ).PairwiseDisjoint c := fun _ _ _ _ hn => h hn
  rw [form_apply, (m.lump c).form_apply, ← hcov, sum_biUnion h', ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← inMass_form]
  exact hm.covariance B (c a) x y

lemma K_eq_sites (h : Pairwise (fun a b => Disjoint (c a) (c b)))
    (hcov : univ.biUnion c = univ) (v : Config ι d) :
    m.K v = (∑ a, m.cK (c a) v) + (m.lump c).K (m.sites c v) := by
  unfold K cK
  rw [← sum_div, ← add_div]
  exact congrArg (· / 2) (hm.form_eq_sites (innerSL ℝ) h hcov v v)

lemma J_eq_sites (h : Pairwise (fun a b => Disjoint (c a) (c b)))
    (hcov : univ.biUnion c = univ) (z : Phase ι d) :
    m.J z = (∑ a, m.cJ (c a) z) + (m.lump c).J (m.sites c z.1, m.sites c z.2) :=
  hm.form_eq_sites wedge h hcov z.1 z.2

end Union

lemma cI_mono (h : s ⊆ t) (q : Config ι d) : m.cI s q ≤ m.cI t q := by
  classical
  rw [← union_sdiff_of_subset h, hm.cI_union disjoint_sdiff]
  apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (hm.cI_nonneg ..))
  exact mul_nonneg (div_nonneg (mul_nonneg (hm.weight_nonneg _) (hm.weight_nonneg _))
    (add_nonneg (hm.weight_nonneg _) (hm.weight_nonneg _))) (sq_nonneg _)

lemma cI_le_inertia (s : Finset ι) (q : Config ι d) : m.cI s q ≤ m.inertia q := by
  apply (hm.cI_mono (subset_univ _) q).trans
  have h := hm.covariance (innerSL ℝ) univ q q
  rw [inMass_univ] at h
  rw [cI, inMass_univ]
  refine le_of_le_of_eq ?_ h.symm
  exact le_add_of_nonneg_right (mul_nonneg (hm.weight_nonneg _)
    (real_inner_self_nonneg (x := m.center univ q)))

end Pos

end Mass
end OAI.MathematicalPhysics.NewtonianGravity

/-!
## Cluster potential and force

Splitting potential between disjoint clusters; tidal estimates.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

variable {ι κ : Type} {d : ℕ} {s t : Finset ι} {i j : ι} (m : Mass ι)

lemma crossU_symm (s t : Finset ι) (q : Config ι d) : m.crossU s t q = m.crossU t s q := by
  unfold crossU
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm, norm_sub_rev]

lemma cForce_swap (s t : Finset ι) (q : Config ι d) : m.cForce s t q = -m.cForce t s q := by
  unfold cForce
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mul_comm, ← smul_neg, ← grav_neg, neg_sub]

@[simp] lemma cForce_self (s : Finset ι) (q : Config ι d) : m.cForce s s q = 0 := by
  apply (smul_right_inj (two_ne_zero' ℝ)).mp
  rw [two_smul ℝ, smul_zero]
  exact add_eq_zero_iff_eq_neg.mpr (m.cForce_swap s s q)

lemma cForce_biUnion [DecidableEq ι] {c : κ → Finset ι} {u : Finset κ}
    (h : (u : Set κ).PairwiseDisjoint c) (s : Finset ι) (q : Config ι d) :
    m.cForce s (u.biUnion c) q = ∑ a ∈ u, m.cForce s (c a) q := by
  unfold cForce
  simp_rw [sum_biUnion h]
  rw [sum_comm]

variable [Fintype ι]

lemma cU_eq (s : Finset ι) (q : Config ι d) :
    m.cU s q = m.crossU s s q / 2 := by
  unfold cU U crossU
  congr 1
  rw [m.sum_inMass s (fun i a => ∑ j, a * m.inMass s j / ‖q i - q j‖) (by simp)]
  exact sum_congr rfl fun i _ =>
    m.sum_inMass s (fun j b => m i * b / ‖q i - q j‖) (by simp)

lemma cU_univ (q : Config ι d) : m.cU univ q = m.U q := by
  rw [cU, inMass_univ]

lemma cU_singleton (i : ι) (q : Config ι d) : m.cU {i} q = 0 := by
  rw [cU_eq, crossU, sum_singleton, sum_singleton, sub_self, norm_zero, div_zero, zero_div]

lemma cU_pair [DecidableEq ι] (h : i ≠ j) (q : Config ι d) :
    m.cU {i, j} q = m i * m j / ‖q j - q i‖ := by
  rw [cU_eq, crossU, sum_pair h, sum_pair h, sum_pair h]
  simp only [sub_self, norm_zero, div_zero, zero_add, add_zero]
  rw [mul_comm (m j), norm_sub_rev, add_self_div_two]

lemma cU_union [DecidableEq ι] (h : Disjoint s t) (q : Config ι d) :
    m.cU (s ∪ t) q = m.cU s q + m.cU t q + m.crossU s t q := by
  have add (u) : m.crossU (s ∪ t) u q = m.crossU s u q + m.crossU t u q := sum_union h
  rw [cU_eq, cU_eq, cU_eq, add, crossU_symm, add, m.crossU_symm t (s ∪ t),
    add, m.crossU_symm t s]
  rw [add_comm (m.crossU s t q) (m.crossU t t q), add_add_add_comm, add_div,
    add_self_div_two, add_div]

lemma cU_biUnion [DecidableEq ι] [DecidableEq κ] {c : κ → Finset ι} {u : Finset κ}
    (h : (u : Set κ).PairwiseDisjoint c) (q : Config ι d) :
    m.cU (u.biUnion c) q = (∑ a ∈ u, m.cU (c a) q) +
      (∑ a ∈ u, ∑ b ∈ u.erase a, m.crossU (c a) (c b) q) / 2 := by
  have sum (s) : m.crossU (u.biUnion c) s q = ∑ a ∈ u, m.crossU (c a) s q :=
    sum_biUnion h
  simp_rw [cU_eq]
  rw [sum, ← sum_div, ← add_div, ← sum_add_distrib]
  refine congrArg (· / 2) (sum_congr rfl fun a ha => ?_)
  rw [crossU_symm, sum, ← add_sum_erase _ _ ha]
  exact congrArg (_ + ·) (sum_congr rfl fun b _ => m.crossU_symm ..)

lemma inMass_accel_apply (s : Finset ι) (q : Config ι d) (i : ι) :
    (m.inMass s).accel q i = ∑ j ∈ s, m j • grav (q j - q i) := m.sum_inMass_smul s _

lemma extAccel_eq [DecidableEq ι] (s : Finset ι) (q : Config ι d) :
    m.extAccel s q = (m.inMass sᶜ).accel q := by
  refine funext fun i => ?_
  rw [extAccel, Pi.sub_apply, sub_eq_iff_eq_add, inMass_accel_apply,
    inMass_accel_apply, sum_compl_add_sum, accel_apply]

lemma center_accel_eq (s : Finset ι) (q : Config ι d) :
    m.center s (m.accel q) = m.center s (m.extAccel s q) := by
  rw [extAccel, map_sub, ← inMass_cm, cm_accel, sub_zero]

lemma accel_sub_pair [DecidableEq ι] (h : i ≠ j) (q : Config ι d) :
    m.accel q j - m.accel q i = - (m i + m j) • grav (q j - q i) +
      (m.extAccel {i, j} q j - m.extAccel {i, j} q i) := by
  have split (k) : m.accel q k =
      (m.inMass {i, j}).accel q k + m.extAccel {i, j} q k :=
    (add_sub_cancel _ _).symm
  rw [split j, split i, add_sub_add_comm, inMass_accel_apply, inMass_accel_apply,
    sum_pair h, sum_pair h]
  simp only [sub_self, grav_zero, smul_zero, add_zero, zero_add]
  rw [← neg_sub (q j), grav_neg, smul_neg, neg_smul, add_smul, neg_add, sub_eq_add_neg]

namespace Pos

variable {m} (hm : m.Pos) {r : ℝ} {q : Config ι d}
include hm

omit [Fintype ι] in
lemma crossU_nonneg (s t : Finset ι) (q : Config ι d) : 0 ≤ m.crossU s t q :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hm i).le (hm j).le) (norm_nonneg _)

lemma cU_nonneg (s : Finset ι) (q : Config ι d) : 0 ≤ m.cU s q := by
  rw [cU_eq]
  exact div_nonneg (hm.crossU_nonneg ..) zero_le_two

lemma cU_mono (h : s ⊆ t) (q : Config ι d) : m.cU s q ≤ m.cU t q := by
  classical
  rw [← union_sdiff_of_subset h, cU_union m disjoint_sdiff]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hm.cU_nonneg ..)) (hm.crossU_nonneg ..)

omit [Fintype ι] in
lemma crossU_le (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∈ t, r ≤ ‖q i - q j‖) :
    m.crossU s t q ≤ m.weight s * m.weight t / r := by
  rw [weight, weight, sum_mul, sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum, sum_div]
  exact sum_le_sum fun j hj =>
    div_le_div_of_nonneg_left (mul_nonneg (hm i).le (hm j).le) hr (h i hi j hj)

omit [Fintype ι] in
lemma norm_weighted_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → E} {B : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖∑ i ∈ s, m i • f i‖ ≤ m.weight s * B := by
  rw [weight, sum_mul]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun i hi => ?_
  rw [norm_smul, Real.norm_of_nonneg (hm i).le]
  exact mul_le_mul_of_nonneg_left (h i hi) (hm i).le

omit [Fintype ι] in
lemma norm_weighted_double_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → ι → E} {B : ℝ} (h : ∀ i ∈ s, ∀ j ∈ t, ‖f i j‖ ≤ B) :
    ‖∑ i ∈ s, ∑ j ∈ t, (m i * m j) • f i j‖ ≤ m.weight s * m.weight t * B := by
  simp only [mul_smul, ← smul_sum]
  rw [mul_assoc]
  exact hm.norm_weighted_sum_le fun i hi => hm.norm_weighted_sum_le (h i hi)

omit hm in
private lemma pair_grav {x y : V d} (hr : 0 < r) (h : r ≤ ‖x - y‖) :
    ‖grav (y - x)‖ ≤ (r ^ 2)⁻¹ := by
  rw [norm_grav, norm_sub_rev]
  exact inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le h _)

omit [Fintype ι] in
lemma norm_cForce_le (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∈ t, r ≤ ‖q i - q j‖) :
    ‖m.cForce s t q‖ ≤ m.weight s * m.weight t / r ^ 2 := by
  rw [div_eq_mul_inv]
  exact hm.norm_weighted_double_sum_le fun i hi j hj => pair_grav hr (h i hi j hj)

omit [Fintype ι] in
/-- Torque due only to nonzero diameters, since the microscopic forces are central. -/
lemma wedge_cForce_le (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∈ t, r ≤ ‖q i - q j‖) :
    ‖wedge (m.center t q - m.center s q) (m.cForce s t q)‖ ≤
      (cDiam s q + cDiam t q) * (m.weight s * m.weight t / r ^ 2) := by
  simp only [cForce, map_sum, map_smul]
  rw [div_eq_mul_inv, mul_left_comm]
  refine hm.norm_weighted_double_sum_le fun i hi j hj => ?_
  have he : m.rel s q i - m.rel t q j =
      (m.center t q - m.center s q) - (q j - q i) := by
    rw [rel_apply, rel_apply, sub_sub_sub_comm, ← neg_sub (m.center t q),
      sub_neg_eq_add, add_comm, ← neg_sub (q j), ← sub_eq_add_neg]
  have he' : wedge (m.rel s q i - m.rel t q j) (grav (q j - q i)) =
      wedge (m.center t q - m.center s q) (grav (q j - q i)) := by
    rw [he, map_sub, sub_apply, wedge_grav, sub_zero]
  rw [← he']
  exact (norm_wedge_le ..).trans <| mul_le_mul
    ((norm_sub_le ..).trans <| add_le_add (hm.norm_rel_le hi q) (hm.norm_rel_le hj q))
    (pair_grav hr (h i hi j hj)) (norm_nonneg _) (add_nonneg (cDiam_nonneg ..) (cDiam_nonneg ..))

lemma smul_center_inMass_accel (s t : Finset ι) (q : Config ι d) :
    m.weight s • m.center s ((m.inMass t).accel q) = m.cForce s t q := by
  simp only [hm.smul_center, inMass_accel_apply, smul_sum, smul_smul, cForce]

lemma smul_center_accel [DecidableEq ι] (s : Finset ι) (q : Config ι d) :
    m.weight s • m.center s (m.accel q) = m.cForce s sᶜ q := by
  rw [center_accel_eq, extAccel_eq, hm.smul_center_inMass_accel]

lemma smul_center_accel_cover [DecidableEq ι] [Fintype κ] {c : κ → Finset ι}
    (h : Pairwise (fun a b => Disjoint (c a) (c b))) (hcov : univ.biUnion c = univ)
    (s : Finset ι) (q : Config ι d) :
    m.weight s • m.center s (m.accel q) = ∑ a, m.cForce s (c a) q := by
  have h' : ((univ : Finset κ) : Set κ).PairwiseDisjoint c := fun _ _ _ _ hn => h hn
  rw [← cForce_biUnion m h', hcov, ← hm.smul_center_inMass_accel, inMass_univ]

lemma norm_extAccel_le (hr : 0 < r) (h : ∀ j ∉ s, r ≤ ‖q i - q j‖) :
    ‖m.extAccel s q i‖ ≤ m.total / r ^ 2 := by
  classical
  rw [extAccel_eq, inMass_accel_apply, div_eq_mul_inv]
  exact (hm.norm_weighted_sum_le fun j hj => pair_grav hr (h j (mem_compl.mp hj))).trans
    (mul_le_mul_of_nonneg_right (hm.weight_le_total _) (inv_nonneg.mpr (sq_nonneg _)))

lemma norm_center_accel_le (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∉ s, r ≤ ‖q i - q j‖) :
    ‖m.center s (m.accel q)‖ ≤ m.total / r ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [center_empty, zero_apply, norm_zero]
    exact div_nonneg (hm.weight_nonneg _) (sq_nonneg _)
  rw [center_accel_eq]
  exact hm.norm_center_le hs fun i hi => hm.norm_extAccel_le hr (h i hi)

/-- Tidal estimate. -/
lemma norm_extAccel_sub_le (hr : 0 < r) (hi : ∀ k ∉ s, r ≤ ‖q i - q k‖)
    (hj : ∀ k ∉ s, r ≤ ‖q j - q k‖) :
    ‖m.extAccel s q i - m.extAccel s q j‖ ≤
      4 * m.total * ‖q i - q j‖ / r ^ 3 := by
  classical
  simp only [extAccel_eq, inMass_accel_apply, ← sum_sub_distrib, ← smul_sub]
  rw [mul_comm _ m.total, mul_assoc, mul_div_assoc]
  refine (hm.norm_weighted_sum_le (B := 4 * ‖q i - q j‖ / r ^ 3) (fun k hk => ?_)).trans
    (mul_le_mul_of_nonneg_right (hm.weight_le_total _) (by positivity))
  rw [← neg_sub (q i) (q k), ← neg_sub (q j) (q k), grav_neg, grav_neg,
    ← neg_sub', norm_neg]
  simpa only [sub_sub_sub_cancel_right] using
    norm_grav_sub_le hr (hi k (mem_compl.mp hk)) (hj k (mem_compl.mp hk))

end Pos
end OAI.MathematicalPhysics.NewtonianGravity.Mass

/-!
## Internal dynamics

Internal virial and energy/angular momentum rates along ordinary N-body trajectories.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Mass

variable {ι : Type} [Fintype ι] {d : ℕ} (m : Mass ι) {n : WithTop ℕ∞}

lemma contDiff_cI (s : Finset ι) : ContDiff ℝ n (m.cI (d := d) s) :=
  (m.inMass s).contDiff_inertia.comp (m.rel s).contDiff

lemma contDiff_cK (s : Finset ι) : ContDiff ℝ n (m.cK (d := d) s) :=
  (m.contDiff_cI s).div_const _

lemma contDiff_cJ (s : Finset ι) : ContDiff ℝ n (m.cJ (d := d) s) :=
  (m.inMass s).contDiff_J.comp ((m.rel s).prodMap (m.rel s)).contDiff

lemma contDiff_cVir (s : Finset ι) : ContDiff ℝ n (m.cVir (d := d) s) :=
  ((m.inMass s).pairing.isBoundedBilinearMap.contDiff.comp
    ((m.rel s).prodMap (m.rel s)).contDiff : _)

lemma contDiffAt_cU (s : Finset ι) {q : Config ι d} (hq : q ∈ regularConfig) :
    ContDiffAt ℝ n (m.cU s) q :=
  (m.inMass s).contDiffAt_U hq

lemma contDiffAt_cH (s : Finset ι) {z : Phase ι d} (hz : z ∈ ordinary) :
    ContDiffAt ℝ n (m.cH s) z :=
  ((m.contDiff_cK s).comp contDiff_snd).contDiffAt.sub
    ((m.contDiffAt_cU s hz).comp z contDiff_fst.contDiffAt)

variable {z : ℝ → Phase ι d} {t : ℝ}

lemma hasDerivAt_cI_of_curve (s : Finset ι) {q : ℝ → Config ι d} {v : Config ι d}
    (hq : HasDerivAt q v t) : HasDerivAt (fun x => m.cI s (q x)) (2 * m.cVir s (q t, v)) t := by
  rw [cVir, ← fderiv_inertia_apply]
  exact (((m.inMass s).contDiff_inertia.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
    ((m.rel s).hasFDerivAt.comp_hasDerivAt t hq)

lemma hasDerivAt_cI (s : Finset ι) (hz : HasDerivAt z ((m.vf d).vec (z t)) t) :
    HasDerivAt (fun x => m.cI s (z x).1) (2 * m.cVir s (z t)) t := by
  have h := hasFDerivAt_fst.comp_hasDerivAt t hz
  exact m.hasDerivAt_cI_of_curve s h

namespace Pos
variable {m} (hm : m.Pos)
include hm

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : V d →L[ℝ] V d →L[ℝ] E)

/-- Bilinear simplification used for all of virial, energy and angular momentum: after
centering against the acceleration, the internal-force term can be written uncentered. -/
lemma form_rel_accel (s : Finset ι) (q y : Config ι d) :
    (m.inMass s).form B (m.rel s y) (m.rel s (m.accel q)) =
      (m.inMass s).form B y ((m.inMass s).accel q) +
      ∑ i ∈ s, m i • B (m.rel s y i) (m.extAccel s q i) := by
  have he : m.rel s ((m.inMass s).accel q) = (m.inMass s).accel q := by
    funext i
    rw [rel_apply, ← inMass_cm, cm_accel, sub_zero]
  have ha : m.accel q = (m.inMass s).accel q + m.extAccel s q :=
    (add_sub_cancel ..).symm
  rw [ha, map_add, map_add, hm.form_rel_left, he, hm.form_rel_right]
  rw [add_right_inj, inMass_form]

private lemma form_deriv (s : Finset ι) (hz : HasDerivAt z ((m.vf d).vec (z t)) t) :
    HasDerivAt (fun x => (m.inMass s).form B (m.rel s (z x).1) (m.rel s (z x).2))
      ((m.inMass s).form B (m.rel s (z t).2) (m.rel s (z t).2) +
        (m.inMass s).form B (z t).1 ((m.inMass s).accel (z t).1) +
        ∑ i ∈ s, m i • B (m.rel s (z t).1 i) (m.extAccel s (z t).1 i)) t := by
  rw [add_assoc, ← hm.form_rel_accel, add_comm]
  have hp := ((m.rel s).prodMap (m.rel s)).hasFDerivAt.comp_hasDerivAt t hz
  have h := (((m.inMass s).form B).isBoundedBilinearMap.hasFDerivAt _).comp_hasDerivAt t hp
  rw [IsBoundedBilinearMap.deriv_apply] at h
  exact h

end

lemma hasDerivAt_cVir (s : Finset ι) (hz : HasDerivAt z ((m.vf d).vec (z t)) t) :
    HasDerivAt (fun x => m.cVir s (z x))
      (2 * m.cK s (z t).2 - m.cU s (z t).1 + m.work s ((z t).1, (z t).1)) t := by
  rw [cK, mul_div_cancel₀ _ two_ne_zero, cU, sub_eq_add_neg, ← pairing_accel]
  exact hm.form_deriv (innerSL ℝ) s hz

lemma hasDerivAt_cJ (s : Finset ι) (hz : HasDerivAt z ((m.vf d).vec (z t)) t) :
    HasDerivAt (fun x => m.cJ s (z x)) (m.torque s (z t).1) t := by
  have h := hm.form_deriv wedge s hz
  rw [form_wedge_accel, add_zero, form_wedge_self, zero_add] at h
  exact h

lemma hasDerivAt_cH (s : Finset ι) (hz : HasDerivAt z ((m.vf d).vec (z t)) t)
    (ho : z t ∈ ordinary) :
    HasDerivAt (fun x => m.cH s (z x)) (m.work s (z t)) t := by
  have hq := hasFDerivAt_fst.comp_hasDerivAt t hz
  have hv := hasFDerivAt_snd.comp_hasDerivAt t hz
  change HasDerivAt (fun x => (z x).1) (z t).2 t at hq
  change HasDerivAt (fun x => (z x).2) (m.accel (z t).1) t at hv
  have hK := (m.hasDerivAt_cI_of_curve s hv).div_const 2
  have hU := ((m.inMass s).differentiableAt_U ho).hasFDerivAt.comp_hasDerivAt t hq
  rw [mul_div_cancel_left₀ _ two_ne_zero, cVir, pairing, hm.form_rel_accel] at hK
  rw [fderiv_U_apply _ ho, pairing_comm, pairing] at hU
  have h := hK.sub hU
  rw [add_sub_cancel_left] at h
  exact h

section

variable {s : Finset ι} {q : Config ι d} {r : ℝ}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : V d →L[ℝ] V d →L[ℝ] E) (hB : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
include hB

omit [Fintype ι] in
private lemma force_bound (x y : Config ι d) {C : ℝ} (h : ∀ i ∈ s, ‖y i‖ ≤ C) :
    ‖∑ i ∈ s, m i • B (m.rel s x i) (y i)‖ ≤ m.weight s * cDiam s x * C := by
  rw [mul_assoc]
  exact hm.norm_weighted_sum_le fun i hi => (hB ..).trans
    (mul_le_mul (hm.norm_rel_le hi x) (h i hi) (norm_nonneg _) (cDiam_nonneg ..))

private lemma tidal_bound (x : Config ι d)
    (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∉ s, r ≤ ‖q i - q j‖) :
    ‖∑ i ∈ s, m i • B (m.rel s x i) (m.extAccel s q i)‖ ≤
      m.weight s * cDiam s x * (4 * m.total * cDiam s q / r ^ 3) := by
  rw [← inMass_form, ← hm.form_rel_right, inMass_form]
  refine hm.force_bound B hB _ _ (fun i hi => ?_)
  rw [rel_apply]
  refine hm.norm_sub_center_le ⟨i, hi⟩ (fun j hj => ?_)
  exact (hm.norm_extAccel_sub_le hr (h i hi) (h j hj)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sub_le_cDiam q hi hj)
      (mul_nonneg (by norm_num) (hm.weight_nonneg _))) (pow_nonneg hr.le _))

end

lemma norm_torque_le (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∉ s, r ≤ ‖q i - q j‖) :
    ‖m.torque s q‖ ≤ m.weight s * cDiam s q * (m.total / r ^ 2) :=
  hm.force_bound wedge norm_wedge_le q _ (fun i hi => hm.norm_extAccel_le hr (h i hi))

lemma norm_torque_tidal (hr : 0 < r) (h : ∀ i ∈ s, ∀ j ∉ s, r ≤ ‖q i - q j‖) :
    ‖m.torque s q‖ ≤ m.weight s * cDiam s q * (4 * m.total * cDiam s q / r ^ 3) :=
  hm.tidal_bound wedge norm_wedge_le q hr h

lemma abs_work_le {z : Phase ι d} (hr : 0 < r)
    (h : ∀ i ∈ s, ∀ j ∉ s, r ≤ ‖z.1 i - z.1 j‖) :
    |m.work s z| ≤ m.weight s * cDiam s z.2 * (m.total / r ^ 2) :=
  hm.force_bound (innerSL ℝ) norm_inner_le_norm z.2 _
    (fun i hi => hm.norm_extAccel_le hr (h i hi))

lemma abs_work_tidal {z : Phase ι d} (hr : 0 < r)
    (h : ∀ i ∈ s, ∀ j ∉ s, r ≤ ‖z.1 i - z.1 j‖) :
    |m.work s z| ≤ m.weight s * cDiam s z.2 * (4 * m.total * cDiam s z.1 / r ^ 3) :=
  hm.tidal_bound (innerSL ℝ) norm_inner_le_norm z.2 hr h

end

end Pos
end OAI.MathematicalPhysics.NewtonianGravity.Mass
