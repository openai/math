module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQShellFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Char.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Preliminaries for characteristic PDE

* `Zone`: plane domains. `two_level` is our main characteristic plane estimate.
* `avg` over the quaternion sphere; angular integration by parts (`avg_dang`).
  `zero_chart`: uniqueness with homogeneous boundary, for energy inequalities.
* `actA` and `actB` are the angular principal operators; after symmetrization
  the associated symmetric form is `band`. Pointwise energy identity: `work`.
* Finally, some estimate helpers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open Extensions

/-!
## Characteristic domains and planar flux estimates

An elementary divergence inequality with weighted density. This is
the two-dimensional part of the energy argument; no angular analysis.
-/

section
namespace Global.Q

namespace Char

open Set MeasureTheory

/-- A rectangle (`p,q ≥ 0`) or triangle (`p+q ≥ 0`), with final vertex `(P,Q)`. -/
structure Zone where
  tri : Bool
  pEnd : ℝ
  qEnd : ℝ

namespace Zone

def start (D : Zone) (x : ℝ) : ℝ := if D.tri then -x else 0

def set (D : Zone) : Set Plane := {z |
  z.1 ∈ Icc (D.start z.2) D.pEnd ∧ z.2 ∈ Icc (D.start z.1) D.qEnd}

def Valid (D : Zone) : Prop :=
  D.start D.qEnd ≤ D.pEnd ∧ D.start D.pEnd ≤ D.qEnd

def Thick (D : Zone) : Prop :=
  D.start D.qEnd < D.pEnd ∧ D.start D.pEnd < D.qEnd

def swap (D : Zone) : Zone := ⟨D.tri, D.qEnd, D.pEnd⟩

def cut (D : Zone) (z : Plane) : Zone := ⟨D.tri, z.1, z.2⟩

variable {D : Zone} {z : Plane} {p q : ℝ}

lemma mem : (p, q) ∈ D.set ↔
    p ∈ Icc (D.start q) D.pEnd ∧ q ∈ Icc (D.start p) D.qEnd := Iff.rfl

lemma start_anti (D : Zone) : Antitone D.start := by
  intro _ _ h
  unfold start
  split
  · exact neg_le_neg h
  · exact le_rfl

@[fun_prop] lemma contDiff_start (D : Zone) {n : WithTop ℕ∞} :
    ContDiff ℝ n D.start := by
  unfold start
  by_cases h : D.tri
  · simp only [ite_eq_left h]; fun_prop
  · simp only [ite_eq_right h]; fun_prop

lemma continuous_start (D : Zone) : Continuous D.start :=
  (D.contDiff_start (n := 0)).continuous

lemma Valid.corner (hD : D.Valid) : (D.pEnd, D.qEnd) ∈ D.set :=
  ⟨⟨hD.1, le_rfl⟩, ⟨hD.2, le_rfl⟩⟩

lemma Thick.valid (hD : D.Thick) : D.Valid := ⟨hD.1.le, hD.2.le⟩

lemma Valid.swap (hD : D.Valid) : D.swap.Valid := ⟨hD.2, hD.1⟩

lemma mem_swap : z.swap ∈ D.swap.set ↔ z ∈ D.set := and_comm

lemma cut_valid (hz : z ∈ D.set) : (D.cut z).Valid :=
  ⟨hz.1.1, hz.2.1⟩

lemma cut_subset (hz : z ∈ D.set) : (D.cut z).set ⊆ D.set :=
  fun _ h => ⟨⟨h.1.1, h.1.2.trans hz.1.2⟩, ⟨h.2.1, h.2.2.trans hz.2.2⟩⟩

lemma p_range (hz : z ∈ D.set) : z.1 ∈ Icc (D.start D.qEnd) D.pEnd :=
  ⟨(D.start_anti hz.2.2).trans hz.1.1, hz.1.2⟩

lemma q_range (hz : z ∈ D.set) : z.2 ∈ Icc (D.start D.pEnd) D.qEnd :=
  p_range (mem_swap.mpr hz)

private lemma start_le {q' : ℝ} (hq : D.start p ≤ q) (hp : D.start q' ≤ p) : D.start q ≤ p := by
  by_cases h : D.tri
  · simp only [start, ite_eq_left h] at hq ⊢
    exact neg_le.mp hq
  · simpa only [start, ite_eq_right h] using hp

private lemma start_lt {q' : ℝ} (hq : D.start p < q) (hp : D.start q' < p) : D.start q < p := by
  by_cases h : D.tri
  · simp only [start, ite_eq_left h] at hq ⊢
    exact neg_lt.mp hq
  · simpa only [start, ite_eq_right h] using hp

lemma slice_p : (p, q) ∈ D.set ↔
    p ∈ Icc (D.start D.qEnd) D.pEnd ∧ q ∈ Icc (D.start p) D.qEnd :=
  ⟨fun h => ⟨p_range h, h.2⟩, fun h => ⟨⟨start_le h.2.1 h.1.1, h.1.2⟩, h.2⟩⟩

lemma slice_q : (p, q) ∈ D.set ↔
    q ∈ Icc (D.start D.pEnd) D.qEnd ∧ p ∈ Icc (D.start q) D.pEnd :=
  mem_swap.symm.trans slice_p

lemma Valid.end_q (hD : D.Valid) (hp : p ∈ Icc (D.start D.qEnd) D.pEnd) :
    (p, D.qEnd) ∈ D.set :=
  ⟨hp, start_le hp.1 hD.2, le_rfl⟩

lemma Valid.end_p (hD : D.Valid) (hq : q ∈ Icc (D.start D.pEnd) D.qEnd) :
    (D.pEnd, q) ∈ D.set :=
  mem_swap.mp (hD.swap.end_q hq)

lemma Valid.start_q (hD : D.Valid) (hp : p ∈ Icc (D.start D.qEnd) D.pEnd) :
    (p, D.start p) ∈ D.set :=
  slice_p.mpr ⟨hp, ⟨le_rfl, (hD.end_q hp).2.1⟩⟩

lemma Valid.start_p (hD : D.Valid) (hq : q ∈ Icc (D.start D.pEnd) D.qEnd) :
    (D.start q, q) ∈ D.set :=
  mem_swap.mp (hD.swap.start_q hq)

lemma sum_nonneg (hz : z ∈ D.set) : 0 ≤ z.1 + z.2 := by
  have h₁ := hz.1.1
  have h₂ := hz.2.1
  by_cases h : D.tri
  · simp only [start, ite_eq_left h] at h₂
    exact neg_le_iff_add_nonneg'.mp h₂
  · simp only [start, ite_eq_right h] at h₁ h₂
    exact add_nonneg h₁ h₂

lemma closed (D : Zone) : IsClosed D.set :=
  ((isClosed_le (D.continuous_start.comp continuous_snd) continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
    ((isClosed_le (D.continuous_start.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

lemma compact (D : Zone) : IsCompact D.set :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset D.closed
    (fun _ hz => ⟨p_range hz, q_range hz⟩)

lemma start_linear (D : Zone) (a b p q : ℝ) :
    D.start (a*p + b*q) = a * D.start p + b * D.start q := by
  unfold start
  split <;> simp [add_comm]

lemma convex (D : Zone) : Convex ℝ D.set := by
  intro x hx y hy a b ha hb h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, start_linear]
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.1.1 ha) (mul_le_mul_of_nonneg_left hy.1.1 hb)
  · exact convex_Iic D.pEnd hx.1.2 hy.1.2 ha hb h
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · exact convex_Iic D.qEnd hx.2.2 hy.2.2 ha hb h

lemma Thick.dense (hD : D.Thick) : D.set ⊆ closure (interior D.set) := by
  obtain ⟨q, hq₀, hq₁⟩ := exists_between hD.2
  obtain ⟨p, hp₀, hp₁⟩ := exists_between (start_lt hq₀ hD.1)
  have hq := start_lt hp₀ hq₀
  let t : Set Plane := {z |
    (D.start z.2 < z.1 ∧ z.1 < D.pEnd) ∧ (D.start z.1 < z.2 ∧ z.2 < D.qEnd)}
  have ho : IsOpen t :=
    ((isOpen_lt (D.continuous_start.comp continuous_snd) continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt (D.continuous_start.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))
  have hs : t ⊆ D.set := fun _ h =>
    ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
  rw [D.convex.closure_interior_eq_closure_of_nonempty_interior]
  · exact subset_closure
  · exact ⟨(p, q), interior_maximal hs ho ⟨⟨hp₀, hp₁⟩, hq, hq₁⟩⟩

lemma mem_swap' (hz : z ∈ D.swap.set) : z.swap ∈ D.set :=
  (mem_swap (D := D.swap)).mpr hz

end Zone

/-! ### Partial derivatives -/

abbrev dp (f : Plane → ℝ) := pd (Sum.inl ()) f

abbrev dq (f : Plane → ℝ) := pd (Sum.inr ()) f

variable {a b : Plane → ℝ} {p q : ℝ} {z : Plane}

lemma hd_p (ha : CAt 1 a (p, q)) : HasDerivAt (fun t => a (t, q)) (dp a (p, q)) p :=
  ha.diff1.along_left

lemma hd_q (ha : CAt 1 a (p, q)) : HasDerivAt (fun t => a (p, t)) (dq a (p, q)) q :=
  ha.diff1.along_right

lemma cat_swap {k : ℕ∞} (ha : CAt k a z.swap) : CAt k (a ∘ Prod.swap) z :=
  ha.comp z (contDiffAt_snd.prodMk contDiffAt_fst)

lemma dp_swap (ha : CAt 1 a z.swap) : dp (a ∘ Prod.swap) z = dq a z.swap :=
  (hd_p (cat_swap ha)).unique (hd_q ha)

lemma dq_swap (ha : CAt 1 a z.swap) : dq (a ∘ Prod.swap) z = dp a z.swap :=
  (hd_q (cat_swap ha)).unique (hd_p ha)

namespace Zone

variable {D : Zone}

lemma smooth_swap {k : ℕ∞} (ha : COn k a D.set) :
    COn k (a ∘ Prod.swap) D.swap.set :=
  fun _ hz => cat_swap (ha _ (mem_swap' hz))

/-! ### Divergence -/

private lemma int_swap (a : Plane → ℝ) :
    ∫ z in D.swap.set, a z.swap = ∫ z in D.set, a z := by
  have e : D.swap.set = Prod.swap ⁻¹' D.set :=
    Set.ext fun _ => (mem_swap (D := D.swap)).symm
  rw [e]
  have hp : MeasurePreserving (Prod.swap : Plane → Plane) volume volume :=
    Measure.measurePreserving_swap
  exact hp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding _ _

private lemma int_slice (ha : IntegrableOn a D.set) :
    ∫ z in D.set, a z =
      ∫ p in Icc (D.start D.qEnd) D.pEnd, ∫ q in Icc (D.start p) D.qEnd, a (p, q) := by
  rw [← integral_indicator D.closed.measurableSet, ← integral_indicator measurableSet_Icc]
  erw [integral_prod _ ((integrable_indicator_iff D.closed.measurableSet).mpr ha)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ Icc (D.start D.qEnd) D.pEnd
  · rw [indicator_of_mem hp, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    by_cases hq : q ∈ Icc (D.start p) D.qEnd
    · rw [indicator_of_mem hq, indicator_of_mem (slice_p.mpr ⟨hp, hq⟩)]
    · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq (slice_p.mp h).2)]
  rw [indicator_of_notMem hp]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun q =>
    indicator_of_notMem (fun h => hp (slice_p.mp h).1) a)).trans (integral_zero _ _)

lemma cont_dp (ha : COn 1 a D.set) : ContinuousOn (dp a) D.set :=
  (ha.pd (Sum.inl ()) (by simp : (0 : ℕ∞)+1 ≤ 1)).continuousOn

lemma cont_dq (ha : COn 1 a D.set) : ContinuousOn (dq a) D.set :=
  (ha.pd (Sum.inr ()) (by simp : (0 : ℕ∞)+1 ≤ 1)).continuousOn

lemma Valid.ii_start_p (hD : D.Valid) (ha : ContinuousOn a D.set) :
    IntervalIntegrable (fun q => a (D.start q, q)) volume (D.start D.pEnd) D.qEnd :=
  (ha.comp (D.continuous_start.prodMk continuous_id').continuousOn
    (fun _ => hD.start_p)).intervalIntegrable_of_Icc hD.2

lemma Valid.ii_start_q (hD : D.Valid) (ha : ContinuousOn a D.set) :
    IntervalIntegrable (fun p => a (p, D.start p)) volume (D.start D.qEnd) D.pEnd :=
  (ha.comp (continuous_id'.prodMk D.continuous_start).continuousOn
    (fun _ => hD.start_q)).intervalIntegrable_of_Icc hD.1

lemma Valid.ii_end_p (hD : D.Valid) (ha : ContinuousOn a D.set) :
    IntervalIntegrable (fun q => a (D.pEnd, q)) volume (D.start D.pEnd) D.qEnd :=
  (ha.comp (continuous_const.prodMk continuous_id').continuousOn
    (fun _ => hD.end_p)).intervalIntegrable_of_Icc hD.2

lemma Valid.ii_end_q (hD : D.Valid) (ha : ContinuousOn a D.set) :
    IntervalIntegrable (fun p => a (p, D.qEnd)) volume (D.start D.qEnd) D.pEnd :=
  (ha.comp (continuous_id'.prodMk continuous_const).continuousOn
    (fun _ => hD.end_q)).intervalIntegrable_of_Icc hD.1

lemma Valid.ftc_q (hD : D.Valid) (ha : COn 1 a D.set)
    (hp : p ∈ Icc (D.start D.qEnd) D.pEnd) :
    ∫ q in D.start p..D.qEnd, dq a (p, q) = a (p, D.qEnd) - a (p, D.start p) := by
  have he := (hD.end_q hp).2.1
  have hm : MapsTo (fun q => (p, q)) (Icc (D.start p) D.qEnd) D.set :=
    fun _ hq => slice_p.mpr ⟨hp, hq⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun q => a (p, q)) ?_
    (((cont_dq ha).comp
      (continuous_const.prodMk continuous_id').continuousOn hm).intervalIntegrable_of_Icc he)
  rw [uIcc_of_le he]
  exact fun _ hq => hd_q (ha _ (hm hq))

lemma Valid.int_dq (hD : D.Valid) (ha : COn 1 a D.set) :
    ∫ z in D.set, dq a z =
      (∫ p in D.start D.qEnd..D.pEnd, a (p, D.qEnd)) -
      ∫ p in D.start D.qEnd..D.pEnd, a (p, D.start p) := by
  rw [int_slice ((cont_dq ha).integrableOn_compact D.compact),
    ← intervalIntegral.integral_sub (hD.ii_end_q ha.continuousOn) (hD.ii_start_q ha.continuousOn),
    intervalIntegral.integral_of_le hD.1, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun p hp => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hD.end_q hp).2.1]
  exact hD.ftc_q ha hp

lemma Valid.int_dp (hD : D.Valid) (ha : COn 1 a D.set) :
    ∫ z in D.set, dp a z =
      (∫ q in D.start D.pEnd..D.qEnd, a (D.pEnd, q)) -
      ∫ q in D.start D.pEnd..D.qEnd, a (D.start q, q) := by
  rw [← int_swap]
  exact Eq.trans (setIntegral_congr_fun D.swap.closed.measurableSet
    (fun z hz => (dq_swap (ha _ (mem_swap' hz))).symm))
    (hD.swap.int_dq (smooth_swap ha))

/-- Divergence inequality. -/
lemma Valid.div_le (hD : D.Valid) (ha : COn 1 a D.set) (hb : COn 1 b D.set)
    (h : ∀ z ∈ D.set, dp a z + dq b z ≤ 0) :
    (∫ q in D.start D.pEnd..D.qEnd, a (D.pEnd, q)) +
      (∫ p in D.start D.qEnd..D.pEnd, b (p, D.qEnd)) ≤
    (∫ q in D.start D.pEnd..D.qEnd, a (D.start q, q)) +
      ∫ p in D.start D.qEnd..D.pEnd, b (p, D.start p) := by
  have hi : ∫ z in D.set, dp a z + dq b z ≤ 0 :=
    setIntegral_nonpos D.closed.measurableSet h
  rwa [integral_add ((cont_dp ha).integrableOn_compact D.compact)
    ((cont_dq hb).integrableOn_compact D.compact),
    hD.int_dp ha, hD.int_dq hb, ← add_sub_add_comm, sub_nonpos] at hi

/-! ### Damping -/

private def damp (φ a : Plane → ℝ) (z : Plane) : ℝ :=
  Real.exp (-φ z) * a z

private lemma cat_damp {φ : Plane → ℝ} (hφ : CAt 1 φ z) (ha : CAt 1 a z) :
    CAt 1 (damp φ a) z :=
  hφ.neg.exp.mul ha

private lemma smooth_damp {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (ha : COn 1 a D.set) :
    COn 1 (damp φ a) D.set :=
  fun _ hz => cat_damp hφ.contDiffAt (ha _ hz)

private lemma dp_damp {φ : Plane → ℝ} {c : ℝ} (hφ : ContDiff ℝ 1 φ) (ha : CAt 1 a z)
    (hc : HasDerivAt (fun p => φ (p, z.2)) c z.1) :
    dp (damp φ a) z = Real.exp (-φ z) * (dp a z - c * a z) := by
  have h₁ := hd_p (cat_damp hφ.contDiffAt ha)
  exact (h₁.unique (hc.neg.exp.mul (hd_p ha))).trans (by ring!)

private lemma dq_damp {φ : Plane → ℝ} {c : ℝ} (hφ : ContDiff ℝ 1 φ) (ha : CAt 1 a z)
    (hc : HasDerivAt (fun q => φ (z.1, q)) c z.2) :
    dq (damp φ a) z = Real.exp (-φ z) * (dq a z - c * a z) := by
  have h₁ := hd_q (cat_damp hφ.contDiffAt ha)
  exact (h₁.unique (hc.neg.exp.mul (hd_q ha))).trans (by ring!)

/-! ### Weighted flux

First we work with energies with a small divergence (`DivSmall`);
in applications this will come after a bounded exponential renormalization.
The weighted flux bound (`Pair.flux_p`, `Pair.flux_q`) effectively measures
one energy throughout a slice in the other direction, with the fast weight.
A simple additional exponential damping, using the final slice as a reference,
makes divergence nonpositive while keeping integrals uniformly bounded
on both initial edges (which meet or coincide).
-/

/-- Fast decay from the initial line. -/
def fast (z : Plane) : ℝ := Real.exp (-(z.1 + z.2)/4)

lemma fast_pos (z : Plane) : 0 < fast z := Real.exp_pos _

@[fun_prop] lemma continuous_fast : Continuous fast := by
  unfold fast
  fun_prop

lemma fast_swap (z : Plane) : fast z.swap = fast z := by
  unfold fast
  rw [Prod.fst_swap, Prod.snd_swap, add_comm]

lemma fast_le (hz : z ∈ D.set) : fast z ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sum_nonneg hz)) (by norm_num))

/-- Side conditions on energy functions including bounds by s at incoming traces. -/
structure Pair (D : Zone) (a b : Plane → ℝ) (s : ℝ) : Prop where
  smoothP : COn 1 a D.set
  smoothQ : COn 1 b D.set
  nnP : ∀ z ∈ D.set, 0 ≤ a z
  nnQ : ∀ z ∈ D.set, 0 ≤ b z
  initP : ∀ z ∈ D.set, z.1 = D.start z.2 → a z ≤ s
  initQ : ∀ z ∈ D.set, z.2 = D.start z.1 → b z ≤ s

variable {s : ℝ}

lemma Pair.cut (h : D.Pair a b s) (hz : z ∈ D.set) :
    (D.cut z).Pair a b s where
  smoothP _ hx := h.smoothP _ (cut_subset hz hx)
  smoothQ _ hx := h.smoothQ _ (cut_subset hz hx)
  nnP _ hx := h.nnP _ (cut_subset hz hx)
  nnQ _ hx := h.nnQ _ (cut_subset hz hx)
  initP _ hx := h.initP _ (cut_subset hz hx)
  initQ _ hx := h.initQ _ (cut_subset hz hx)

lemma Pair.swap (h : D.Pair a b s) :
    D.swap.Pair (b ∘ Prod.swap) (a ∘ Prod.swap) s where
  smoothP := smooth_swap h.smoothQ
  smoothQ := smooth_swap h.smoothP
  nnP _ hx := h.nnQ _ (mem_swap' hx)
  nnQ _ hx := h.nnP _ (mem_swap' hx)
  initP _ hx := h.initQ _ (mem_swap' hx)
  initQ _ hx := h.initP _ (mem_swap' hx)

lemma Pair.nonneg (h : D.Pair a b s) (hD : D.Valid) : 0 ≤ s := by
  have hz := hD.start_p (right_mem_Icc.mpr hD.2)
  exact (h.nnP _ hz).trans (h.initP _ hz rfl)

private lemma damp_nn (φ : Plane → ℝ) (ha : 0 ≤ a z) : 0 ≤ damp φ a z :=
  mul_nonneg (Real.exp_pos _).le ha

private lemma damp_le {φ : Plane → ℝ} (ha : 0 ≤ a z) (hφ : 0 ≤ φ z) :
    damp φ a z ≤ a z :=
  mul_le_of_le_one_left ha (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hφ))

private lemma Pair.damped (h : D.Pair a b s)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hn : ∀ z ∈ D.set, 0 ≤ φ z) :
    D.Pair (damp φ a) (damp φ b) s where
  smoothP := smooth_damp hφ h.smoothP
  smoothQ := smooth_damp hφ h.smoothQ
  nnP _ hz := damp_nn _ (h.nnP _ hz)
  nnQ _ hz := damp_nn _ (h.nnQ _ hz)
  initP _ hz he := (damp_le (h.nnP _ hz) (hn _ hz)).trans (h.initP _ hz he)
  initQ _ hz he := (damp_le (h.nnQ _ hz) (hn _ hz)).trans (h.initQ _ hz he)

private lemma decay_right (l r : ℝ) :
    ∫ x in l..r, Real.exp ((x-r)/8) ≤ 8 := by
  have hd (x : ℝ) : HasDerivAt (fun t => 8 * Real.exp ((t-r)/8)) (Real.exp ((x-r)/8)) x :=
    ((((hasDerivAt_id' x).sub_const r).div_const 8).exp.const_mul 8).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    sub_self, zero_div, Real.exp_zero, mul_one]
  exact sub_le_self _ (by positivity)

private lemma decay_left (l r : ℝ) :
    ∫ x in l..r, Real.exp ((l-x)/8) ≤ 8 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x => Real.exp (x/8)), sub_self]
  simpa only [sub_zero] using decay_right (l-r) 0

private lemma tilt_bound {l r : ℝ} (hlr : l ≤ r) (hs : 0 ≤ s)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume l r)
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∫ x in l..r, g x ≤ 8)
    (hf : ∀ x ∈ Icc l r, f x ≤ g x * s) :
    ∫ x in l..r, f x ≤ 8*s := by
  refine (intervalIntegral.integral_mono_on hlr hi
    ((hc.intervalIntegrable _ _).mul_const _) hf).trans ?_
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_mul_of_nonneg_right hg hs

def DivSmall (D : Zone) (a b : Plane → ℝ) : Prop :=
  ∀ z ∈ D.set, dp a z + dq b z ≤ (a z + b z)/8

/-- The linear tilt `φ` achieves both nonpositive divergence for the
rescaled flux and bounded total weight on each initial edge. -/
lemma Pair.flux_p (h : D.Pair a b s) (hD : D.Valid)
    (hd : D.DivSmall a b) :
    ∫ q in D.start D.pEnd..D.qEnd, fast (D.pEnd, q) * a (D.pEnd, q) ≤ 16*s := by
  let φ (z : Plane) := (z.1 + 2*z.2 + D.pEnd)/8
  have hφ : ContDiff ℝ 1 φ := by unfold φ; fun_prop
  have hφp (p q : ℝ) : HasDerivAt (fun t => φ (t, q)) (1/8) p :=
    (((hasDerivAt_id' p).add_const (2*q)).add_const D.pEnd).div_const 8
  have hφq (p q : ℝ) : HasDerivAt (fun t => φ (p, t)) (2/8) q := by
    simpa only [mul_one] using!
      ((((hasDerivAt_id' q).const_mul 2).const_add p).add_const D.pEnd).div_const 8
  have hdiv : ∀ z ∈ D.set, dp (damp φ a) z + dq (damp φ b) z ≤ 0 := by
    intro z hz
    rw [dp_damp hφ (h.smoothP _ hz) (hφp ..), dq_damp hφ (h.smoothQ _ hz) (hφq ..),
      ← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    linarith only [hd z hz, h.nnQ z hz]
  have ha := smooth_damp hφ h.smoothP
  have hb := smooth_damp hφ h.smoothQ
  have he := hD.div_le ha hb hdiv
  have hq : 0 ≤ ∫ p in D.start D.qEnd..D.pEnd, damp φ b (p, D.qEnd) :=
    intervalIntegral.integral_nonneg hD.1 (fun _ hp => damp_nn _ (h.nnQ _ (hD.end_q hp)))
  have eq (q) : fast (D.pEnd, q) * a (D.pEnd, q) = damp φ a (D.pEnd, q) := by
    unfold fast damp φ
    dsimp only
    rw [show -(D.pEnd+q)/4 = -((D.pEnd+2*q+D.pEnd)/8) by ring]
  -- Bound incoming fluxes.
  simp_rw [eq]
  rw [show 16*s = 8*s + 8*s by ring]
  refine ((le_add_of_nonneg_right hq).trans he).trans (add_le_add ?_ ?_)
  · refine tilt_bound hD.2 (h.nonneg hD) (hD.ii_start_p ha.continuousOn)
      (by fun_prop) (decay_left ..) (fun q hq' => ?_)
    have hz := hD.start_p hq'
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (h.initP _ hz rfl)
      (h.nnP _ hz) (Real.exp_pos _).le
    dsimp only [φ]
    have h₁ := sum_nonneg hz
    have h₂ := sum_nonneg (hD.end_p (left_mem_Icc.mpr hD.2))
    dsimp only at h₁ h₂
    linarith only [h₁, h₂]
  · refine tilt_bound hD.1 (h.nonneg hD) (hD.ii_start_q hb.continuousOn)
      (by fun_prop) (decay_right ..) (fun p hp => ?_)
    have hz := hD.start_q hp
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (h.initQ _ hz rfl)
      (h.nnQ _ hz) (Real.exp_pos _).le
    dsimp only [φ]
    have h₁ := sum_nonneg hz
    dsimp only at h₁
    linarith only [h₁]

lemma Pair.divSmall_swap (h : D.Pair a b s) (hd : D.DivSmall a b) :
    D.swap.DivSmall (b ∘ Prod.swap) (a ∘ Prod.swap) := by
  intro z hz
  have hz' := mem_swap' hz
  rw [dp_swap (h.smoothQ _ hz'), dq_swap (h.smoothP _ hz'), Function.comp_apply,
    Function.comp_apply, add_comm, add_comm (b _)]
  exact hd _ hz'

lemma Pair.flux_q (h : D.Pair a b s) (hD : D.Valid)
    (hd : D.DivSmall a b) :
    ∫ p in D.start D.qEnd..D.pEnd, fast (p, D.qEnd) * b (p, D.qEnd) ≤ 16*s := by
  simp_rw [← show ∀ p, fast (D.qEnd, p) = fast (p, D.qEnd) from
    fun p => fast_swap (p, D.qEnd)]
  exact h.swap.flux_p hD.swap (h.divSmall_swap hd)

/-! ### From flux to point bounds

`Pair.step_q`: to control a lower energy with a transport inequality,
integrate the fast-weighted high energy on the characteristic, made final
for a cut zone.

`normalized_point`: the two-level estimate in its simple form. First
bound `d` as above. To control `c`, absorb the interaction with `d` by
subtracting a bounded correction involving the potential, then apply
the symmetric `step_p`.

In `two_level`, to get rid of self-interaction terms we use a common
exponential damping, with the same potential.
-/

variable {c d : Plane → ℝ} {K : ℝ}

private lemma Pair.step_q (h : D.Pair a b s) (hd : D.DivSmall a b)
    (hc : COn 1 c D.set) (h₀ : ∀ z ∈ D.set, z.2 = D.start z.1 → c z ≤ s)
    (hK : 0 ≤ K) (hdc : ∀ z ∈ D.set, dq c z ≤ K * (fast z * a z))
    {z : Plane} (hz : z ∈ D.set) :
    c z ≤ (16*K+1)*s := by
  have he := hz.2.1
  have ht := cut_valid hz
  have hm : MapsTo (fun q => (z.1, q)) (Icc (D.start z.1) z.2) D.set :=
    fun _ hq => cut_subset hz (ht.end_p hq)
  have e := ht.ftc_q (fun _ hy => hc _ (cut_subset hz hy))
    (right_mem_Icc.mpr ht.1)
  change (∫ q in D.start z.1..z.2, dq c (z.1, q)) = c z - c (z.1, D.start z.1) at e
  rw [show (16*K+1)*s = K*(16*s)+s by ring,
    ← sub_add_cancel (c z) (c (z.1, D.start z.1)), ← e]
  refine add_le_add ?_ (h₀ _ (hm (left_mem_Icc.mpr he)) rfl)
  have hf := (h.cut hz).flux_p ht (fun _ hy => hd _ (cut_subset hz hy))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hK)
  rw [← intervalIntegral.integral_const_mul]
  have hi (f : Plane → ℝ) (hf : ContinuousOn f D.set) :
      IntervalIntegrable (fun q => f (z.1, q)) volume (D.start z.1) z.2 :=
    (hf.comp (continuous_const.prodMk continuous_id').continuousOn hm).intervalIntegrable_of_Icc he
  exact intervalIntegral.integral_mono_on he
    (hi _ (cont_dq hc))
    ((hi _ (continuous_fast.continuousOn.mul h.smoothP.continuousOn)).const_mul K)
    (fun _ hq => hdc _ (hm hq))

private lemma Pair.step_p (h : D.Pair a b s) (hd : D.DivSmall a b)
    (hc : COn 1 c D.set) (h₀ : ∀ z ∈ D.set, z.1 = D.start z.2 → c z ≤ s)
    (hK : 0 ≤ K) (hdc : ∀ z ∈ D.set, dp c z ≤ K * (fast z * b z))
    {z : Plane} (hz : z ∈ D.set) :
    c z ≤ (16*K+1)*s := by
  refine h.swap.step_q (h.divSmall_swap hd) (smooth_swap hc)
    (fun _ hy => h₀ _ (mem_swap' hy)) hK ?_ (mem_swap.mpr hz)
  intro y hy
  rw [dq_swap (hc _ (mem_swap' hy)), ← fast_swap y]
  exact hdc _ (mem_swap' hy)

/-- Additional weight, integrable in p but not necessarily in q. -/
def slow (z : Plane) : ℝ := fast z + Real.exp (3*z.1/2)

lemma fast_le_slow (z : Plane) : fast z ≤ slow z :=
  le_add_of_nonneg_right (Real.exp_pos _).le

lemma slow_pos (z : Plane) : 0 < slow z := (fast_pos _).trans_le (fast_le_slow _)

/-- Its derivatives are the slow weight in p, the fast weight in q.
Globally bounded on the region of interest (p bounded above). -/
private def potential (z : Plane) : ℝ :=
  4 - 4 * fast z + 2/3 * Real.exp (3*z.1/2)

private lemma smooth_potential : ContDiff ℝ 1 potential := by
  unfold potential fast
  fun_prop

private lemma potential_nn (hz : z ∈ D.set) : 0 ≤ potential z :=
  add_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (by norm_num) (fast_le hz)))
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)

private lemma potential_le {M : ℝ} (hz : z.1 ≤ M) :
    potential z ≤ 4 + 2/3 * Real.exp (3*M/2) :=
  add_le_add (sub_le_self _ (mul_nonneg (by norm_num) (fast_pos _).le))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr)) (by norm_num))

private lemma potential_fast {f : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f 1 x) :
    HasDerivAt (fun t => 4 - 4 * Real.exp (-f t/4)) (Real.exp (-f x/4)) x :=
  (((hf.fun_neg.div_const 4).exp.const_mul 4).const_sub 4).congr_deriv (by ring)

private lemma potential_p (p q : ℝ) :
    HasDerivAt (fun t => potential (t, q)) (slow (p, q)) p := by
  have h : HasDerivAt (fun t => 2/3 * Real.exp (3*t/2)) (Real.exp (3*p/2)) p :=
    ((((hasDerivAt_id' p).const_mul 3).div_const 2).exp.const_mul (2/3)).congr_deriv (by ring)
  exact (potential_fast ((hasDerivAt_id' p).add_const q)).add h

private lemma potential_q (p q : ℝ) :
    HasDerivAt (fun t => potential (p, t)) (fast (p, q)) q :=
  (potential_fast ((hasDerivAt_id' q).const_add p)).add_const (2/3 * Real.exp (3*p/2))

private lemma normalized_point
    (h : D.Pair a b s) (l : D.Pair c d s) (hK : 0 ≤ K)
    (hd : D.DivSmall a b)
    (hp : ∀ z ∈ D.set, dp c z ≤ K * (fast z * b z) + (K * d z) * slow z)
    (hq : ∀ z ∈ D.set, dq d z ≤ K * (fast z * a z))
    (hz : z ∈ D.set) :
    c z + d z ≤ (16*K+1) * s * (2 + K * potential z) := by
  let r := (16*K+1) * s
  have hb (x : Plane) (hx : x ∈ D.set) : d x ≤ r :=
    h.step_q hd l.smoothQ l.initQ hK hq hx
  have hr : 0 ≤ r := (l.nnQ _ hz).trans (hb _ hz)
  let e (x : Plane) := c x - (K*r) * potential x
  have he : COn 1 e D.set :=
    fun _ hx => (l.smoothP _ hx).sub (contDiffAt_const.mul smooth_potential.contDiffAt)
  have he₀ (x : Plane) (hx : x ∈ D.set) (hx' : x.1 = D.start x.2) : e x ≤ s :=
    (sub_le_self _ (mul_nonneg (mul_nonneg hK hr) (potential_nn hx))).trans (l.initP _ hx hx')
  have hea : e z ≤ r := by
    apply h.step_p hd he he₀ hK _ hz
    intro x hx
    have hder : dp e x = dp c x - (K*r) * slow x :=
      (hd_p (he _ hx)).unique
        ((hd_p (l.smoothP _ hx)).sub ((potential_p ..).const_mul _))
    rw [hder]
    exact sub_le_iff_le_add.mpr ((hp _ hx).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ hx) hK) (slow_pos _).le)))
  have hca : c z ≤ r + K*r * potential z := sub_le_iff_le_add.mp hea
  exact (add_le_add hca (hb _ hz)).trans (by dsimp only [r]; exact le_of_eq (by ring))

def factor (K M : ℝ) : ℝ :=
  let t := K * (4 + 2/3 * Real.exp (3*M/2))
  Real.exp t * (16*K+1) * (2+t)

/-- Two-level flux estimate.

`a,b` represent high energies. `c,d` (one fewer angular derivative)
admit separate transport inequalities. The slow weight is allowed
in the first direction, and no pointwise control of `a,b` is needed
to get pointwise control of `c,d`. -/
lemma two_level
    (h : D.Pair a b s) (l : D.Pair c d s) (hK : 0 ≤ K)
    (hdiv : ∀ z ∈ D.set, dp a z + dq b z ≤
      K * (slow z * a z + fast z * b z) + (a z + b z)/8)
    (hp : ∀ z ∈ D.set, dp c z ≤ K * (fast z * b z + slow z * (c z + d z)))
    (hq : ∀ z ∈ D.set, dq d z ≤ K * (fast z * (a z + d z)))
    (hz : z ∈ D.set) {M : ℝ} (hM : z.1 ≤ M) :
    c z + d z ≤ factor K M * s := by
  let φ (z : Plane) := K * potential z
  have hφ : ContDiff ℝ 1 φ := contDiff_const.mul smooth_potential
  have hn (z : Plane) (hz : z ∈ D.set) : 0 ≤ φ z := mul_nonneg hK (potential_nn hz)
  have hsum : damp φ c z + damp φ d z ≤ (16*K+1) * s * (2 + φ z) := by
    refine normalized_point (h.damped hφ hn) (l.damped hφ hn) hK ?_ ?_ ?_ hz
    · intro x hx
      rw [dp_damp hφ (h.smoothP _ hx) ((potential_p ..).const_mul K),
        dq_damp hφ (h.smoothQ _ hx) ((potential_q ..).const_mul K)]
      unfold damp
      linear_combination (Real.exp (-φ x)) * (hdiv x hx)
    · intro x hx
      rw [dp_damp hφ (l.smoothP _ hx) ((potential_p ..).const_mul K)]
      unfold damp
      linear_combination (Real.exp (-φ x)) * (hp x hx)
    · intro x hx
      rw [dq_damp hφ (l.smoothQ _ hx) ((potential_q ..).const_mul K)]
      unfold damp
      linear_combination (Real.exp (-φ x)) * (hq x hx)
  have hs := (h.cut hz).nonneg (cut_valid hz)
  rw [damp, damp, ← mul_add, Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hsum
  have hle := mul_le_mul_of_nonneg_left (potential_le hM) hK
  change φ z ≤ _ at hle
  refine hsum.trans (le_trans (mul_le_mul (Real.exp_le_exp.mpr hle)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) (by positivity))
    ?_ (Real.exp_pos _).le) (le_of_eq ?_))
  · have := hn z hz
    positivity
  · unfold factor
    dsimp only
    ring

/-! ### Homogeneous uniqueness -/

private lemma Pair.zero_p (h : D.Pair a b 0)
    (hw : D.tri = false → 0 < D.qEnd)
    (hd : D.DivSmall a b) (hz : z ∈ D.set) : a z = 0 := by
  apply le_antisymm _ (h.nnP _ hz)
  by_cases he : z.1 = D.start z.2
  · exact h.initP _ hz he
  have hgap : D.start z.1 < D.qEnd := by
    cases htri : D.tri
    · simpa [start, htri] using hw htri
    · have hp := lt_of_le_of_ne hz.1.1 (Ne.symm he)
      simp only [start, htri, ite_true] at hp ⊢
      exact (neg_lt.mp hp).trans_le hz.2.2
  have hm (q : ℝ) (hq : q ∈ Icc (D.start z.1) D.qEnd) : (z.1, q) ∈ D.set :=
    slice_p.mpr ⟨p_range hz, hq⟩
  have hcut := hm _ (right_mem_Icc.mpr hgap.le)
  have hi : ∫ q in D.start z.1..D.qEnd, fast (z.1, q) * a (z.1, q) ≤ 0 := by
    simpa only [mul_zero] using! (h.cut hcut).flux_p (cut_valid hcut)
      (fun _ hx => hd _ (cut_subset hcut hx))
  by_contra! hpos
  apply not_lt.mpr hi
  exact intervalIntegral.integral_pos hgap
    ((continuous_fast.continuousOn.mul h.smoothP.continuousOn).comp
      (continuous_const.prodMk continuous_id').continuousOn hm)
    (fun _ hq => mul_nonneg (fast_pos _).le (h.nnP _ (hm _ ⟨hq.1.le, hq.2⟩)))
    ⟨_, hz.2, mul_pos (fast_pos _) hpos⟩

lemma Pair.zero (h : D.Pair a b 0)
    (hw : D.tri = false → 0 < D.pEnd ∧ 0 < D.qEnd)
    (hd : ∀ z ∈ D.set, dp a z + dq b z ≤ K * (a z + b z))
    (hz : z ∈ D.set) : a z = 0 ∧ b z = 0 := by
  let φ (z : Plane) := |K| * (z.1 + z.2)
  have hφ : ContDiff ℝ 1 φ := contDiff_const.mul (contDiff_fst.add contDiff_snd)
  have h' := h.damped hφ (fun _ hx => mul_nonneg (abs_nonneg _) (sum_nonneg hx))
  have hd' : D.DivSmall (damp φ a) (damp φ b) := by
    intro x hx
    apply le_trans _ (div_nonneg (add_nonneg (h'.nnP _ hx) (h'.nnQ _ hx)) (by norm_num))
    rw [dp_damp hφ (h.smoothP _ hx) (((hasDerivAt_id' _).add_const x.2).const_mul |K|),
      dq_damp hφ (h.smoothQ _ hx) (((hasDerivAt_id' _).const_add x.1).const_mul |K|),
      ← mul_add, mul_one, ← add_sub_add_comm, ← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    exact sub_nonpos.mpr ((hd _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (add_nonneg (h.nnP _ hx) (h.nnQ _ hx))))
  have ha := h'.zero_p (fun e => (hw e).2) hd' hz
  have hb : damp φ b z = 0 :=
    h'.swap.zero_p (fun e => (hw e).1) (h'.divSmall_swap hd') (mem_swap.mpr hz)
  simpa [damp] using And.intro ha hb

end Zone
end Char
end Global.Q
end

/-!
## Angular integration, and flux uniqueness
-/

section
namespace Global.Q

namespace Char

open Set MeasureTheory
open scoped Quaternion

def sphere : Set ℍ[ℝ] := {g | ‖g‖ = 1}

lemma compact_sphere : IsCompact sphere := by
  simpa [sphere, Metric.sphere] using isCompact_sphere (0 : ℍ[ℝ]) 1

scoped instance : MeasurableSpace ℍ[ℝ] := borel _
scoped instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-- Round area, transported into quaternion space. -/
def σ : Measure ℍ[ℝ] := (area 4).map quatCoord.symm

instance : IsFiniteMeasure σ := by unfold σ; infer_instance

private lemma coord_emb : MeasurableEmbedding quatCoord.symm :=
  quatCoord.symm.continuous.measurableEmbedding quatCoord.symm.injective

private lemma coord_sphere : MapsTo quatCoord.symm (shell 4) sphere :=
  fun _ hv => (norm_quatCoord_symm _).trans hv

lemma ae_sphere : ∀ᵐ g ∂σ, g ∈ sphere :=
  coord_emb.ae_map_iff.mpr ((ae_area 4).mono (fun _ hv => coord_sphere hv))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_σ (f : ℍ[ℝ] → E) :
    ∫ g, f g ∂σ = ∫ v, f (quatCoord.symm v) ∂(area 4) :=
  coord_emb.integral_map _

omit [NormedSpace ℝ E] in
lemma integrable_σ {f : ℍ[ℝ] → E} (hf : ContinuousOn f sphere) : Integrable f σ := by
  rw [← Measure.restrict_eq_self_of_ae_mem ae_sphere]
  exact hf.integrableOn_compact compact_sphere

lemma zero_σ {f : ℍ[ℝ] → ℝ} (hf : ContinuousOn f sphere) (hn : ∀ g ∈ sphere, 0 ≤ f g)
    (hi : ∫ g, f g ∂σ = 0)
    {g : ℍ[ℝ]} (hg : g ∈ sphere) : f g = 0 := by
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_sphere.mono (fun _ hx => hn _ hx)) (integrable_σ hf)).mp hi
  have hv : quatCoord g ∈ shell 4 := (len_quatCoord g).trans hg
  have h : EqOn (f ∘ quatCoord.symm) (fun _ => 0) (shell 4) :=
    eqOn_of_ae_area (hf.comp quatCoord.symm.continuous.continuousOn coord_sphere)
      continuousOn_const (coord_emb.ae_map_iff.mp hae)
  simpa using h hv

lemma mul_sphere {g h : ℍ[ℝ]} (hg : g ∈ sphere) (hh : h ∈ sphere) : g * h ∈ sphere :=
  (norm_mul _ _).trans ((congrArg₂ (· * ·) hg hh).trans (one_mul _))

lemma integral_mul_right (f : ℍ[ℝ] → E) {h : ℍ[ℝ]} (hh : h ∈ sphere) :
    ∫ g, f (g * h) ∂σ = ∫ g, f g ∂σ := by
  let M := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip h
  let U := quatCoord.toContinuousLinearMap.comp (M.comp quatCoord.symm.toContinuousLinearMap)
  have hU (x) : len (U x) = len x := by
    change len (quatCoord (quatCoord.symm x * h)) = _
    rw [len_quatCoord, norm_mul, hh, mul_one, norm_quatCoord_symm]
  rw [integral_σ, integral_σ, ← integral_area_comp U hU (fun v => f (quatCoord.symm v))]
  have e (v) : quatCoord.symm (U v) = quatCoord.symm v * h :=
    quatCoord.symm_apply_apply _
  simp only [e]

/-- Angular integral at fixed planar coordinates. -/
def avg (f : Shell → E) (z : Plane) : E :=
  ∫ g, f (z, g) ∂σ

variable {s : Set Plane} {z : Plane} {a b : Shell → ℝ} {f : Shell → E}

lemma avg_roll (f : Shell → E) (z : Plane) (i : Fin 3) (t : ℝ) :
    avg (fun x => f (roll i t x)) z = avg f z :=
  integral_mul_right (fun g => f (z, g)) (norm_turn i t)

omit [NormedSpace ℝ E] in
lemma continuous_slice (hf : ContinuousOn f (tube s)) (hz : z ∈ s) :
    ContinuousOn (fun g => f (z, g)) sphere :=
  hf.comp (continuous_const.prodMk continuous_id').continuousOn (fun _ hg => ⟨hz, hg⟩)

omit [NormedSpace ℝ E] in
lemma int_slice (hf : ContinuousOn f (tube s)) (hz : z ∈ s) :
    Integrable (fun g => f (z, g)) σ :=
  integrable_σ (continuous_slice hf hz)

private lemma intJet_slice [CompleteSpace E] {k : ℕ∞} (hf : COn k f (tube s)) (hz : z ∈ s) :
    IntJet k σ (fun p g => f (p, g)) z :=
  intJet_compact_measure compact_sphere ae_sphere (fun _ hg => hf _ ⟨hz, hg⟩)

lemma smooth_avg [CompleteSpace E] {k : ℕ∞} (hf : COn k f (tube s)) :
    COn k (avg f) s :=
  fun _ hz => (intJet_slice hf hz).reg

lemma pd_avg [CompleteSpace E] (hf : COn 1 f (tube s)) (hz : z ∈ s)
    (i : Unit ⊕ Unit) :
    pd i (avg f) z = avg (pd (Sum.inl i) f) z :=
  ((intJet_slice hf hz).pds [i] (by simp)).trans (integral_congr_ae
    (ae_sphere.mono (fun g hg => (pd_inl i (hf (z, g) ⟨hz, hg⟩).diff1).symm)))

lemma dp_avg (ha : COn 1 a (tube s)) (hz : z ∈ s) :
    dp (avg a) z = avg (du a) z :=
  pd_avg ha hz (Sum.inl ())

lemma dq_avg (ha : COn 1 a (tube s)) (hz : z ∈ s) :
    dq (avg a) z = avg (dy a) z :=
  pd_avg ha hz (Sum.inr ())

lemma avg_dang [CompleteSpace E] (hf : COn 1 f (tube s)) (hz : z ∈ s) (i : Fin 3) :
    avg (dang i f) z = 0 := by
  let F (t : ℝ) (g : ℍ[ℝ]) := f (roll i t (z, g))
  have h : IntJet 1 σ F 0 := by
    refine intJet_compact_measure compact_sphere ae_sphere (fun g hg => ?_)
    refine (hf (roll i 0 (z, g)) (roll_mem i 0 ⟨hz, hg⟩)).comp (0, g) ?_
    exact (contDiff_roll i).contDiffAt.comp _ (contDiffAt_fst.prodMk
      (contDiffAt_const.prodMk contDiffAt_snd))
  have e := h.pds [()] (by simp)
  rw [show (fun t => ∫ g, F t g ∂σ) = fun _ => avg f z from funext (avg_roll f z i),
      pds_const_of_ne_nil _ (by simp)] at e
  refine Eq.trans (integral_congr_ae ?_) e.symm
  exact ae_sphere.mono (fun g hg => (hasDerivAt_roll_zero i (hf (z, g) ⟨hz, hg⟩).diff1).deriv.symm)

lemma avg_nonneg (ha : ∀ g ∈ sphere, 0 ≤ a (z, g)) : 0 ≤ avg a z :=
  integral_nonneg_of_ae (ae_sphere.mono ha)

lemma avg_zero (ha : ∀ g ∈ sphere, a (z, g) = 0) : avg a z = 0 :=
  (integral_congr_ae (ae_sphere.mono ha)).trans (integral_zero ..)

lemma zero_of_avg (ha : ContinuousOn a (tube s)) (hz : z ∈ s)
    (hn : ∀ g ∈ sphere, 0 ≤ a (z, g))
    (he : avg a z = 0) {g : ℍ[ℝ]} (hg : g ∈ sphere) : a (z, g) = 0 :=
  zero_σ (continuous_slice ha hz) hn he hg

lemma cont_du (hf : COn 1 f (tube s)) : ContinuousOn (du f) (tube s) :=
  (hf.pd (Sum.inl (Sum.inl ())) (by simp : (0 : ℕ∞)+1 ≤ 1)).continuousOn

lemma cont_dy (hf : COn 1 f (tube s)) : ContinuousOn (dy f) (tube s) :=
  (hf.pd (Sum.inl (Sum.inr ())) (by simp : (0 : ℕ∞)+1 ≤ 1)).continuousOn

lemma cont_dang (hf : COn 1 f (tube s)) (i : Fin 3) :
    ContinuousOn (dang i f) (tube s) :=
  fun _ hx => ((hf _ hx).dang i (by simp : (0 : ℕ∞)+1 ≤ 1)).continuousAt.continuousWithinAt

lemma avg_div (ha : COn 1 a (tube s)) (hb : COn 1 b (tube s))
    {q : Fin 3 → Shell → ℝ} (hq : ∀ i, COn 1 (q i) (tube s))
    (hz : z ∈ s) {C : ℝ}
    (hd : ∀ g ∈ sphere, |du a (z, g) - dy b (z, g) + ∑ i, dang i (q i) (z, g)| ≤
      C * (a (z, g) + b (z, g))) :
    |dp (avg a) z - dq (avg b) z| ≤ C * (avg a z + avg b z) := by
  have h₁ := int_slice (cont_du ha) hz
  have h₂ := int_slice (cont_dy hb) hz
  have hi (i) := int_slice (cont_dang (hq i) i) hz
  have hj : Integrable (fun g => ∑ i, dang i (q i) (z, g)) σ :=
    integrable_finsetSum _ (fun i _ => hi i)
  have he : ∫ g, ∑ i, dang i (q i) (z, g) ∂σ = 0 := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_eq_zero fun i _ => avg_dang (hq i) hz i
  rw [dp_avg ha hz, dq_avg hb hz]
  unfold avg
  rw [← integral_sub h₁ h₂, ← integral_add (int_slice ha.continuousOn hz)
    (int_slice hb.continuousOn hz), ← integral_const_mul]
  conv_lhs =>
    arg 1
    rw [← add_zero (∫ g, du a (z, g) - dy b (z, g) ∂σ), ← he,
      ← integral_add (h₁.sub' h₂) hj]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ?_ (ae_sphere.mono hd)
  exact ((int_slice ha.continuousOn hz).add (int_slice hb.continuousOn hz)).const_mul C

/-- Homogeneous flux uniqueness in reparametrized coordinates.
Angular integration first (`avg_div`); transform the averaged flux
by the cofactor matrix (up to sign) and apply the planar result (`Zone.Pair.zero`).
The absolute value in `hdiv` lets us handle both time orientations. -/
lemma zero_chart (D : Zone) {e : ℝ} (he : |e| = 1)
    (hw : D.tri = false → 0 < D.pEnd ∧ 0 < D.qEnd)
    (u y v : ℝ → ℝ) (T : Plane → Plane) (hT : T = fun z => (u z.1, y z.2))
    (hm : MapsTo T D.set s)
    (hr : ∀ z ∈ D.set, CAt 1 u z.1 ∧ CAt 1 y z.2 ∧ CAt 1 v z.2)
    (hd : ∀ z ∈ D.set, HasDerivAt u e z.1 ∧ HasDerivAt y (-(e*v z.2)) z.2 ∧ 0 < v z.2)
    (ha : COn 1 a (tube s)) (hb : COn 1 b (tube s))
    {q : Fin 3 → Shell → ℝ} (hq : ∀ i, COn 1 (q i) (tube s))
    (hn : ∀ x ∈ tube s, 0 ≤ a x ∧ 0 ≤ b x)
    (hdiv : ∀ k : Set Shell, IsCompact k → k ⊆ tube s →
      ∃ C : ℝ, ∀ x ∈ k, |du a x - dy b x + ∑ i, dang i (q i) x| ≤ C * (a x + b x))
    (ho : ∀ z ∈ D.set, z.1 = D.start z.2 → ∀ g ∈ sphere, a (T z, g) = 0)
    (hi : ∀ z ∈ D.set, z.2 = D.start z.1 → ∀ g ∈ sphere, b (T z, g) = 0) :
    ∀ z ∈ D.set, ∀ g ∈ sphere, a (T z, g) = 0 ∧ b (T z, g) = 0 := by
  let c (z : Plane) := v z.2 * avg a (T z)
  let d := fun z => avg b (T z)
  have hv (z : Plane) (hz : z ∈ D.set) := (hd z hz).2.2
  have hna (z) (hz : z ∈ D.set) (g) (hg : g ∈ sphere) : 0 ≤ a (T z, g) :=
    (hn (T z, g) ⟨hm hz, hg⟩).1
  have hnb (z) (hz : z ∈ D.set) (g) (hg : g ∈ sphere) : 0 ≤ b (T z, g) :=
    (hn (T z, g) ⟨hm hz, hg⟩).2
  have hs : COn 1 T D.set := by
    rw [hT]
    exact fun z hz => ((hr z hz).1.comp z contDiffAt_fst).prodMk
      ((hr z hz).2.1.comp z contDiffAt_snd)
  have hv' : COn 1 (fun z => v z.2) D.set :=
    fun z hz => (hr z hz).2.2.comp z contDiffAt_snd
  have hp : D.Pair c d 0 := {
    smoothP z hz := (hv' _ hz).mul ((smooth_avg ha _ (hm hz)).comp z (hs _ hz))
    smoothQ z hz := (smooth_avg hb _ (hm hz)).comp z (hs _ hz)
    nnP z hz := mul_nonneg (hv _ hz).le (avg_nonneg (hna _ hz))
    nnQ z hz := avg_nonneg (hnb _ hz)
    initP z hz he := by simp only [c, avg_zero (ho z hz he), mul_zero, le_refl]
    initQ z hz he := (avg_zero (hi z hz he)).le
  }
  obtain ⟨C, hC⟩ := hdiv _ (isCompact_tube (D.compact.image_of_continuousOn hs.continuousOn))
    (tube_mono hm.image_subset)
  obtain ⟨M, hM⟩ := (D.compact.image_of_continuousOn hv'.continuousOn).bddAbove
  have cp (z) (hz : z ∈ D.set) : dp c z = v z.2 * (dp (avg a) (T z) * e) := by
    subst T
    exact (hd_p (hp.smoothP _ hz)).unique
      (((hd_p (smooth_avg ha _ (hm hz))).comp z.1 (hd z hz).1).const_mul (v z.2))
  have dq' (z) (hz : z ∈ D.set) :
      dq d z = dq (avg b) (T z) * (-(e*v z.2)) := by
    subst T
    exact (hd_q (hp.smoothQ _ hz)).unique
      ((hd_q (smooth_avg hb _ (hm hz))).comp z.2 (hd z hz).2.1)
  have hdc (z) (hz : z ∈ D.set) :
      dp c z + dq d z ≤ |C| * max 1 M * (c z + d z) := by
    have hi := avg_div ha hb hq (hm hz)
      (fun g hg => hC (T z, g) ⟨⟨z, hz, rfl⟩, hg⟩)
    have he' (r : ℝ) : e*r ≤ |r| :=
      (le_abs_self _).trans_eq (by rw [abs_mul, he, one_mul])
    have hn' := add_nonneg (avg_nonneg (hna _ hz)) (avg_nonneg (hnb _ hz))
    have hm' : v z.2 ≤ max 1 M := le_max_of_le_right (hM ⟨z, hz, rfl⟩)
    rw [cp z hz, dq' z hz]
    calc
      _ = v z.2 * (e * (dp (avg a) (T z) - dq (avg b) (T z))) := by ring
      _ ≤ v z.2 * (|C| * (avg a (T z) + avg b (T z))) :=
        mul_le_mul_of_nonneg_left (((he' _).trans hi).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) hn')) (hv _ hz).le
      _ = |C| * (1 * c z + v z.2 * d z) := by dsimp only [c, d]; ring
      _ ≤ _ := by
        rw [mul_assoc, mul_add (max 1 M)]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left ..) (hp.nnP _ hz))
          (mul_le_mul_of_nonneg_right hm' (hp.nnQ _ hz))) (abs_nonneg _)
  intro z hz g hg
  obtain ⟨hc, hd⟩ := hp.zero hw hdc hz
  exact ⟨zero_of_avg ha.continuousOn (hm hz) (hna _ hz)
    ((mul_eq_zero.mp hc).resolve_left (hv _ hz).ne') hg,
    zero_of_avg hb.continuousOn (hm hz) (hnb _ hz) hd hg⟩

end Char
end Global.Q
end

/-!
## Characteristic energy identities: principal part

Bundle the angular coefficients as a symbol. The associated
symmetric form has a vanishing second diagonal block.
-/

section
namespace Global.Q

namespace Char

/-! ### Bilinear helpers -/

section Bi
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Continuous bilinear operation. -/
def Bi (B : E → F → G) : Prop :=
  ∃ L : E →L[ℝ] F →L[ℝ] G, B = fun x y => L x y

namespace Bi

variable {B : E → F → G}

lemma of [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : IsBilinearMap ℝ B) :
    Bi B :=
  ⟨LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp h.toLinearMap), rfl⟩

lemma cAt (h : Bi B) {f : H → E} {g : H → F} {k x} (hf : CAt k f x) (hg : CAt k g x) :
    CAt k (fun x => B (f x) (g x)) x := by
  obtain ⟨L, rfl⟩ := h
  exact (hf.clm L).clm_apply hg

lemma contDiff (h : Bi B) {n} : ContDiff ℝ n (fun z : E × F => B z.1 z.2) := by
  obtain ⟨L, rfl⟩ := h
  exact (L.contDiff.comp contDiff_fst).clm_apply contDiff_snd

lemma deriv (h : Bi B) {f : ℝ → E} {g : ℝ → F} {f' g' x}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => B (f t) (g t)) (B f' (g x) + B (f x) g') x := by
  obtain ⟨L, rfl⟩ := h
  exact (L.hasFDerivAt.comp_hasDerivAt x hf).clm_apply hg

lemma addL (h : Bi B) (x y z) : B (x+y) z = B x z + B y z := by
  obtain ⟨L, rfl⟩ := h
  simp

lemma subL (h : Bi B) (x y z) : B (x-y) z = B x z - B y z := by
  obtain ⟨L, rfl⟩ := h
  simp

lemma zeroL (h : Bi B) (z) : B 0 z = 0 := by
  obtain ⟨L, rfl⟩ := h
  simp

lemma smulL (h : Bi B) (c : ℝ) (x z) : B (c • x) z = c • B x z := by
  obtain ⟨L, rfl⟩ := h
  simp

lemma addR (h : Bi B) (x y z) : B z (x+y) = B z x + B z y := by
  obtain ⟨L, rfl⟩ := h
  simp

lemma subR (h : Bi B) (x y z) : B z (x-y) = B z x - B z y := by
  obtain ⟨L, rfl⟩ := h
  simp

lemma zeroR (h : Bi B) (z) : B z 0 = 0 := by
  obtain ⟨L, rfl⟩ := h
  simp

lemma smulR (h : Bi B) (c : ℝ) (x z) : B z (c • x) = c • B z x := by
  obtain ⟨L, rfl⟩ := h
  simp

private lemma series [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {B : Fin 3 → E → F → G} (h : ∀ r, Bi (B r)) :
    Bi (fun x (y : Fin 3 → F) => ∑ r, B r x (y r)) := by
  apply Bi.of
  constructor
  · intros; simp only [(h _).addL, Finset.sum_add_distrib]
  · intros; simp only [(h _).smulL, Finset.smul_sum]
  · intros; simp only [Pi.add_apply, (h _).addR, Finset.sum_add_distrib]
  · intros; simp only [Pi.smul_apply, (h _).smulR, Finset.smul_sum]

end Bi
end Bi

abbrev Vec (ι : Type) := ι → ℝ
abbrev Section (ι κ : Type) := Shell → State ι κ
abbrev Medium (ι κ : Type) := Shell → Coeff ι κ

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ### Euclidean squares -/

lemma bi_dot : Bi (fun x y : Vec ι => x ⬝ᵥ y) :=
  Bi.of ⟨add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul⟩

def squares (x : Vec ι) : ℝ := x ⬝ᵥ x

lemma squares_nn (x : Vec ι) : 0 ≤ squares x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

@[simp] lemma squares_zero : squares (0 : Vec ι) = 0 := zero_dotProduct _

lemma norm_sq_le_squares (x : Vec ι) : ‖x‖^2 ≤ squares x := by
  rw [← Real.le_sqrt (norm_nonneg _) (squares_nn _),
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (squares_nn _), Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum (f := fun i => x i * x i) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

lemma squares_eq_zero (x : Vec ι) : squares x = 0 ↔ x = 0 :=
  dotProduct_self_eq_zero

/-! ### Principal symbols -/

abbrev Cross (ι κ : Type) := Fin 3 → ι → κ → ℝ
abbrev Symbol (ι κ : Type) := (Fin 3 → ℝ) × Cross ι κ
abbrev Jet (ι κ : Type) := Fin 3 → State ι κ

/-- Coefficient in the A equation. -/
def Coeff.symbol (c : Coeff ι κ) : Symbol ι κ := (c.shift, c.f • c.cross)

def partA (r : Fin 3) (a : Symbol ι κ) (u : State ι κ) : Vec ι :=
  fun i => a.1 r * u.1 i + ∑ j, a.2 r i j * u.2 j

def partB (r : Fin 3) (b : Cross ι κ) (u : State ι κ) : Vec κ :=
  fun j => ∑ i, b r i j * u.1 i

def actA (a : Symbol ι κ) (d : Jet ι κ) := ∑ r, partA r a (d r)
def actB (b : Cross ι κ) (d : Jet ι κ) := ∑ r, partB r b (d r)

lemma bi_partA (r : Fin 3) : Bi (partA r (ι := ι) (κ := κ)) := by
  apply Bi.of
  constructor <;> intros <;> funext <;>
    simp only [partA, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  · exact add_add_add_comm ..
  · exact add_add_add_comm ..
  · exact congrArg₂ _ (mul_left_comm ..) (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

lemma bi_partB (r : Fin 3) : Bi (partB r (ι := ι) (κ := κ)) := by
  apply Bi.of
  constructor <;> intros <;> funext <;>
    simp only [partB, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma bi_actA : Bi (actA (ι := ι) (κ := κ)) := Bi.series bi_partA
lemma bi_actB : Bi (actB (ι := ι) (κ := κ)) := Bi.series bi_partB

lemma Coeff.rhs_fst (c : Coeff ι κ) (d : Jet ι κ) :
    (c.rhs d).1 = c.src.1 + actA c.symbol d := by
  funext i
  simp only [rhs, Pi.add_apply, actA, partA, Finset.sum_apply, symbol, Pi.smul_apply,
    smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma Coeff.rhs_snd (c : Coeff ι κ) (d : Jet ι κ) :
    (c.rhs d).2 = c.src.2 + actB c.cross d := by
  funext j
  simp only [rhs, Pi.add_apply, actB, partB, Finset.sum_apply]

/-! ### Symmetry -/

/-- Upper right block and half the upper left block. -/
def half (r : Fin 3) (a : Symbol ι κ) (u : State ι κ) :=
  partA r a u - (a.1 r / 2) • u.1

lemma bi_half (r : Fin 3) : Bi (half r (ι := ι) (κ := κ)) := by
  apply Bi.of
  unfold half
  constructor
  · intros
    rw [(bi_partA _).addL, Prod.fst_add, Pi.add_apply, add_div, add_smul, add_sub_add_comm]
  · intros
    rw [(bi_partA _).smulL, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
      mul_smul, smul_sub]
  · intros
    rw [(bi_partA _).addR, Prod.fst_add, smul_add, add_sub_add_comm]
  · intros
    rw [(bi_partA _).smulR, Prod.smul_fst, smul_sub, smul_comm]

/-- Symmetric band form with the second diagonal block zero.
Writing it this way exposes the factor of the first field for estimates. -/
def band (r : Fin 3) (a : Symbol ι κ) (u v : State ι κ) :=
  u.1 ⬝ᵥ half r a v + v.1 ⬝ᵥ half r a u

lemma band_comm (r : Fin 3) (a : Symbol ι κ) (u v) :
    band r a u v = band r a v u := add_comm ..

private lemma dot_block (r : Fin 3) (c : Coeff ι κ) (u v : State ι κ) :
    v.1 ⬝ᵥ partA r c.symbol u =
      c.shift r * (v.1 ⬝ᵥ u.1) + c.f * (u.2 ⬝ᵥ partB r c.cross v) := by
  simp only [dotProduct, partA, Coeff.symbol, partB, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
    ring

lemma band_symbol (r : Fin 3) (c : Coeff ι κ) (u v : State ι κ) :
    band r c.symbol u v = u.1 ⬝ᵥ partA r c.symbol v + c.f * (u.2 ⬝ᵥ partB r c.cross v) := by
  simp only [band, half, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [dot_block r c u v, dotProduct_comm v.1 u.1, show c.symbol.1 = c.shift from rfl]
  ring

lemma band_sum (c : Coeff ι κ) (u : State ι κ) (d : Jet ι κ) :
    ∑ r, band r c.symbol u (d r) = u.1 ⬝ᵥ actA c.symbol d + c.f * (u.2 ⬝ᵥ actB c.cross d) := by
  simp only [band_symbol, actA, actB, dotProduct_sum, Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Smoothness -/

section
variable {n : WithTop ℕ∞}

@[fun_prop] lemma contDiff_src : ContDiff ℝ n (Coeff.src (ι := ι) (κ := κ)) :=
  contDiff_fst

@[fun_prop] lemma contDiff_shift : ContDiff ℝ n (Coeff.shift (ι := ι) (κ := κ)) :=
  contDiff_snd.fst

@[fun_prop] lemma contDiff_cross : ContDiff ℝ n (Coeff.cross (ι := ι) (κ := κ)) :=
  contDiff_snd.snd.fst

@[fun_prop] lemma contDiff_f : ContDiff ℝ n (Coeff.f (ι := ι) (κ := κ)) :=
  contDiff_snd.snd.snd

@[fun_prop] lemma contDiff_symbol : ContDiff ℝ n (Coeff.symbol (ι := ι) (κ := κ)) :=
  contDiff_shift.prodMk (contDiff_f.smul contDiff_cross)

@[fun_prop] lemma contDiff_actA : ContDiff ℝ n (fun z : Symbol ι κ × Jet ι κ => actA z.1 z.2) :=
  bi_actA.contDiff

@[fun_prop] lemma contDiff_actB : ContDiff ℝ n (fun z : Cross ι κ × Jet ι κ => actB z.1 z.2) :=
  bi_actB.contDiff

@[fun_prop] lemma contDiff_rhs :
    ContDiff ℝ n (fun z : Coeff ι κ × Jet ι κ => z.1.rhs z.2) := by
  have e (c : Coeff ι κ) (d : Jet ι κ) : c.rhs d =
      (c.src.1 + actA c.symbol d, c.src.2 + actB c.cross d) :=
    Prod.ext (c.rhs_fst d) (c.rhs_snd d)
  simp_rw [e]
  fun_prop

end

/-! ### Work identities -/

/-- A and B energy densities for the field, using the symmetrizer. -/
def powerA (u : Section ι κ) (x : Shell) := squares (u x).1
def powerB (c : Medium ι κ) (u : Section ι κ) (x : Shell) :=
  (c x).f * squares (u x).2

variable {k : ℕ∞} {c : Medium ι κ} {u : Section ι κ} {x : Shell}

lemma reg_powerA (hu : CAt k u x) : CAt k (powerA u) x := bi_dot.cAt hu.fst hu.fst
lemma reg_powerB (hc : CAt k c x) (hu : CAt k u x) : CAt k (powerB c u) x :=
  (contDiff_f.contDiffAt.comp x hc).mul (bi_dot.cAt hu.snd hu.snd)

lemma squares_deriv {f : ℝ → Vec ι} {f' t} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => squares (f s)) (2 * (f t ⬝ᵥ f')) t := by
  have h := bi_dot.deriv hf hf
  rw [dotProduct_comm f', ← two_mul] at h
  exact h

lemma du_powerA (hu : CAt 1 u x) :
    du (powerA u) x = 2 * ((u x).1 ⬝ᵥ (du u x).1) :=
  (hasDerivAt_u (reg_powerA hu).diff1).unique
    (squares_deriv (hasDerivAt_u hu.diff1).fst_val)

lemma dy_powerB (hc : CAt 1 c x) (hu : CAt 1 u x) :
    dy (powerB c u) x =
      dy (fun x => (c x).f) x * squares (u x).2 + (c x).f * (2 * ((u x).2 ⬝ᵥ (dy u x).2)) := by
  have h : CAt 1 (fun x => (c x).f) x := contDiff_f.contDiffAt.comp x hc
  exact (hasDerivAt_y (reg_powerB hc hu).diff1).unique
    ((hasDerivAt_y h.diff1).mul (squares_deriv (hasDerivAt_y hu.diff1).snd_val))

def residualA (c : Coeff ι κ) (u : Section ι κ) (x : Shell) (d : Jet ι κ) :=
  (du u x).1 - actA c.symbol d

def residualB (s : ℝ) (c : Coeff ι κ) (u : Section ι κ) (x : Shell) (d : Jet ι κ) :=
  s • (dy u x).2 - actB c.cross d

/-- Basic energy identity. `d` is the angular jet, abstract here:
this part works as well with angular *differences* (see `Char.Point`). -/
lemma work (hc : CAt 1 c x) (hu : CAt 1 u x) (s : ℝ) (d : Jet ι κ) :
    du (powerA u) x + s * dy (powerB c u) x =
      s * dy (fun x => (c x).f) x * squares (u x).2 +
      2 * ((u x).1 ⬝ᵥ residualA (c x) u x d +
        (c x).f * ((u x).2 ⬝ᵥ residualB s (c x) u x d)) +
      ∑ r, 2 * band r (c x).symbol (u x) (d r) := by
  rw [du_powerA hu, dy_powerB hc hu, ← Finset.mul_sum, band_sum, residualA,
    residualB, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-! ### Angular divergence -/

lemma reg_band (r : Fin 3) {p : Shell → Symbol ι κ} {u v : Section ι κ}
    (hp : CAt k p x) (hu : CAt k u x) (hv : CAt k v x) :
    CAt k (fun x => band r (p x) (u x) (v x)) x :=
  (bi_dot.cAt hu.fst ((bi_half r).cAt hp hv)).add
    (bi_dot.cAt hv.fst ((bi_half r).cAt hp hu))

private lemma band_deriv (r : Fin 3) {p : ℝ → Symbol ι κ}
    {u : ℝ → State ι κ} {p' u' t}
    (hp : HasDerivAt p p' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun t => band r (p t) (u t) (u t))
      (band r p' (u t) (u t) + 2 * band r (p t) (u t) u') t := by
  have h := bi_dot.deriv hu.fst_val ((bi_half r).deriv hp hu)
  rw [dotProduct_add] at h
  convert! h.add h using 1
  unfold band; ring

lemma dang_band (r : Fin 3) {p : Shell → Symbol ι κ} (hp : CAt 1 p x) (hu : CAt 1 u x) :
    dang r (fun x => band r (p x) (u x) (u x)) x =
      band r (dang r p x) (u x) (u x) + 2 * band r (p x) (u x) (dang r u x) := by
  have h := band_deriv r (hasDerivAt_roll_zero r hp.diff1 :) (hasDerivAt_roll_zero r hu.diff1 :)
  rw [roll_zero] at h
  exact (hasDerivAt_roll_zero r (reg_band r hp hu hu).diff1).unique h

end Char
end Global.Q
end

/-!
## Uniform inequality helpers
-/

section
namespace Global.Q

namespace Char

open Set

scoped infix:50 " ≪₀ " => StableAttractors.Gauge.Dom StableAttractors.Gauge.ordinary

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable {a b c : ℋ ℝ}

lemma Bi.dom [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {B : E → F → G} (h : Bi B) {x : ℋ E} {y : ℋ F}
    (hx : x ≪₀ a) (hy : y ≪₀ b) : B x y ≪₀ a*b := by
  obtain ⟨L, rfl⟩ := h
  exact hx.bilinear hy L

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.qfst {x : ℋ (E × F)} (hx : x ≪₀ a) : x.1 ≪₀ a :=
  hx.mono_left (Ev.all (le_max_left ..))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.qsnd {x : ℋ (E × F)} (hx : x ≪₀ a) : x.2 ≪₀ a :=
  hx.mono_left (Ev.all (le_max_right ..))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.qbound {x : ℋ E} (hx : x ≪₀ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (‖x‖ ≤ C) := by
  obtain ⟨C, h⟩ := hx
  refine ⟨max C 1, le_max_right .., ?_⟩
  evt [h]
  rw [abs_one, mul_one] at h
  exact le_max_of_le_left h

lemma compact_dom {α : Type} [TopologicalSpace α] {s : Set α} (hs : IsCompact s)
    {x : ℋ α} (hx : Ev (x ∈ s)) {f : α → E} (hf : ContinuousOn f s) :
    f x ≪₀ 1 :=
  (Gauge.Safe.of_compact hs hx).dom_of_continuousOn hf

lemma dom_sub [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) {x y : ℋ E}
    (hx : x ≪₀ 1) (hy : y ≪₀ 1) (hd : x-y ≪₀ a) : f x - f y ≪₀ a := by
  obtain ⟨r, _, hr⟩ := (hx.prodMk hy).qbound
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall 0 r) (isCompact_closedBall ..)
  refine Gauge.Dom.trans ?_ hd.norm
  refine ⟨K, ?_⟩
  evt [hr]
  obtain ⟨hx, hy⟩ : ‖x‖ ≤ r ∧ ‖y‖ ≤ r := max_le_iff.mp hr
  rw [abs_of_nonneg (norm_nonneg _), ← dist_eq_norm, ← dist_eq_norm]
  exact hK.dist_le_mul _ (by simpa) _ (by simpa)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.qunitmul (hx : a ≪₀ 1) (hy : b ≪₀ c) : a*b ≪₀ c :=
  (hx.mul_real hy).congr_right (Ev.all (one_mul _))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma dom_squares {x : ℋ (Vec ι)} (hx : x ≪₀ a) :
    squares x ≪₀ a*a := bi_dot.dom hx hx

lemma dom_band (r : Fin 3) {p : ℋ (Symbol ι κ)} {u v : ℋ (State ι κ)}
    (hp : p ≪₀ a) (hu : u ≪₀ b) (hv : v ≪₀ b)
    (hu' : u.1 ≪₀ c) (hv' : v.1 ≪₀ c) :
    band r p u v ≪₀ c * (a*b) :=
  (bi_dot.dom hu' ((bi_half r).dom hp hv)).add
    (bi_dot.dom hv' ((bi_half r).dom hp hu))

end Char
end Global.Q
end

open Global.Q Global.Q.Char

variable {E F G ι κ : Type}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {x : ℋ E} {a b : ℋ ℝ}

lemma Gauge.Dom.qcompact [FiniteDimensional ℝ E] (hx : x ≪₀ 1) :
    ∃ s : Set E, IsCompact s ∧ Ev (x ∈ s) := by
  obtain ⟨C, _, h⟩ := hx.qbound
  exact ⟨_, isCompact_closedBall 0 C, by simpa⟩

lemma Gauge.Dom.qaway [FiniteDimensional ℝ E] (hx : x ≪₀ 1)
    {p : E → ℝ} (hc : Continuous p) (hp : ∀ y, 0 < p y) :
    ∃ a : ℝ, 0 < a ∧ Ev (a ≤ p x) := by
  obtain ⟨s, hs, hx⟩ := hx.qcompact
  obtain ⟨a, _, ha⟩ := hs.exists_isMinOn (by
    obtain ⟨_, hy⟩ := hx.exists; exact ⟨_, hy⟩) hc.continuousOn
  exact ⟨_, hp a, hx.mono fun h => ha h⟩

variable [Axes E ι] {k l : ℕ∞} {f : ℋ (E → F)}

namespace Global.Q.Char

lemma ob_compact {s : Set E} (hs : IsCompact s) (hx : Ev (x ∈ s))
    {p : E → F} (hp : COn k p s) :
    OB k p x 1 := (Gauge.Safe.of_compact hs hx).sym hp

lemma ob_id [FiniteDimensional ℝ E] (k : ℕ∞) (hx : x ≪₀ 1) :
    OB k (fun x : E => x) x 1 := by
  obtain ⟨_, hs, hx⟩ := hx.qcompact
  exact ob_compact hs hx fun _ _ => contDiffAt_id

end Global.Q.Char

namespace Gauge.Sym

lemma qpost [FiniteDimensional ℝ F] (hf : OB k f x 1)
    {p : F → G} (hp : ContDiff ℝ k p) :
    OB k (fun y => p (f y)) x 1 := by
  obtain ⟨s, hs, hx⟩ := hf.val.qcompact
  exact hf.smooth (fun _ _ => hp.contDiffAt) (Safe.of_compact hs hx)

lemma qthen [Axes F κ] [Fintype κ] (hf : OB k f x 1)
    {g : ℋ (F → G)} (hg : OB k g (f x) a) :
    OB k (fun y => g (f y)) x a :=
  hg.comp hf.drift.fits_one

lemma qpd (hf : OB k f x a) (i : ι) (h : l + 1 ≤ k) : OB l (StableAttractors.pd i f) x a := by
  simpa only [mul_one] using hf.pd i h

lemma qdir [Fintype ι] (hf : OB k f x a)
    {v : ℋ (E → E)} (hv : OB l v x b) (h : l + 1 ≤ k) :
    OB l (fun y => fderiv ℝ f y (v y)) x (b*a) := by
  simp_rw [fderiv_eq_sum]
  exact Sym.sum _ fun i _ => (hv.coord i).smul (hf.qpd i h)

lemma qdir_one [Fintype ι] (hf : OB k f x a)
    {v : ℋ (E → E)} (hv : OB l v x 1) (h : l + 1 ≤ k) :
    OB l (fun y => fderiv ℝ f y (v y)) x a := by
  simpa only [one_mul] using hf.qdir hv h

lemma qsmul {g : ℋ (E → ℝ)} (hg : OB k g x 1) (hf : OB k f x a) :
    OB k (fun y => g y • f y) x a := by
  simpa only [one_mul] using hg.smul hf

variable {p : ℋ Shell} {w : ℋ (Shell → F)}

lemma qdu (hw : OB k w p a) (h : l + 1 ≤ k) : OB l (du w) p a :=
  hw.qdir_one (Sym.fixed ((1, 0), 0)) h

lemma qdy (hw : OB k w p a) (h : l + 1 ≤ k) : OB l (dy w) p a :=
  hw.qdir_one (Sym.fixed ((0, 1), 0)) h

lemma qang (hw : OB k w p a) (hp : p ≪₀ 1)
    (i : Fin 3) (h : l + 1 ≤ k) : OB l (dang i w) p a :=
  hw.qdir_one ((Sym.fixed 0).prodMk
    ((ob_id l hp).snd.qpost (contDiff_angular i))) h

end Gauge.Sym

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
