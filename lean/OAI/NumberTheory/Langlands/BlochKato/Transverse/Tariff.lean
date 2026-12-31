module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Cap
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Focal

/-!
# Contact tariff

Left and right short relative pitches. At prime p, unfold on the
leg in each window, paying at a separating ray.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Set TimeGroup Surface _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {a b : ℝ} {f g : Age G} {p : Nat.Primes}

def spanLen := Real.log 2 / 3

lemma span_pos : 0 < spanLen := div_pos (Real.log_pos (by norm_num)) (by norm_num)

lemma span_small : 2 * spanLen < Real.log 2 := by
  have := span_pos
  unfold spanLen at *
  linarith

/-- Positive in a short pitch window. -/
structure Short (a : ℝ) (f : Age G) : Prop where
  nn : 0 ≤ f
  pitch : f.InPitch (Ioc a (a+spanLen))

namespace Short

lemma window (h : Short a f) (p) : f.InPitch (Ioc a (a+logPrime p)) :=
  h.pitch.mono (Ioc_subset_Ioc le_rfl
    (by linarith [span_pos, span_small, log_two_le_logPrime p]))

lemma cap (h : Short a f) : Cap (B.rel f) := .short h.nn h.pitch

lemma val (h : Short a f) (y) : 0 ≤ f y := Age.le_iff.mp h.nn y

lemma of_le (h : Short a f) (k : g ∈ Icc 0 f) : Short a g :=
  ⟨k.1, h.pitch.of_le k.1 k.2⟩

end Short

def splitRay (a : ℝ) := Real.exp (-(a+spanLen))

lemma splitRay_pos (a) : 0 < splitRay a := Real.exp_pos _

/-- A distant right test. -/
structure Remote (a b : ℝ) (g : Age G) : Prop extends Short b g where
  far : a + spanLen + 1 < b

lemma Remote.disj (h : Remote a b g) (k : Short a f) :
    B.rel f ⊓ B.rel g = 0 := by
  suffices f ⊓ g = 0 by rw [← map_inf B.rel, this, map_zero]
  ext y
  by_cases hy : y.1.toAdd ∈ Ioc a (a + spanLen)
  · rw [Age.inf_apply, h.pitch y (fun H => by linarith [hy.2,H.1,h.far])]
    exact min_eq_right (k.val y)
  · rw [Age.inf_apply,k.pitch y hy]
    exact min_eq_left (h.val y)

variable (B) (z : PhasePair G p)

lemma Remote.foot (h : Remote a b g) :
    B.foot z (splitRay a) (B.rel g) = g (B.focal b z) := by
  rw [B.foot_focal b _ _ (h.window p)]
  unfold rayFactor
  rw [min_eq_left, one_mul]
  rw [Age.u,splitRay, ← Real.exp_add]
  exact Real.one_le_exp (by linarith [(B.focal_mem b z).1,h.far])

variable (a b g)

/-- Tariff weight. -/
def tag (z : PhasePair G p) :=
  rayFactor (splitRay a) (B.focal a z) * g (B.focal b z) / splitRay a

def fee (l : TimeGroup G → ℝ) (z : PhasePair G p) :=
  tag B a b g z * l (B.focal a z)

def tariff (s : Finset B.good) (l : TimeGroup G → ℝ) :=
  ∑ p ∈ s, ∫ z, fee B a b g l z ∂legMeasure G p

variable {a b g}

lemma Remote.tag_nonneg (h : Remote a b g) : 0 ≤ tag B a b g z :=
  div_nonneg (mul_nonneg (rayFactor_nonneg (splitRay_pos a).le _) (h.val _))
    (splitRay_pos a).le

lemma Remote.tag (h : Remote a b g) : tag B a b g z =
    rayFactor (splitRay a) (B.focal a z) * B.foot z (splitRay a) (B.rel g) / splitRay a := by
  rw [h.foot]; rfl

lemma Remote.fee_eq (h : Remote a b g) (k : Short a f) : fee B a b g f z =
    B.foot z (splitRay a) (B.rel f) * B.foot z (splitRay a) (B.rel g) / splitRay a := by
  rw [fee,h.tag,B.foot_focal a z _ (k.window p)]
  ring

variable (a b g)

lemma tag_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Nat.Primes) (z : PhasePair G p), |tag B a b g z| ≤ C := by
  obtain ⟨D,h⟩ := g.bounded
  have hs := (splitRay_pos a).le
  refine ⟨D / splitRay a,div_nonneg ((abs_nonneg _).trans (h 1)) hs,fun p z => ?_⟩
  rw [tag, abs_div, abs_of_nonneg hs, abs_mul, abs_of_nonneg (rayFactor_nonneg hs _)]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (min_le_left ..)).trans (h _)) hs

variable [SecondCountableTopology G] (s : Finset B.good)
variable {l m : TimeGroup G → ℝ}

lemma fee_int (hl : Integrable l (kappa G)) :
    Integrable (fee B a b g l) (legMeasure G p) := by
  have hm : Measurable (tag B a b g (p := p)) := by
    have hf : Measurable (rayFactor (G := G) (splitRay a)) :=
      Continuous.measurable (by unfold rayFactor; fun_prop)
    exact ((hf.comp (B.measurable_focal a)).mul
      (g.measurable.comp (B.measurable_focal b))).div_const _
  obtain ⟨C,-,h⟩ := tag_bound B a b g
  exact (B.integrable_focal a hl).bdd_mul hm.aestronglyMeasurable (.of_forall (h p))

lemma tariff_congr (h : l =ᵐ[kappa G] m) :
    tariff B a b g s l = tariff B a b g s m := by
  refine Finset.sum_congr rfl fun p _ => integral_congr_ae ?_
  filter_upwards [(B.quasi_focal a).ae h] with z hz
  simp only [fee,hz]

lemma tariff_sub (hl : Integrable l (kappa G)) (hm : Integrable m (kappa G)) :
    tariff B a b g s (l-m) = tariff B a b g s l - tariff B a b g s m := by
  unfold tariff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← integral_sub (fee_int _ _ _ _ hl) (fee_int _ _ _ _ hm)]
  simp [fee,mul_sub]

omit [SecondCountableTopology G] in
lemma tariff_smul (c : ℝ) (l) :
    tariff B a b g s (c • l) = c * tariff B a b g s l := by
  simp only [tariff, fee, Pi.smul_apply, smul_eq_mul, ← mul_left_comm c,
    integral_const_mul, Finset.mul_sum]

lemma tariff_bound :
    ∃ D : ℝ, ∀ l, Integrable l (kappa G) →
      |tariff B a b g s l| ≤ D * ∫ y, |l y| ∂kappa G := by
  obtain ⟨C,hC,h⟩ := tag_bound B a b g
  refine ⟨∑ p ∈ s, C * logPrime p, fun l hl => ?_⟩
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun p _ => ?_)
  calc
    _ ≤ ∫ z, |fee B a b g l z| ∂legMeasure G p := abs_integral_le_integral_abs
    _ ≤ ∫ z, C * |l (B.focal a z)| ∂legMeasure G p := by
      refine integral_mono (fee_int _ _ _ _ hl).abs
        ((B.integrable_focal a hl).abs.const_mul _) fun z => ?_
      rw [fee,abs_mul]
      exact mul_le_mul_of_nonneg_right (h p z) (abs_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, B.integral_focal a hl.abs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hl.abs
        (.of_forall fun _ => abs_nonneg _)) (mul_nonneg hC (logPrime_pos p).le)

end OAI.NumberTheory.Langlands.BlochKato.Transverse
