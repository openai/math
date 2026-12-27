module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.HBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.LamReal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TapeBox
public import Mathlib.Data.Nat.Prime.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

/-!
# Reciprocal-frequency bands and Frobenius folding onto the model annulus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Topology
open Set

namespace BSD.P2.FreqBox

open Real

variable (B : FreqBox)

abbrev a := exp (-B.y)
abbrev b := exp (-B.x)

lemma a_pos : 0 < B.a := exp_pos _
lemma b_pos : 0 < B.b := exp_pos _
lemma a_lt_b : B.a < B.b := exp_lt_exp.mpr (neg_lt_neg B.xy)

lemma len_eq : B.len = Real.log B.b - Real.log B.a := by
  rw [a,b,len,log_exp,log_exp]; ring
lemma ν_eq : B.ν = B.h * (B.a⁻¹ - B.b⁻¹) := by
  rw [a,b,ν,exp_neg,exp_neg,inv_inv,inv_inv]
lemma μ_eq : B.μ = B.h * (Real.log B.b - Real.log B.a) := by rw [μ,len_eq]

lemma b_lt (p : Nat.Primes) : B.b < (p:ℕ) * B.a := by
  have two : (2:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.prop.two_le
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right two B.a_pos.le)
  rw [← div_lt_iff₀ B.a_pos, a,b,← exp_sub, show -B.x - -B.y = B.len by unfold len; ring]
  exact (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mp (B.len_le'.trans_lt log_two)

lemma exp_mem {r} (hr : 0 < r) : -Real.log r ∈ B.band ↔ r ∈ Ioc B.a B.b := by
  simp only [band,mem_Ico,mem_Ioc,a,b, ← lt_log_iff_exp_lt hr, ← log_le_iff_le_exp hr]
  rw [←le_neg, neg_lt, and_comm]

def asBand : H.Band := ⟨B.a, B.b, B.a_pos, B.a_lt_b⟩

lemma band_len : B.asBand.len = B.len :=
  (Real.log_div B.b_pos.ne' B.a_pos.ne').trans B.len_eq.symm

lemma band_ν : B.ν = B.h * B.asBand.mass := by
  rw [H.Band.mass,one_div,one_div]
  exact B.ν_eq

end BSD.P2.FreqBox

namespace BSD.H.Model

open P2
variable (p : Nat.Primes)

/-- Model shell (positive half of H's pressure shell). -/
def belt : Set ℝ := Ioc 1 (p:ℕ)

def ringMeasure := Lam.restrict (belt p)

instance : IsFiniteMeasure (ringMeasure p) :=
  ⟨by rw [ringMeasure,Measure.restrict_apply_univ]; exact Lam_finite_Ioc zero_lt_one _⟩

lemma measurable_belt : MeasurableSet (belt p) := measurableSet_Ioc

lemma belt_ae : ∀ᵐ r ∂ringMeasure p, r ∈ belt p := ae_restrict_mem (measurable_belt p)

lemma belt_pos {r} (h : r ∈ belt p) : 0 < r := zero_lt_one.trans h.1

lemma p_one : (1:ℝ) < (p:ℕ) := by exact_mod_cast p.prop.one_lt
lemma p_pos : (0:ℝ) < (p:ℕ) := zero_lt_one.trans (p_one p)

lemma ring_integrable : Integrable (fun r => r) (ringMeasure p) := integrable_Lam zero_lt_one _

lemma ring_integral : ∫ r, r ∂ringMeasure p = Real.log (p:ℕ) := by
  simp only [ringMeasure,belt,integral_Lam zero_lt_one (p_one p).le,Real.log_one,sub_zero]

abbrev stretch (j : ℤ) := ((p:ℕ):ℝ) ^ j

lemma stretch_pos (j) : 0 < stretch p j := zpow_pos (p_pos p) _

lemma stretch_succ (j) : stretch p (j+1) = stretch p j * (p:ℕ) :=
  zpow_add_one₀ (p_pos p).ne' _

lemma stretch_mono : StrictMono (stretch p) := zpow_right_strictMono₀ (p_one p)

variable (B : FreqBox)

def slice (j : ℤ) : Set ℝ :=
  Ioc (B.a / stretch p j) (B.b / stretch p j)

lemma measurable_slice (j) : MeasurableSet (slice p B j) := measurableSet_Ioc

lemma mem_slice {r j} :
    r ∈ slice p B j ↔ stretch p j * r ∈ Ioc B.a B.b := by
  rw [slice,mem_Ioc,mem_Ioc, div_lt_iff₀' (stretch_pos p j), le_div_iff₀' (stretch_pos p j)]

lemma slice_unique {r i j} (hi : r ∈ slice p B i) (hj : r ∈ slice p B j) : i = j := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi (by omega)).symm
  rw [mem_slice] at hi hj
  have hr : 0 < r := pos_of_mul_pos_right (B.a_pos.trans hi.1) (stretch_pos p i).le
  by_contra! e
  have hm := mul_le_mul_of_nonneg_right ((stretch_mono p).monotone (show i+1 ≤ j by omega)) hr.le
  rw [stretch_succ,mul_comm (stretch p _),mul_assoc] at hm
  exact (B.b_lt p).not_ge ((mul_le_mul_of_nonneg_left hi.1.le (p_pos p).le).trans (hm.trans hj.2))

def tile (j : ℤ) : Set ℝ :=
  Ioc (stretch p j) (stretch p (j+1)) ∩ Ioc B.a B.b

private lemma measurable_tile (j) : MeasurableSet (tile p B j) :=
  measurableSet_Ioc.inter measurableSet_Ioc

private lemma mem_tile {r j} :
    stretch p j * r ∈ tile p B j ↔ r ∈ belt p ∧ r ∈ slice p B j := by
  rw [tile,mem_inter_iff,mem_slice,mem_Ioc,belt,mem_Ioc,stretch_succ]
  rw [mul_le_mul_iff_right₀ (stretch_pos p j)]
  nth_rw 1 [← mul_one (stretch p j)]
  rw [mul_lt_mul_iff_right₀ (stretch_pos p j)]
  rfl

lemma finite_tiles : Set.Finite {j | (tile p B j).Nonempty} := by
  obtain ⟨i,hi⟩ := exists_mem_Ioc_zpow B.a_pos (p_one p)
  obtain ⟨k,hk⟩ := exists_mem_Ioc_zpow B.b_pos (p_one p)
  refine (finite_Icc i k).subset ?_
  rintro j ⟨r,h,g⟩
  have e := (stretch_mono p).lt_iff_lt.mp (hi.1.trans (g.1.trans_le h.2))
  have f := (stretch_mono p).lt_iff_lt.mp (h.1.trans_le (g.2.trans hk.2))
  exact ⟨by omega,by omega⟩

def jumps : Finset ℤ := (finite_tiles p B).toFinset

lemma jump_mem {r j} (hr : r ∈ belt p) (h : r ∈ slice p B j) : j ∈ jumps p B :=
  (finite_tiles p B).mem_toFinset.mpr ⟨_,(mem_tile p B).mpr ⟨hr,h⟩⟩

private lemma tile_union : ⋃ j ∈ jumps p B, tile p B j = Ioc B.a B.b := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j,_,_,g⟩
    exact g
  · intro h
    obtain ⟨j,hj⟩ := exists_mem_Ioc_zpow (B.a_pos.trans h.1) (p_one p)
    exact ⟨j,(finite_tiles p B).mem_toFinset.mpr ⟨_,hj,h⟩,hj,h⟩

private lemma tile_disjoint : Pairwise (Function.onFun Disjoint (tile p B)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨h,_⟩ ⟨g,_⟩
  have e := (stretch_mono p).lt_iff_lt.mp (h.1.trans_le g.2)
  have f := (stretch_mono p).lt_iff_lt.mp (g.1.trans_le h.2)
  omega

private lemma tile_integral (j : ℤ) {f : ℝ → ℝ} (hf : IntegrableOn f (tile p B j) Lam) :
    IntegrableOn (fun r => f (stretch p j * r) / stretch p j) (slice p B j) (ringMeasure p) ∧
    ∫ r in slice p B j, f (stretch p j * r) / stretch p j ∂ringMeasure p =
    ∫ x in tile p B j, f x ∂Lam := by
  have pos := stretch_pos p j
  have pre : (fun x : ℝ => stretch p j • x) ⁻¹' tile p B j =
      slice p B j ∩ belt p := by ext; exact (mem_tile p B).trans and_comm
  have emb : MeasurableEmbedding (fun x : ℝ => stretch p j • x) :=
    (Homeomorph.mulLeft₀ _ pos.ne').measurableEmbedding
  have mp := (Lam_dilate (E := ℝ) pos).restrict_preimage (measurable_tile p B j)
  rw [pre, Measure.restrict_smul] at mp
  rw [IntegrableOn, integral_div, ringMeasure,Measure.restrict_restrict (measurable_slice p B j)]
  constructor
  · have h := hf.smul_measure (c := ENNReal.ofReal (stretch p j)) ENNReal.ofReal_ne_top
    exact ((mp.integrable_comp h.aestronglyMeasurable).mpr h).div_const _
  · have h := mp.integral_comp emb f
    rw [integral_smul_measure, ENNReal.toReal_ofReal pos.le, smul_eq_mul] at h
    exact (div_eq_iff pos.ne').mpr (h.trans (mul_comm ..))

lemma band_integral {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioc B.a B.b) Lam)
    (on_ : ∀ r ∈ belt p, ∀ j, r ∈ slice p B j → g r = f (stretch p j * r) / stretch p j)
    (off : ∀ r ∈ belt p, (∀ j, r ∉ slice p B j) → g r = 0) :
    Integrable g (ringMeasure p) ∧
      ∫ r, g r ∂ringMeasure p = ∫ x in Ioc B.a B.b, f x ∂Lam := by
  let k j := (slice p B j).indicator (fun r => f (stretch p j * r) / stretch p j)
  have tj j : IntegrableOn f (tile p B j) Lam := hf.mono_set inter_subset_right
  have kj j : Integrable (k j) (ringMeasure p) :=
    (integrable_indicator_iff (measurable_slice ..)).mpr (tile_integral p B j (tj j)).1
  have h : (fun r => ∑ j ∈ jumps p B, k j r) =ᵐ[ringMeasure p] g := by
    filter_upwards [belt_ae p] with r hr
    by_cases h : ∃ j, r ∈ slice p B j
    · obtain ⟨j,h⟩ := h
      rw [Finset.sum_eq_single_of_mem j (jump_mem p B hr h), on_ r hr j h]
      · exact indicator_of_mem h _
      exact fun i _ e => indicator_of_notMem (fun hi => e (slice_unique p B hi h)) _
    · push Not at h
      rw [off r hr h]
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _
  refine ⟨(integrable_finsetSum _ fun j _ => kj j).congr h, ?_⟩
  rw [← integral_congr_ae h, integral_finsetSum _ (fun j _ => kj j),
    ← tile_union p B, integral_biUnion_finset _ (fun _ _ => measurable_tile ..)
      (tile_disjoint p B |>.set_pairwise _) (fun j _ => tj j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [k]
  rw [integral_indicator (measurable_slice ..)]
  exact (tile_integral p B j (tj j)).2

end BSD.H.Model

end OAI.NumberTheory.BirchSwinnertonDyer
