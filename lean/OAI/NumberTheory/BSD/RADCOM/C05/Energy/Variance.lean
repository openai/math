module
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.VarianceDefs
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Product
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Ops

/-!
# Variance arithmetic, including the infinite case

For a scalar EBase, variance is twice energy after centering. When
grading along a regular chain, `withinV` is the sum of variances.
For adaptive products satisfying the layerwise product identity we
deduce the addition rule for `withinV`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR

theorem ereal_sum_mul {ι : Type*} {f : ι → EReal} (s : Finset ι) (hf : ∀ i, 0 ≤ f i) (z : EReal) :
    (∑ i ∈ s, f i) * z = ∑ i ∈ s, f i * z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact EReal.right_distrib_of_nonneg (hf i) (Finset.sum_nonneg (fun _ _ => hf _))

theorem ereal_mul_sum {ι : Type*} {f : ι → EReal} (s : Finset ι) (hf : ∀ i, 0 ≤ f i) (z : EReal) :
    z * (∑ i ∈ s, f i) = ∑ i ∈ s, z * f i := by
  simp only [mul_comm z, ereal_sum_mul _ hf]

variable {L : Type*} [RankLat L] {d : Deg L ℝ}

private theorem two_def : (2 : EReal) = ((2:ℝ):EReal) := by norm_cast

private theorem two_add (x y : EReal) :
    2 * (x + y) = 2*x + 2*y :=
  EReal.left_distrib_of_nonneg_of_ne_top (by norm_num) (by norm_cast) x y

theorem variance_add (d : Deg L ℝ) :
    d.variance + ((total L * d.avg ^ 2 : ℝ) : EReal) = 2 * d.energy :=
  EReal.sub_add_cancel

theorem EBase.variance_eq_energy (h : d.EBase) :
    d.variance = 2 * (d.shift (-d.avg)).energy := by
  rw [variance, h.energy_shift, two_add, sub_eq_add_neg]
  congr 1
  rw [← total_smul_avg d h.deg_bot, smul_eq_mul]
  rw [two_def, ← EReal.coe_mul]; norm_cast
  ring

theorem EBase.variance_nonneg (h : d.EBase) : 0 ≤ d.variance := by
  rw [h.variance_eq_energy]
  exact mul_nonneg (by norm_num) (h.shift _).energy_nonneg

private theorem two_sub_coe_ne (x : EReal) (y : ℝ) : (2*x - (y : EReal)) ≠ ⊤ ↔ x ≠ ⊤ := by
  rw [two_def]
  cases x with
  | top => rw [EReal.coe_mul_top_of_pos (by norm_num), EReal.top_sub_coe]
  | bot => rw [EReal.coe_mul_bot_of_pos (by norm_num)]; simp
  | coe x => rw [← EReal.coe_mul, ← EReal.coe_sub]; simp only [Ne, EReal.coe_ne_top]

theorem variance_ne_top : d.variance ≠ ⊤ ↔ d.Small :=
  two_sub_coe_ne ..

variable {e : Deg L ℝ} {c : FChain L}

theorem Same.variance (h : d.Same e) (ht : d.Reg ⊤) : d.variance = e.variance := by
  rw [Deg.variance, Deg.variance, avg, avg, h.energy, h.eq ht]

theorem Same.betweenV (h : d.Same e) (hc : d.ChainReg c) :
    d.betweenV c = e.betweenV c := by
  unfold Deg.betweenV
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [means_def, means_def, h.eq (hc.lo i), h.eq (hc.hi i)]

theorem Same.withinV (h : d.Same e) (hc : d.ChainReg c) :
    d.withinV c = e.withinV c := by
  rw [Deg.withinV, Deg.withinV, h.betweenV hc, (h.grade hc).energy]

theorem betweenV_nonneg (d : Deg L ℝ) (c : FChain L) :
    0 ≤ d.betweenV c :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (c.mass_nonneg _) (sq_nonneg _))

theorem withinV_add (d : Deg L ℝ) (c : FChain L) :
    d.withinV c + (d.betweenV c : EReal) = 2 * (d.grade c).energy :=
  EReal.sub_add_cancel

theorem withinV_ne_top : d.withinV c ≠ ⊤ ↔ (d.grade c).Small :=
  two_sub_coe_ne ..

theorem EBase.withinV_eq (h : d.EBase) (hc : d.ChainReg c) :
    d.withinV c = ∑ i, (d.layerD c i).variance := by
  rw [withinV, sub_eq_add_neg, betweenV, ← EReal.coe_neg, ← Finset.sum_neg_distrib,
    ereal_coe_sum, h.energy_grade hc,
    ereal_mul_sum _ (fun i => (h.eBase_layerD hc i).energy_nonneg), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EReal.coe_neg, variance, sub_eq_add_neg]
    rfl

theorem EBase.withinV_nonneg (h : d.EBase) (hc : d.ChainReg c) :
    0 ≤ d.withinV c := by
  rw [h.withinV_eq hc]
  exact Finset.sum_nonneg (fun i _ => (h.eBase_layerD hc i).variance_nonneg)

variable {L₁ L₂ : Type*} [RankLat L₁] [RankLat L₂]
  {d₁ : Deg L₁ ℝ} {d₂ : Deg L₂ ℝ} {a : FChain L₁} {b : a.ι → FChain L₂}

theorem withinV_append
    (h₁ : d₁.EBase) (h₂ : d₂.EBase) (h : d.EBase)
    (ha : d₁.ChainReg a) (hb : ∀ i, d₂.ChainReg (b i)) (hc : d.ChainReg c)
    (hm : total L₂ = 1)
    (e : (Σ i, (b i).ι) ≃ c.ι)
    (hv : ∀ i j, (d.layerD c (e ⟨i,j⟩)).variance =
      ((b i).mass j : EReal) * (d₁.layerD a i).variance +
      (a.mass i : EReal) * (d₂.layerD (b i) j).variance) :
    d.withinV c = d₁.withinV a + ∑ i, (a.mass i : EReal) * d₂.withinV (b i) := by
  rw [h.withinV_eq hc, ← e.sum_comp, Fintype.sum_sigma, h₁.withinV_eq ha,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hv]
  rw [Finset.sum_add_distrib,
    ← ereal_sum_mul _ (fun _ => EReal.coe_nonneg.mpr ((b i).mass_nonneg _)),
    ← ereal_coe_sum, (b i).sum_mass, hm, EReal.coe_one, one_mul,
    ← ereal_mul_sum _ (fun j => (h₂.eBase_layerD (hb i) j).variance_nonneg),
    h₂.withinV_eq (hb i)]

theorem EBase.withinV_eq_energy (h : d.EBase) (hc : d.ChainReg c) :
    d.withinV c = 2 * ∑ i, ((d.layerD c i).shift (-d.means c i)).energy := by
  rw [h.withinV_eq hc,
    ereal_mul_sum _ (fun i => ((h.eBase_layerD hc i).shift _).energy_nonneg)]
  exact Finset.sum_congr rfl (fun i _ => (h.eBase_layerD hc i).variance_eq_energy)

theorem betweenV_smul (d : Deg L ℝ) (c : FChain L) (a : ℝ) :
    (a • d).betweenV c = a ^ 2 * d.betweenV c := by
  rw [betweenV, betweenV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [means_def, deg_smul, smul_eq_mul]
  ring

theorem EBase.variance_smul (h : d.EBase) {a : ℝ} (ha : 0 ≤ a) :
    (a • d).variance = ((a ^ 2 : ℝ) : EReal) * d.variance := by
  rw [variance, variance, h.energy_smul ha, mul_left_comm,
    EReal.mul_sub_of_nonneg_of_ne_top (by positivity) (EReal.coe_ne_top _)]
  congr 1
  rw [← EReal.coe_mul]
  simp only [avg, deg_smul, smul_eq_mul]
  exact congrArg _ (by ring)

theorem EBase.withinV_smul (h : d.EBase) (hc : d.ChainReg c) {a : ℝ} (ha : 0 ≤ a) :
    (a • d).withinV c = ((a ^ 2 : ℝ) : EReal) * d.withinV c := by
  rw [(h.smul ha).withinV_eq ⟨hc.lo, hc.hi⟩, h.withinV_eq hc,
    ereal_mul_sum _ (fun i => (h.eBase_layerD hc i).variance_nonneg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (a • d).layerD c i = a • d.layerD c i := by
    ext
    · rfl
    · simp [layerD, mul_sub]
  rw [this, (h.eBase_layerD hc i).variance_smul ha]

end OAI.NumberTheory.BSD.RADCOM.Deg
