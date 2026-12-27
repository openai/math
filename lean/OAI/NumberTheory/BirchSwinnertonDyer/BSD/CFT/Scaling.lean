module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProductImpl
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Modulus of multiplication on a completion

Also some helpers for uniformizers and local order.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open MeasureTheory LocalFld
open scoped Pointwise NNReal ENNReal
variable {K : Type} [Field K] [NumberField K] [Places K]

namespace DVR

variable (v : FPlace K)

def ord (x : v.Completionˣ) : ℤ := (LocalFld.ord v.Completion x).toAdd

lemma ord_mul (x y) : ord v (x*y) = ord v x + ord v y := by simp [ord]
lemma ord_div (x y) : ord v (x/y) = ord v x - ord v y := by simp [ord]
lemma ord_zpow (x) (n : ℤ) : ord v (x^n) = n * ord v x := by simp [ord]
lemma ord_pow (x) (n : ℕ) : ord v (x^n) = n * ord v x := by simpa using ord_zpow v x (n:ℤ)

def π : v.Completionˣ :=
  (ord_surjective v.Completion (Multiplicative.ofAdd 1)).choose

lemma ord_pi : ord v (π v) = 1 :=
  congrArg Multiplicative.toAdd (ord_surjective v.Completion (Multiplicative.ofAdd 1)).choose_spec

lemma ord_zero (x) : ord v x = 0 ↔ x ∈ U (.finite v) := by
  rw [U_finite]; exact ord_eq_one _

lemma ord_le (x y) : ord v x ≤ ord v y ↔ ‖(y:v.Completion)‖ ≤ ‖(x:v.Completion)‖ :=
  LocalFld.ord_le _

lemma ord_one : ord v 1 = 0 := by simp [ord]
lemma ord_nonneg (x) : 0 ≤ ord v x ↔ ‖(x:v.Completion)‖ ≤ 1 := by
  rw [← ord_one v,ord_le,Units.val_one,norm_one]

lemma ord_pos (x) : 0 < ord v x ↔ ‖(x:v.Completion)‖ < 1 := by
  rw [← ord_one v,← not_le,ord_le,Units.val_one,norm_one,not_le]

lemma pi_lt : ‖(π v:v.Completion)‖ < 1 := by rw [← ord_pos,ord_pi]; exact zero_lt_one

lemma pi_succ (x : v.Completion) (y : v.Completionˣ) :
    ‖x‖ < ‖(y:v.Completion)‖ ↔ ‖x‖ ≤ ‖((y * π v : _ˣ):v.Completion)‖ := by
  by_cases h : x = 0
  · simp [h]
  lift x to v.Completionˣ using isUnit_iff_ne_zero.mpr h
  rw [← not_le,← ord_le,← ord_le,ord_mul,ord_pi,not_le]
  omega

lemma ord_loc : IsLocallyConstant (ord v) :=
  (isLocallyConstant_ord _).comp _

lemma mod (x) : modAt (.finite v) x = (v.q:ℝ) ^ (-ord v x) := v.modulus_eq x

lemma split (x) : ∃ u ∈ U (.finite v), x = π v ^ (ord v x) * u :=
  ⟨_, (ord_zero _ _).mp (by rw [ord_div,ord_zpow,ord_pi,mul_one,sub_self]),
    (mul_div_cancel _ x).symm⟩

end DVR

private lemma smul_ball {F : Type} [NormedField F] (a : Fˣ) :
    a • Metric.closedBall (0 : F) 1 = Metric.closedBall 0 ‖(a:F)‖ := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem,Metric.mem_closedBall,Metric.mem_closedBall,
    dist_zero_right,dist_zero_right]
  change ‖(↑(a⁻¹) : F) * x‖ ≤ 1 ↔ _
  rw [norm_mul,Units.val_inv_eq_inv_val,norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero),
    mul_one]

private lemma distrib_eq {F : Type} [NormedField F] [ProperSpace F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]
    {a : Fˣ} {r : ℝ} (hr : 0 ≤ r)
    (h : μ (Metric.closedBall 0 ‖(a:F)‖) = ENNReal.ofReal r * μ (Metric.closedBall 0 1)) :
    (distribHaarChar F a : ℝ) = r := by
  suffices distribHaarChar F a = r.toNNReal by rw [this,Real.coe_toNNReal _ hr]
  exact distribHaarChar_eq_of_measure_smul_eq_mul
    (μ.measure_pos_of_mem_nhds (Metric.closedBall_mem_nhds 0 zero_lt_one)).ne'
    (isCompact_closedBall ..).measure_lt_top.ne (by rw [smul_ball]; exact h)

namespace DVR
variable (v : FPlace K)

open IsLocalRing

private lemma volume_one [MeasurableSpace v.Completion] [BorelSpace v.Completion]
    (μ : Measure v.Completion) [μ.IsAddHaarMeasure] :
    μ (Metric.closedBall 0 1) = v.q * μ (Metric.ball 0 1) := by
  let F := v.Completion
  choose x hx using (residue_surjective (R:=LocalInt F))
  let B (i) := (fun y : F => y + -(x i:F)) ⁻¹' Metric.ball 0 1
  have mem (i y) : y ∈ B i ↔ ‖y - (x i:F)‖ < 1 := by simp [B,sub_eq_add_neg]
  have iff (i) (y : LocalInt F) : (y : F) ∈ B i ↔ residue _ y = i := by
    rw [mem]
    exact LocalInt.residue_eq.symm.trans (by rw [hx])
  have sub (i y) (h : y ∈ B i) : ‖y‖ ≤ 1 := by
    rw [← sub_add_cancel y (x i:F)]
    exact (localSubring F).toSubring.add_mem ((mem _ _).mp h).le (x i).property
  have d : Pairwise (Function.onFun Disjoint B) := by
    refine fun i j ne => Set.disjoint_left.mpr (fun y h k => ?_)
    let z : LocalInt F := ⟨y,sub i y h⟩
    exact ne (((iff i z).mp h).symm.trans ((iff j z).mp k))
  have eq : Metric.closedBall 0 1 = ⋃ i, B i := by
    ext y
    rw [Metric.mem_closedBall,dist_zero_right,Set.mem_iUnion]
    exact ⟨fun h => ⟨_,(iff _ ⟨y,h⟩).mpr rfl⟩, by rintro ⟨i,h⟩; exact sub _ _ h⟩
  let := Fintype.ofFinite (LocalRes F)
  rw [eq,measure_iUnion d (fun _ => measurableSet_ball.preimage (measurable_id'.add_const _)),
    tsum_fintype, ← v.card_localRes, Nat.card_eq_fintype_card]
  have m (i) : μ (B i) = μ (Metric.ball 0 1) := measure_preimage_add_right ..
  calc
    _ = ∑ _ : LocalRes F, μ (Metric.ball 0 1) := Finset.sum_congr rfl (fun i _ => m i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma distrib (x : v.Completionˣ) :
    (distribHaarChar v.Completion x : ℝ) = modAt (.finite v) x := by
  borelize v.Completion
  let μ := Measure.addHaar (G:=v.Completion)
  obtain ⟨u,hu,h⟩ := split v x
  have e : (distribHaarChar v.Completion u : ℝ) = 1 := by
    apply distrib_eq (μ:=μ) zero_le_one
    rw [(U_finite v u).mp hu,ENNReal.ofReal_one,one_mul]
  have p : (distribHaarChar v.Completion (π v) : ℝ) = (v.q:ℝ)⁻¹ := by
    have q : 0 < (v.q:ℝ) := by exact_mod_cast v.q_pos
    apply distrib_eq (μ:=μ) (by positivity)
    have s : Metric.closedBall (0 : v.Completion) ‖(π v : v.Completion)‖ = Metric.ball 0 1 := by
      ext y
      simpa using (pi_succ v y 1).symm
    rw [s,volume_one,ENNReal.ofReal_inv_of_pos q,ENNReal.ofReal_natCast,
      ← mul_assoc, ENNReal.inv_mul_cancel,one_mul]
    · exact_mod_cast v.q_pos.ne'
    · exact ENNReal.natCast_ne_top _
  rw [mod]
  conv_lhs => rw [h,map_mul,map_zpow]
  rw [NNReal.coe_mul,e,mul_one,NNReal.coe_zpow,p,inv_zpow,zpow_neg]

end DVR

variable (v : Place K)

private lemma distrib (x : v.Completionˣ) :
    (distribHaarChar v.Completion x : ℝ) = modAt v x := by
  cases v with
  | finite v => exact DVR.distrib v x
  | infinite v =>
    change (distribHaarChar v.Completion (x:v.Completionˣ) : ℝ) =
      ‖(x : v.Completion)‖ ^ Module.finrank ℝ v.Completion
    borelize v.Completion
    apply distrib_eq (μ:=Measure.addHaar (G:=v.Completion)) (by positivity)
    rw [Measure.addHaar_closedBall _ _ (norm_nonneg _),
      Measure.addHaar_closedBall _ _ zero_le_one,
      one_pow,ENNReal.ofReal_one,one_mul]

variable [MeasurableSpace v.Completion] [BorelSpace v.Completion]
    (μ : Measure v.Completion) [μ.IsAddHaarMeasure]

private lemma map_scale (a : v.Completionˣ) :
    μ.map (fun x => (a : v.Completion) * x) =
      ENNReal.ofReal ((modAt v a)⁻¹) • μ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.smul_apply, smul_eq_mul, ← map_inv, ← distrib, ENNReal.ofReal_coe_nnreal,
    distribHaarChar_mul]
  congr 1
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem,inv_inv]
  rfl

lemma integral_scale (a : v.Completionˣ) (f : v.Completion → ℂ) :
    ∫ x, f ((a : v.Completion)*x) ∂μ =
      (modAt v a : ℂ)⁻¹ * ∫ x, f x ∂μ := by
  have e : MeasurableEmbedding (fun x => (a : v.Completion)*x) :=
    (Homeomorph.smul a).measurableEmbedding
  rw [← e.integral_map f, map_scale, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (modAt_pos _ _).le),
    Complex.real_smul,Complex.ofReal_inv]

lemma int_scale {f : v.Completion → ℂ} (h : Integrable f μ) (a : v.Completionˣ) :
    Integrable (fun x => f ((a : v.Completion)*x)) μ := by
  have e : MeasurableEmbedding (fun x => (a : v.Completion)*x) :=
    (Homeomorph.smul a).measurableEmbedding
  apply (e.integrable_map_iff (g:=f)).mp
  rw [map_scale]
  exact h.smul_measure ENNReal.ofReal_ne_top

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
