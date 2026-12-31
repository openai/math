module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan

/-!
# Geometry of a stage
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan

open Mask Wide _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {I J W L : Type} {K : GField}
variable (p : Plan I J W L K)

private lemma aff_mono {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Monotone (fun x => a * x + b) :=
  fun _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h ha) _

private lemma aff_sup {a : ℝ} (ha : 0 ≤ a) (b : ℝ) [Finite I] [Nonempty I]
    (f : I → ℝ) : a * (⨆ i, f i) + b = ⨆ i, a * f i + b :=
  Monotone.map_ciSup_of_continuousAt (f := fun x => a * x + b)
    (by fun_prop) (aff_mono ha b) (Finite.bddAbove_range _)

private lemma aff_inf {a : ℝ} (ha : 0 ≤ a) (b : ℝ) [Finite I] [Nonempty I]
    (f : I → ℝ) : a * (⨅ i, f i) + b = ⨅ i, a * f i + b :=
  Monotone.map_ciInf_of_continuousAt (f := fun x => a * x + b)
    (by fun_prop) (aff_mono ha b) (Finite.bddBelow_range _)

variable (B : Band) {a : ℝ} (ha : 0 ≤ a) (v : I → ℝ) (d : ℝ)

lemma head_stage (i q) :
    (p.stage B a v d).head i q = a * p.m.head i q + v i := by
  simp only [Config.head,stage,real_inner_smul_left,Model.head]
  ring

include ha
variable [Finite W] [Nonempty W]

lemma g_stage (q) :
    (p.stage B a v d).g q = a * p.m.g q := by
  simp only [Config.g,stage,real_inner_smul_left]
  simpa [Model.g] using (aff_sup ha 0 (fun i => ⟪p.m.w i,q⟫)).symm

lemma clause_stage (i s j q) :
    (p.stage B a v d).clause i s j q =
      a * p.m.clause i j q + (v i - d * p.T i s j) := by
  rw [Model.clause, aff_sup ha, Config.clause]
  refine iSup_congr fun k => ?_
  simp only [Config.term,stage,real_inner_smul_left]
  ring

/-- F before scaling. -/
def clipped (i : I) (s : Bool) (j : J) (q : Plane) :=
  max (p.m.clause i j q) (p.m.g q + p.pad i s j)

lemma F_stage (i s j q) :
    (p.stage B a v d).F i s j q =
      a * p.clipped i s j q + (v i - d * p.T i s j) := by
  rw [Config.F, p.clause_stage B ha, p.g_stage B ha]
  refine Eq.trans ?_ ((aff_mono ha _).map_max).symm
  refine congrArg (max _) ?_
  simp only [stage]
  ring

lemma F_sub (i s j q) :
    (p.stage B a v d).F i s j q - (p.stage B a v d).d i s j =
      a * (p.clipped i s j q - p.pad i s j) := by
  rw [p.F_stage B ha]
  simp only [stage]; ring

variable [Fintype J] [Nonempty J]

lemma profile_flat (i s q) :
    (p.stage B a v 0).profile i s q =
      a * p.m.f i q + v i := by
  rw [Config.profile, p.head_stage]
  simp only [p.clause_stage B ha,zero_mul,sub_zero]
  rw [← aff_inf ha]
  exact ((aff_mono ha _).map_min).symm

lemma profile_le (h : ∀ i s j, 0 ≤ d * p.T i s j) (i s q) :
    (p.stage B a v d).profile i s q ≤
      a * p.m.f i q + v i := by
  rw [← p.profile_flat B ha v i s, Config.profile, Config.profile]
  refine min_le_min ?_ (le_ciInf fun j =>
    (ciInf_le (Finite.bddBelow_range _) j).trans ?_)
  · rw [p.head_stage,p.head_stage]
  · rw [p.clause_stage B ha,p.clause_stage B ha,zero_mul,sub_zero]
    exact add_le_add le_rfl (sub_le_self _ (h ..))

private def toll (i : I) (s : Bool) (q : Plane) :=
  (∑ j, (p.clipped i s j q - p.pad i s j)) +
    (p.m.head i q - ⨅ j, p.clipped i s j q)⁺

private lemma tax_flat (i s q) :
    (p.stage B a v 0).tax i s q = a * p.toll i s q := by
  simp only [Config.tax, p.F_sub B ha, ← Finset.mul_sum, p.head_stage]
  simp only [p.F_stage B ha,zero_mul,sub_zero]
  rw [← aff_inf ha, add_sub_add_right_eq_sub, ← mul_sub, toll, mul_add]
  congr 1
  simp [posPart, mul_max_of_nonneg _ _ ha]


variable [Fintype I]

def unitFee (m : ℝ) (n : ℕ) := (p.base B 1).fee m n

lemma fee_flat (m n) :
    (p.stage B a v 0).fee m n = a * p.unitFee B m n := by
  let r := p.stage B a v 0
  let u := p.stage B 1 0 0
  have eq : r.maskFee = a * u.maskFee := by
    unfold Config.maskFee
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (∫ q in u.band s, r.tax i s q ∂Λ Plane) = _
    rw [← integral_const_mul]
    congr 1
    funext q
    unfold r u
    rw [p.tax_flat B ha, p.tax_flat B zero_le_one,one_mul]
  have rb : r.bonusFee = 0 := by simp [Config.bonusFee,r,stage]
  have ub : u.bonusFee = 0 := by simp [Config.bonusFee,u,stage]
  change r.fee m n = a * u.fee m n
  rw [Config.fee, Config.fee,eq,rb,ub]
  change n * a * Config.wireRate I J B.near B.far m + 0 + a * u.maskFee =
    a * (n * 1 * Config.wireRate I J B.near B.far m + 0 + u.maskFee)
  ring

lemma fee_base (m n) :
    (p.base B a).fee m n = a * p.unitFee B m n := p.fee_flat B ha 0 m n

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine.Plan
