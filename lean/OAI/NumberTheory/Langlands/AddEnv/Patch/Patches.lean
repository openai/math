module

public import OAI.NumberTheory.Langlands.AddEnv.Pad.Pair
public import Mathlib.Data.DFinsupp.Order
public import OAI.NumberTheory.Langlands.AddEnv.Stamp
import OAI.NumberTheory.Langlands.AR.Determinant

/-! # Simultaneous finite lattice modifications and corrected degree -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddEnv

open scoped Ac

set_option autoImplicit false

variable {I : Type} {n : I → ℝ} {R : AR n}

open scoped Classical

abbrev Patch (S : R.Stationary) (X : R.C) := Π₀ v, Pad S v X

namespace Patch
variable {S : R.Stationary} {X Y : R.C}
variable (p : Patch S X) (q : Patch S Y)

def plus : Patch S (bip X Y) :=
  DFinsupp.zipWith (fun _ => Pad.plus) (fun _ => Pad.plus_zero) p q

lemma plus_val (v : I) : p.plus q v = Pad.plus (p v) (q v) := rfl

def turn (a : I →₀ ℝ) : Patch S X :=
  DFinsupp.zipWith (fun _ => shift) (fun _ => shift_zero _) p (finsuppEquivDFinsupp a)

def fees (U : Sb (R.gen X)) : I →₀ ℝ :=
  finsuppEquivDFinsupp.symm
    (DFinsupp.mapRange (fun _ => Pad.fee U) (fun _ => Pad.fee_zero U) p)

lemma turn_val (a : I →₀ ℝ) (v : I) : p.turn a v = shift (p v) (a v) := rfl
lemma fees_val (U : Sb (R.gen X)) (v : I) : p.fees U v = Pad.fee U (p v) := rfl

lemma turn_plus (a : I →₀ ℝ) : (p.plus q).turn a = (p.turn a).plus (q.turn a) :=
  DFinsupp.ext fun _ => Pad.shift_plus ..

lemma turn_zero : p.turn 0 = p := DFinsupp.ext fun _ => shift_zero _
lemma turn_add (a b : I →₀ ℝ) : p.turn (a+b) = (p.turn a).turn b :=
  DFinsupp.ext fun _ => (shift_shift ..).symm

lemma turn_mono : Monotone p.turn := fun _ _ h v => shift_mono le_rfl (h v)

def d (U : Sb (R.gen X)) : EReal := R.d X U + weight n (p.fees U)

lemma d_ne_top (U : Sb (R.gen X)) : p.d U ≠ ⊤ :=
  EReal.add_ne_top (R.d_ne_top X U) (EReal.coe_ne_top _)
lemma d_bot : p.d ⊥ = 0 := by
  have : p.fees ⊥ = 0 := Finsupp.ext fun _ => Pad.fee_bot _
  simp [d, this]

lemma d_top_ne_bot : p.d ⊤ ≠ ⊥ := by simp [d, R.d_top_ne_bot]

lemma d_plus (U : Sb (R.gen X)) (V : Sb (R.gen Y)) :
    (p.plus q).d (R.gen.prodSb U V) = p.d U + q.d V := by
  have : (p.plus q).fees (R.gen.prodSb U V) = p.fees U + q.fees V :=
    Finsupp.ext fun _ => by simp only [Finsupp.add_apply, fees_val, plus_val, Pad.fee_plus]
  rw [d, this, R.d_prodSb, map_add, EReal.coe_add, add_add_add_comm]
  rfl

lemma d_swap (U : Sb (R.gen (bip X Y))) :
    (q.plus p).d ((R.gen.map (bip.swap X Y).hom).push U) = (p.plus q).d U := by
  unfold d
  rw [R.d_iso]
  refine congrArg (fun z => R.d _ U + weight n z) (Finsupp.ext fun v => ?_)
  simp only [fees_val, plus_val]
  exact Pad.fee_swap ..

lemma d_assoc {Z : R.C} (r : Patch S Z) (U : Sb (R.gen (bip (bip X Y) Z))) :
    (p.plus (q.plus r)).d ((R.gen.map (bip.assoc X Y Z).hom).push U) =
      ((p.plus q).plus r).d U := by
  unfold d
  rw [R.d_iso]
  refine congrArg (fun z => R.d _ U + weight n z) (Finsupp.ext fun v => ?_)
  simp only [fees_val, plus_val]
  exact Pad.fee_assoc ..

lemma weight_fees (U : Sb (R.gen X)) :
    weight n (p.fees U) = ∑ v ∈ p.support, n v * Pad.fee U (p v) := by
  refine Finsupp.sum_of_support_subset (p.fees U) ?_ (fun v t => n v * t) (fun _ _ => mul_zero _)
  intro v h
  rw [Finsupp.mem_support_iff, fees_val] at h
  exact DFinsupp.mem_support_iff.mpr fun z => h (by simp [z])

lemma d_super (U V : Sb (R.gen X)) :
    p.d U + p.d V ≤ p.d (U ⊔ V) + p.d (U ⊓ V) := by
  choose a b h using fun v => Pad.fee_super U V (p v)
  simp only [d, weight_fees]
  rw [add_add_add_comm, add_add_add_comm (R.d _ (_ ⊔ _))]
  refine le_trans ?_ (add_le_add (R.angle_defect U V p.support a b) le_rfl)
  rw [add_assoc (R.d _ _ + _) _ (_ + _)]
  refine add_le_add le_rfl ?_
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v _ => ?_)
  rw [← mul_add, ← mul_add, ← mul_add, add_comm (R.defect ..)]
  exact mul_le_mul_of_nonneg_left (h v) (R.n_pos v).le

lemma d_bdd : ∃ c : ℝ, ∀ U, p.d U ≤ c := by
  obtain ⟨a,ha⟩ := R.d_bdd X
  choose b hb using fun v => Pad.fee_bdd (p v)
  refine ⟨a + ∑ v ∈ p.support, n v * b v, fun U => ?_⟩
  rw [d, weight_fees, EReal.coe_add]
  exact add_le_add (ha U) (EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (hb v U) (R.n_pos v).le)))

open Filter Topology

lemma d_usc (U : Sb (R.gen X)) (r : ℝ) (h : p.d U < r) : ∀ᶠ V in 𝓝 U, p.d V < r := by
  have c : Continuous fun V => weight n (p.fees V) := by
    simp only [weight_fees]
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (Pad.continuous_fee _)
  have gap : R.d X U < ↑(r - weight n (p.fees U)) := by
    rwa [EReal.coe_sub, EReal.lt_sub_iff_add_lt (by simp) (by simp)]
  obtain ⟨a,l,b⟩ := EReal.exists_between_coe_real gap
  rw [EReal.coe_lt_coe_iff, lt_sub_comm] at b
  obtain ⟨ε,e,k⟩ := R.d_usc X U a l
  filter_upwards [Metric.ball_mem_nhds U e, c.continuousAt.eventually (gt_mem_nhds b)] with V hv w
  rw [show r = a + (r-a) by ring, EReal.coe_add]
  refine EReal.add_lt_add (k V ?_) (EReal.coe_lt_coe_iff.mpr w)
  rw [← Sb.dist_eq, dist_comm]
  exact hv

lemma graph_iff (f : Mor X Y) :
    p.d ⊤ ≤ (p.plus q).d (R.gen.graphSb (R.gen.map f)) ↔ ∀ v, Pad.Allows (p v) (q v) f := by
  rw [d, d, R.d_graphSb,
    ← R.coe_deg, (EReal.addLECancellable_coe _).add_le_add_iff_left,
    EReal.coe_le_coe_iff]
  have le : (p.plus q).fees (R.gen.graphSb (R.gen.map f)) ≤ p.fees ⊤ :=
    fun _ => by rw [fees_val, fees_val, plus_val]; exact Pad.graph_fee_le ..
  rcases le.lt_or_eq with h | h
  · exact iff_of_false ((weight_strict R.n_pos) h).not_ge fun k => h.ne (Finsupp.ext k)
  · exact iff_of_true (by rw [h]) fun v => DFunLike.congr_fun h v

lemma d_turn (a : I →₀ ℝ) (U : Sb (R.gen X)) :
    (p.turn a).d U = p.d U + (weight n a * rk U : ℝ) := by
  have e : (p.turn a).fees U = p.fees U + rk U • a := Finsupp.ext fun v => by
    rw [fees_val, turn_val, Pad.fee_shift, Finsupp.add_apply, fees_val, mul_comm]
    rfl
  have w : weight n (rk U • a) = weight n a * rk U := by
    change (_ • a).sum (fun v t => n v * t) = _
    rw [Finsupp.sum_smul_index (fun _ => mul_zero _), Finsupp.sum, weight_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [d, d, e, map_add, w, EReal.coe_add, add_assoc]

lemma d_order (a b : I →₀ ℝ) (U : Sb (R.gen (bip X Y))) :
    (p.plus (q.turn a)).d U + (p.plus (q.turn b)).d U =
    (p.plus (q.turn (a⊓b))).d U + (p.plus (q.turn (a⊔b))).d U := by
  unfold d
  rw [add_add_add_comm, add_add_add_comm (R.d _ _) _ (R.d _ _)]
  refine congrArg ((R.d _ U + R.d _ U) + ·) ?_
  rw [← EReal.coe_add, ← EReal.coe_add, ← map_add, ← map_add]
  refine congrArg (fun z => (weight n z : EReal)) ?_
  ext v
  simp only [Finsupp.add_apply, fees_val, plus_val, turn_val, Finsupp.inf_apply, Finsupp.sup_apply]
  rcases le_total (a v) (b v) with h|h
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]

lemma d_zero (U : Sb (R.gen X)) : d (0 : Patch S X) U = R.d X U := by
  have : fees (0 : Patch S X) U = 0 := Finsupp.ext fun _ => by
    simp [fees_val]
  simp [d, this]

end Patch
end OAI.NumberTheory.Langlands.AddEnv
