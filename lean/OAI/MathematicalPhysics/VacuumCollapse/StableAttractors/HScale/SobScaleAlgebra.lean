module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleBasic
public import Mathlib.Analysis.Normed.Lp.lpSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Basic algebra and estimates on scales

`Sq` and `Bd` calculus and the bridges to summability, `lp` and `Has`.
Key steps for a typical proof:

* `h.bd`: a matching bound given membership.
* `b.has`, `b.norm_le`: membership and norm estimate given a bound.
* `b.lower`, `b.mono`: lower order, raise radius (separately).

We also show that `ok` on moderate data amounts to `write (read x) = x`
(`Has.write_read`, `bd_of_fixed`). This gives a concise proof of closure
under linear combinations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale

open scoped FastAdditive
set_option autoImplicit false

@[expose] public section
noncomputable section

abbrev L2 (I : Type) := ↥(lp (fun _ : I => ℂ) 2)

section Sequences

variable {I : Type}

lemma mem_l2 {a : I → ℂ} : Memℓp a 2 ↔ Summable fun i => ‖a i‖^2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

lemma norm_l2 (x : L2 I) : √(∑' i, ‖x i‖^2) = ‖x‖ := by
  have h := lp.norm_rpow_eq_tsum (by norm_num) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [← h, Real.sqrt_sq (_root_.norm_nonneg x)]

/-- Weighting map. -/
def weight (w : I → ℝ) (s : ℝ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun a i := (w i ^ s : ℝ) • a i
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' z a := funext fun i => smul_comm (w i ^ s : ℝ) z (a i)

/-- Weighted ℓ² norm (used under `Sq`). -/
def sqNorm (w : I → ℝ) (s : ℝ) (a : I → ℂ) : ℝ := √(∑' i, (w i ^ s * ‖a i‖)^2)

variable {w : I → ℝ} {a b : I → ℂ} {s t r q : ℝ}

lemma weight_apply (i : I) : weight w s a i = (w i ^ s : ℝ) • a i := rfl

variable (hw : ∀ i, 1 ≤ w i)

include hw in
lemma weight_add : weight w s (weight w t a) = weight w (s+t) a := by
  funext i
  rw [weight_apply, weight_apply, weight_apply, ← mul_smul,
    Real.rpow_add (zero_lt_one.trans_le (hw i))]

lemma weight_zero : weight w 0 a = a := by funext i; rw [weight_apply, Real.rpow_zero, one_smul]

include hw in
lemma weight_left : weight w (-s) (weight w s a) = a := by
  rw [weight_add hw, neg_add_cancel, weight_zero]

include hw in
lemma weight_right : weight w s (weight w (-s) a) = a := by
  rw [weight_add hw, add_neg_cancel, weight_zero]

lemma norm_weight_sq (i : I) : ‖weight w s a i‖^2 = (w i ^ s * ‖a i‖)^2 := by
  rw [weight_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]

lemma sqNorm_l2 {x : L2 I} (e : weight w s a = ⇑x) : sqNorm w s a = ‖x‖ := by
  unfold sqNorm
  simp_rw [← norm_weight_sq, e]
  exact norm_l2 x

lemma Sq.summable (h : Sq w s a r) : Summable fun i => (w i ^ s * ‖a i‖)^2 :=
  summable_of_sum_le (fun _ => sq_nonneg _) h.sums

lemma Sq.mono (h : Sq w s a r) (le : r ≤ q) : Sq w s a q :=
  ⟨h.nonneg.trans le, fun F => (h.sums F).trans (pow_le_pow_left₀ h.nonneg le _)⟩

lemma Sq.sqNorm_le (h : Sq w s a r) : sqNorm w s a ≤ r :=
  Real.sqrt_le_iff.mpr ⟨h.nonneg, h.summable.tsum_le_of_sum_le h.sums⟩

lemma sq_of_summable (h : Summable fun i => (w i ^ s * ‖a i‖)^2) :
    Sq w s a (sqNorm w s a) := by
  refine ⟨Real.sqrt_nonneg _, fun F => ?_⟩
  rw [sqNorm, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
  exact h.sum_le_tsum F fun _ _ => sq_nonneg _

lemma sq_of_mem (h : Memℓp (weight w s a) 2) : Sq w s a (sqNorm w s a) := by
  apply sq_of_summable
  simp_rw [← norm_weight_sq]
  exact mem_l2.mp h

lemma sq_of_l2 {x : L2 I} (e : weight w s a = ⇑x) (hx : ‖x‖ ≤ r) : Sq w s a r := by
  apply (sq_of_mem (by rw [e]; exact lp.memℓp _)).mono
  rwa [sqNorm_l2 e]

lemma Sq.mem (h : Sq w s a r) : Memℓp (weight w s a) 2 := by
  rw [mem_l2]
  simp_rw [norm_weight_sq]
  exact h.summable

lemma Sq.l2 (h : Sq w s a r) : ∃ x : L2 I, weight w s a = ⇑x ∧ ‖x‖ ≤ r :=
  ⟨⟨_, h.mem⟩, rfl, (sqNorm_l2 rfl).symm.trans_le h.sqNorm_le⟩

lemma sq_zero : Sq w s 0 0 := ⟨le_rfl, fun F => by simp⟩

lemma Sq.add (ha : Sq w s a r) (hb : Sq w s b q) : Sq w s (a+b) (r+q) := by
  obtain ⟨x, ex, hx⟩ := ha.l2
  obtain ⟨y, ey, hy⟩ := hb.l2
  refine sq_of_l2 ?_ ((norm_add_le x y).trans (add_le_add hx hy))
  rw [map_add, ex, ey]
  rfl

lemma Sq.smul (z : ℂ) (ha : Sq w s a r) : Sq w s (z • a) (‖z‖ * r) := by
  obtain ⟨x, ex, hx⟩ := ha.l2
  apply sq_of_l2 (x := z • x)
  · rw [map_smul, ex]
    rfl
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hx (_root_.norm_nonneg z)

lemma Sq.comp_inj {J : Type} {w' : J → ℝ} {b : J → ℂ} (ha : Sq w s a r) {f : J → I}
    (hf : Function.Injective f)
    (hle : ∀ i, (w' i ^ t * ‖b i‖)^2 ≤ (w (f i) ^ s * ‖a (f i)‖)^2) :
    Sq w' t b r := by
  classical
  refine ⟨ha.nonneg, fun F => le_trans ?_ (ha.sums (F.image f))⟩
  rw [Finset.sum_image hf.injOn]
  exact Finset.sum_le_sum fun i _ => hle i

include hw in
lemma Sq.lower (ha : Sq w s a r) (le : t ≤ s) : Sq w t a r :=
  ha.comp_inj Function.injective_id fun i =>
    pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hw i)) _) (_root_.norm_nonneg _))
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hw i) le)
        (_root_.norm_nonneg _)) _

lemma Sq.moderate (ha : Sq w s a r) : Moderate w a := ⟨_, _, ha⟩

end Sequences

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  (S : HScale E) {s t r q : ℝ} {x y : E}

def readLinear : E →ₗ[ℂ] (S.Idx → ℂ) where
  toFun := S.read
  map_add' := S.read_add
  map_smul' := S.read_smul

lemma read_zero : S.read 0 = 0 := map_zero S.readLinear

lemma read_neg (x : E) : S.read (-x) = -S.read x := map_neg S.readLinear x

lemma read_sub (x y : E) : S.read (x-y) = S.read x - S.read y := map_sub S.readLinear x y

lemma w_pos (i : S.Idx) : 0 < S.w i := zero_lt_one.trans_le (S.one_le i)

lemma norm_nonneg (s : ℝ) (x : E) : 0 ≤ S.norm s x := Real.sqrt_nonneg _

lemma norm_sq (s : ℝ) (x : E) :
    S.norm s x ^ 2 = ∑' i, (S.w i ^ s * ‖S.read x i‖)^2 :=
  Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

variable {S}

lemma Bd.has (h : S.Bd s x r) : S.Has s x := ⟨_, h⟩

lemma Bd.mono (h : S.Bd s x r) (le : r ≤ q) : S.Bd s x q :=
  ⟨h.toSq.mono le, h.ok⟩

lemma Bd.lower (h : S.Bd s x r) (le : t ≤ s) : S.Bd t x r :=
  ⟨h.toSq.lower S.one_le le, h.ok⟩

lemma Has.lower (h : S.Has s x) (le : t ≤ s) : S.Has t x :=
  let ⟨_, hb⟩ := h; (hb.lower le).has

lemma Bd.norm_le (h : S.Bd s x r) : S.norm s x ≤ r := h.toSq.sqNorm_le

lemma Has.bd (h : S.Has s x) : S.Bd s x (S.norm s x) :=
  let ⟨_, hb⟩ := h; ⟨sq_of_summable hb.toSq.summable, hb.ok⟩

lemma bd_iff : S.Bd s x r ↔ S.Has s x ∧ S.norm s x ≤ r :=
  ⟨fun h => ⟨h.has, h.norm_le⟩, fun ⟨h, le⟩ => h.bd.mono le⟩

lemma Has.ok (h : S.Has s x) : S.ok x := h.bd.ok

lemma Has.reg (h : S.Has s x) : S.Reg x := ⟨_, h⟩

lemma Has.moderate (h : S.Has s x) : Moderate S.w (S.read x) := h.bd.toSq.moderate

lemma Has.summable (h : S.Has s x) : Summable fun i => (S.w i ^ s * ‖S.read x i‖)^2 :=
  h.bd.toSq.summable

lemma has_iff : S.Has s x ↔ S.ok x ∧ Summable fun i => (S.w i ^ s * ‖S.read x i‖)^2 :=
  ⟨fun h => ⟨h.ok, h.summable⟩, fun ⟨ho, h⟩ => ⟨_, sq_of_summable h, ho⟩⟩

lemma Has.write_read (h : S.Has s x) : S.write (S.read x) = x := S.write_read h.ok h.moderate

lemma bd_of_fixed (h : Sq S.w s (S.read x) r) (e : S.write (S.read x) = x) : S.Bd s x r :=
  ⟨h, by rw [← e]; exact S.ok_write h.moderate⟩

lemma Has.norm_mono (h : S.Has s x) (le : t ≤ s) : S.norm t x ≤ S.norm s x :=
  (h.bd.lower le).norm_le

variable (S)

lemma write_zero : S.write 0 = 0 := by
  simpa only [zero_smul] using S.write_smul 0 (sq_zero (s := 0)).moderate

lemma bd_zero (s : ℝ) : S.Bd s 0 0 :=
  bd_of_fixed (by rw [S.read_zero]; exact sq_zero) (by rw [S.read_zero, S.write_zero])

lemma has_zero (s : ℝ) : S.Has s 0 := (S.bd_zero s).has

@[simp] lemma norm_zero (s : ℝ) : S.norm s 0 = 0 :=
  le_antisymm (S.bd_zero s).norm_le (S.norm_nonneg _ _)

/-- Projection cost. -/
def cost (s : ℝ) : ℝ := max 1 (S.write_bdd s).choose

lemma cost_nonneg (s : ℝ) : 0 ≤ S.cost s := zero_le_one.trans (le_max_left _ _)

lemma bd_write {a} (h : Sq S.w s a r) : S.Bd s (S.write a) (S.cost s * r) :=
  ⟨((S.write_bdd s).choose_spec h).mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h.nonneg),
   S.ok_write h.moderate⟩

lemma has_write {a} (h : Sq S.w s a r) : S.Has s (S.write a) := (S.bd_write h).has

variable {S}

lemma Bd.add (hx : S.Bd s x r) (hy : S.Bd s y q) : S.Bd s (x+y) (r+q) := by
  apply bd_of_fixed
  · rw [S.read_add]
    exact hx.toSq.add hy.toSq
  · rw [S.read_add, S.write_add hx.has.moderate hy.has.moderate,
      hx.has.write_read, hy.has.write_read]

lemma Bd.smul (z : ℂ) (h : S.Bd s x r) : S.Bd s (z • x) (‖z‖ * r) := by
  apply bd_of_fixed
  · rw [S.read_smul]
    exact h.toSq.smul z
  · rw [S.read_smul, S.write_smul z h.has.moderate, h.has.write_read]

lemma Bd.neg (h : S.Bd s x r) : S.Bd s (-x) r := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using h.smul (-1)

lemma Bd.sub (hx : S.Bd s x r) (hy : S.Bd s y q) : S.Bd s (x-y) (r+q) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Has.add (hx : S.Has s x) (hy : S.Has s y) : S.Has s (x+y) := (hx.bd.add hy.bd).has

lemma Has.smul (z : ℂ) (h : S.Has s x) : S.Has s (z • x) := (h.bd.smul z).has

lemma Has.neg (h : S.Has s x) : S.Has s (-x) := h.bd.neg.has

lemma Has.sub (hx : S.Has s x) (hy : S.Has s y) : S.Has s (x-y) := (hx.bd.sub hy.bd).has

lemma Has.norm_add_le (hx : S.Has s x) (hy : S.Has s y) :
    S.norm s (x+y) ≤ S.norm s x + S.norm s y :=
  (hx.bd.add hy.bd).norm_le

lemma Has.norm_sub_le (hx : S.Has s x) (hy : S.Has s y) :
    S.norm s (x-y) ≤ S.norm s x + S.norm s y :=
  (hx.bd.sub hy.bd).norm_le

lemma Bd.coord (h : S.Bd s x r) (i : S.Idx) : S.w i ^ s * ‖S.read x i‖ ≤ r := by
  have hi := h.sums {i}
  rw [Finset.sum_singleton] at hi
  exact le_of_sq_le_sq hi h.nonneg

lemma Bd.coord_le (h : S.Bd s x r) (i : S.Idx) : ‖S.read x i‖ ≤ S.w i ^ (-s) * r := by
  rw [Real.rpow_neg (S.w_pos i).le]
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (S.w_pos i) s)).mpr (h.coord i)

lemma Bd.eq_zero (h : S.Bd s x 0) : x = 0 := by
  apply S.read_injective
  rw [S.read_zero]
  funext i
  have hi := h.coord_le i
  rw [mul_zero, norm_le_zero_iff] at hi
  exact hi

lemma Has.norm_eq_zero (h : S.Has s x) : S.norm s x = 0 ↔ x = 0 :=
  ⟨fun e => (h.bd.mono e.le).eq_zero, fun e => by rw [e, norm_zero]⟩

lemma Has.norm_neg (h : S.Has s x) : S.norm s (-x) = S.norm s x := by
  refine le_antisymm h.bd.neg.norm_le ?_
  simpa only [neg_neg] using h.neg.bd.neg.norm_le

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale
