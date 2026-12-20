module

public import OAI.NumberTheory.BSD.C05.Gauss.Cov
public import OAI.NumberTheory.BSD.C05.Sep.Bits
public import OAI.NumberTheory.BSD.C05.Initial.PermForm
public import OAI.NumberTheory.BSD.C11.B.Initial.Table

/-!
# Probes into the variation and section blocks

The quaternionic input `hprobe` is defined with `Table`. Here we
compute its covariance. We also define the section input `dprobe`
and check the permutation score identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C11.Table

open ShaFiniteness.Stage.Obj GFrame
open scoped Matrix

variable (T : Table) (q : QHerm Bool)

/-- Index in the doubled list. -/
def index : T.Ax ↪ T.Both where
  toFun i := if i.2 then .inr (T.snd i.1) else .inl (T.fst i.1)
  inj' := by
    rintro ⟨i, _|_⟩ ⟨j, _|_⟩ <;> simp

lemma hprobe_stdPair_apply (i : T.Both) (j : T.Ax) (u : Unit) :
    T.hprobe q (stdPair i) j u =
      if T.index j = i then T.scale q • direction q j.2 else 0 := by
  rcases j with ⟨j, _|_⟩ <;> cases i <;>
    simp [hprobe_apply, stdPair, index, Pi.single_apply, ite_smul]

lemma sum_rankOne_hprobe_stdPair (ha : 0 < amplitude q) :
    ∑ i : T.Both, QHerm.rankOne (T.hprobe q (stdPair i)) =
      T.scale q ^ 2 • ∑ j : T.Ax, QHerm.rankOne (QCol.e j) := by
  apply QHerm.ext
  apply Matrix.ext
  intro i j
  simp only [QHerm.sum_m, QHerm.smul_m, Matrix.smul_apply, Matrix.sum_apply,
    QHerm.rankOne_m, Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply,
    QCol.e_apply, T.hprobe_stdPair_apply q]
  simp
  split
  · subst j
    rw [star_smul, star_trivial, mul_smul_comm, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, direction_norm q ha,
      smul_smul, ← pow_two]
    simp
  · simp

lemma sum_eval_hprobe_stdPair (ha : 0 < amplitude q) (A : QHerm T.Ax) :
    ∑ i : T.Both, A.eval (T.hprobe q (stdPair i)) =
      T.scale q ^ 2 * ∑ j : T.Ax, A.eval (QCol.e j) := by
  simp only [← QHerm.inner_rankOne, ← inner_sum,
    T.sum_rankOne_hprobe_stdPair q ha, real_inner_smul_right]

def dscale : ℝ := √((4 * √T.count)⁻¹)

lemma dscale_pos : 0 < T.dscale :=
  Real.sqrt_pos.2 (inv_pos.2 (mul_pos (by norm_num) (Real.sqrt_pos.2 T.count_pos)))

lemma dscale_sq : T.dscale ^ 2 = (4 * √T.count)⁻¹ :=
  Real.sq_sqrt (by positivity)

variable (δ : Bits T.P)

def orient : T.Both → ℝ
  | .inl i => if δ i = 0 then -1 else 1
  | .inr _ => 1

lemma orient_sq (i : T.Both) : T.orient δ i ^ 2 = 1 := by
  cases i <;> simp [orient]

def dprobe : Pair T.P →ₗ[ℝ] (T.Both → ℝ) where
  toFun z i := T.dscale * T.orient δ i * coordPair i z
  map_add' z z' := by ext i; cases i <;> simp [coordPair, mul_add]
  map_smul' t z := by ext i; cases i <;> simp [coordPair, mul_left_comm]

lemma dprobe_inl (z : Pair T.P) (i : T.P) :
    T.dprobe δ z (.inl i) = T.dscale * T.orient δ (.inl i) * z.1 i := rfl

lemma dprobe_inr (z : Pair T.P) (i : T.P) :
    T.dprobe δ z (.inr i) = T.dscale * z.2 i :=
  congrArg (· * z.2 i) (mul_one T.dscale)

lemma dprobe_stdPair (i : T.Both) :
    T.dprobe δ (stdPair i) = (T.dscale * T.orient δ i) • Pi.single i 1 := by
  ext j
  cases i <;> cases j <;>
    simp [dprobe_inl, dprobe_inr, stdPair, orient, Pi.single_apply]
  split
  · subst_vars; rfl
  · rfl

lemma dprobe_apply (z : Pair T.P) (i : T.Both) :
    T.dprobe δ z i = T.dscale * T.orient δ i * coordPair i z := rfl

variable (s : T.Row) (A : Herm T.Both ℝ)
  (hll : ∀ i j, A (.inl i) (.inl j) = 0)
  (hrr : ∀ i j, A (.inr i) (.inr j) = 0)
  (hlr : ∀ i j, A (.inl i) (.inr j) =
    if T.π s i = j then 2 * T.orient δ (.inl i) else 0)

include hll hrr hlr

lemma permForm_entries (i j : T.Both) :
    T.dscale * T.orient δ i * (T.dscale * T.orient δ j) * A i j =
      Sep.permForm (T.π s) i j := by
  have key (i j : T.P) :
      T.dscale * T.orient δ (.inl i) * (T.dscale * T.orient δ (.inr j)) *
        A (.inl i) (.inr j) = Sep.permForm (T.π s) (.inl i) (.inr j) := by
    rw [hlr, Sep.permForm_lr, show T.orient δ (.inr j) = 1 from rfl, mul_one]
    split
    · calc
        _ = T.dscale ^ 2 * T.orient δ (.inl i) ^ 2 * 2 := by ring
        _ = _ := by
          rw [T.orient_sq, mul_one, T.dscale_sq]
          simp only [count, mul_inv, one_div]
          ring
    · simp
  cases i <;> cases j
  · simp [hll]
  · exact key ..
  · rw [A.symm, mul_comm (_ * _) (_ * _), key, Herm.symm]
  · simp [hrr]

lemma dot_dprobe (z w : Pair T.P) :
    T.dprobe δ z ⬝ᵥ (A.mat *ᵥ T.dprobe δ w) =
      (Sep.permBilin (T.π s) z.1 w.2 + Sep.permBilin (T.π s) w.1 z.2) / 2 := by
  refine Eq.trans ?_ (Sep.dot_permForm (T.π s) (fun i => coordPair i z)
    (fun i => coordPair i w))
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← T.permForm_entries δ s A hll hrr hlr i j, dprobe_apply, dprobe_apply]
  ring

lemma quad_dprobe (z : Pair T.P) :
    A.quad (T.dprobe δ z) = Sep.permBilin (T.π s) z.1 z.2 := by
  rw [Herm.quad_eq, star_trivial, T.dot_dprobe δ s A hll hrr hlr]
  ring

end OAI.NumberTheory.BSD.C11.Table
