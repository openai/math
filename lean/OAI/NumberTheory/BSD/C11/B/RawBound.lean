module
public import OAI.NumberTheory.BSD.C11.B.PairBound
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Raw error on words versus additive correction

First, split the raw error as bare plus covariance using contraction moments
on rank-one inputs. The covariance form adds over letters by independence.
Next, use the estimate on bare error, splitting the moment variance term by
independence again. This gives a lower bound on raw error in terms of additive
correction and *mean* moment residual.
-/

set_option autoImplicit false
noncomputable section
open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10

open QHerm Tally StrongArtin.Marked

variable {pos row idx axis : Type} [Fintype idx]

namespace Schedule

section

variable (S : Schedule pos row)
variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable (L : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : idx → row → V)

lemma covariance :
    (S.law idx).avg (fun a => L (∑ i, f i (a i)) (∑ i, f i (a i))) -
      L (∑ i, S.wt.avg (f i)) (∑ i, S.wt.avg (f i)) =
    ∑ i, (S.wt.avg (fun r => L (f i r) (f i r)) - L (S.wt.avg (f i)) (S.wt.avg (f i))) := by
  classical
  simp only [map_sum, LinearMap.sum_apply, Law.avg_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  · rw [law_avg_eval S i (fun r => L (f i r) (f i r))]
  · intro j h
    rw [sub_eq_zero]
    unfold law
    rw [Law.avg_pi_resample _ i]
    simp only [Function.update_self, Function.update_of_ne h, Law.avg_map_linear]
    refine Eq.trans (S.law_avg_eval j (fun r => L (f j r) _)) ?_
    exact S.wt.avg_map_linear (L.flip _) (f j)

lemma covariance_self (μ : Law row) (g : row → V) :
    μ.avg (fun r => L (g r) (g r)) - L (μ.avg g) (μ.avg g) =
    μ.avg (fun r => L (g r - μ.avg g) (g r - μ.avg g)) := by
  have e : μ.avg (fun r => L (g r) (μ.avg g)) = L (μ.avg g) (μ.avg g) :=
    μ.avg_map_linear (L.flip _) g
  simp only [map_sub, LinearMap.sub_apply, Law.avg_sub, Law.avg_const,
    Law.avg_map_linear, e]
  ring

end

@[expose] public def cut (c : axis ≃ idx × pos) (i : idx) : QCol axis →ₗ[ℝ] QCol pos where
  toFun x := x.submatrix (fun p => c.symm (i,p)) id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype idx] in
public lemma cut_apply (c : axis ≃ idx × pos) (i : idx) (x : QCol axis) (p : pos) (u : Unit) :
    cut c i x p u = x (c.symm (i,p)) u := rfl

abbrev Tri := ℝ × ℝ × Matrix Unit Unit ℍ

def triL (a : ℝ) : Tri →ₗ[ℝ] Tri →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun u v => u.1 * v.2.1 - a⁻¹ * ⟪u.2.2, v.2.2⟫) ?_ ?_ ?_ ?_ <;>
    intros <;> simp [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] <;> ring

section

variable [Fintype axis] [Fintype pos] [DecidableEq idx]

def tri (x y : QCol axis) : QHerm axis →ₗ[ℝ] Tri where
  toFun q := (q.eval x, q.eval y, xᴴ * q.m * y)
  map_add' _ _ := by simp [Matrix.add_mul, Matrix.mul_add]
  map_smul' _ _ := by simp

lemma tri_self (x y : QCol axis) (a : ℝ) (q : QHerm axis) :
    contract a q (rankOne x) (rankOne y) = triL a (tri x y q) (tri x y q) := by
  simp [triL, tri, contract_rankOne]

lemma tri_block (c : axis ≃ idx × pos) (x y : QCol axis) (q : idx → QHerm pos) :
    tri x y (blocks c q) = ∑ i, tri (cut c i x) (cut c i y) (q i) := by
  ext : 2
  · rw [Prod.fst_sum]; exact eval_blocks c q x
  · rw [Prod.snd_sum, Prod.fst_sum]; exact eval_blocks c q y
  · simp only [tri, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_sum]
    ext j k : 1
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, cut_apply]
    rw [← c.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← c.symm.sum_comp, Fintype.sum_prod_type]
    simp [mul_ite]

end

variable (S : Schedule pos row)
variable (c : axis ≃ idx × pos × Bool)
variable [Fintype pos]

public lemma contract_split [Fintype axis] [DecidableEq idx] [DecidableEq pos]
    (a : ℝ) (q : QHerm Bool) (x y : QCol axis) :
    (S.law idx).avg (fun r => contract a (S.wordMu q c r) (rankOne x) (rankOne y)) -
      contract a (S.wordCenter q c) (rankOne x) (rankOne y) =
    ∑ i, S.wt.avg (fun r => contract a (S.mu q r - S.center q)
        (rankOne (cut c i x)) (rankOne (cut c i y))) := by
  simp only [tri_self, wordMu, wordCenter, tri_block, center, map_sub (tri _ _),
    ← Law.avg_map_linear _ (tri _ _)]
  rw [S.covariance (triL a) (fun i r => tri (cut c i x) (cut c i y) (S.mu q r))]
  simp only [covariance_self]

@[expose] public def reshuffle (r : row) : QCol (pos × Bool) →ₗ[ℝ] QCol (pos × Bool) where
  toFun x := x.submatrix (S.reordering r) id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[expose] public def tally (s t : Bit) (r : row) :
    QCol (pos × Bool) →ₗ[ℝ] QCol (pos × Bool) →ₗ[ℝ] ℝ :=
  (moment s t).compl₁₂ (S.reshuffle r) (S.reshuffle r)

/-- Mean moment on letter. -/
@[expose] public def mean (s t : Bit) :
    QCol (pos × Bool) →ₗ[ℝ] QCol (pos × Bool) →ₗ[ℝ] ℝ :=
  S.wt.avg (S.tally s t)

public lemma mean_apply (s t : Bit) (x y : QCol (pos × Bool)) :
    S.mean s t x y = S.wt.avg (fun r => S.tally s t r x y) := by
  simp [mean, Law.avg]

/-- Squared mean tensor norm on word. -/
@[expose] public def residual (x y : QCol axis) :=
  ∑ s, ∑ t, (∑ i, S.mean s t (cut c i x) (cut c i y)) ^ 2

lemma tally_same (s t : Fin 4) (b : Bool) (r : row) (x y : QCol (pos × Bool)) :
    S.tally (b,s) (b,t) r x y = moment (b,s) (b,t) x y := by
  simp only [tally, LinearMap.compl₁₂_apply, moment_apply]
  cases b
  · rfl
  · symm
    rw [← Equiv.sum_comp (S.mate r)]
    rfl

def shuffled (r : idx → row) (x : QCol axis) := x.submatrix (S.matched c r) id

lemma moment_shuffled (s t : Bit) (r : idx → row) (x y : QCol axis) :
    moment s t (S.shuffled c r x) (S.shuffled c r y) =
      ∑ i, S.tally s t (r i) (cut c i x) (cut c i y) := by
  simp only [tally, LinearMap.compl₁₂_apply, moment_apply, Fintype.sum_prod_type]
  rfl

def packet (s t : Bit) (x y : QCol (pos × Bool)) : ℝ :=
  S.wt.avg (fun r => S.tally s t r x y ^ 2) - (S.mean s t x y)^2

lemma moment_split (s t : Bit) (x y : QCol axis) :
    (S.law idx).avg (fun r => moment s t (S.shuffled c r x) (S.shuffled c r y)^2) -
      (∑ i, S.mean s t (cut c i x) (cut c i y)) ^ 2 =
    ∑ i, S.packet s t (cut c i x) (cut c i y) := by
  simp only [packet, mean_apply, moment_shuffled, sq]
  exact S.covariance (LinearMap.mul ℝ ℝ) (fun i r => S.tally s t r (cut c i x) (cut c i y))

lemma packet_same (b : Bool) (s t : Fin 4) (x y : QCol (pos × Bool)) :
    S.packet (b,s) (b,t) x y = 0 := by
  simp [packet, mean_apply, tally_same]

lemma packet_bound (x y : QCol (pos × Bool)) :
    (∑ s, ∑ t, S.packet s t x y) ≤
      S.wt.avg (fun r => square false true (rankOne (S.reshuffle r x))
          (rankOne (S.reshuffle r y))) +
      S.wt.avg (fun r => square true false (rankOne (S.reshuffle r x))
          (rankOne (S.reshuffle r y))) := by
  simp [square_moment, Law.avg_sum, Fintype.sum_prod_type, packet_same]
  rw [add_comm]
  unfold packet
  apply add_le_add <;> exact Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)

lemma diag_split (x y : QCol axis) :
    (S.law idx).avg (fun r =>
        diagCost (rankOne (S.shuffled c r x)) (rankOne (S.shuffled c r y))) =
    ∑ i, S.wt.avg (fun r => diagCost (rankOne (S.reshuffle r (cut c i x)))
          (rankOne (S.reshuffle r (cut c i y)))) := by
  simp only [diagCost_rankOne, Fintype.sum_prod_type]
  rw [Law.avg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← law_avg_eval S i]
  rfl

lemma debit_split (x y : QCol axis) :
    (S.law idx).avg (fun r =>
      diagCost (rankOne (S.shuffled c r x)) (rankOne (S.shuffled c r y)) +
       ∑ s, ∑ t, moment s t (S.shuffled c r x) (S.shuffled c r y)^2) -
      S.residual c x y ≤
    ∑ i, S.wt.avg (fun r => debit (rankOne (S.reshuffle r (cut c i x)))
          (rankOne (S.reshuffle r (cut c i y)))) := by
  have swap (f : Bit → Bit → idx → ℝ) :
      ∑ s, ∑ t, ∑ i, f s t i = ∑ i, ∑ s, ∑ t, f s t i := by
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Law.avg_add, diag_split, add_sub_assoc]
  simp only [residual, Law.avg_sum, ← Finset.sum_sub_distrib, moment_split]
  rw [swap, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [debit_apply, Law.avg_add, add_assoc]
  exact add_le_add le_rfl (S.packet_bound ..)

end Schedule

namespace Patch

open Schedule

variable [Fintype axis] [Fintype pos] [DecidableEq idx] [DecidableEq pos]
variable (P : Patch) (a : ℝ)
variable (S : Schedule pos row) (c : axis ≃ idx × pos × Bool)

set_option backward.isDefEq.respectTransparency false in
lemma raw_split (x y : QCol axis) :
    P.raw a S c (rankOne x) (rankOne y) =
    (S.law idx).avg (fun r => P.bare a (idx × pos) (rankOne (S.shuffled c r x))
        (rankOne (S.shuffled c r y))) +
    ∑ i, S.wt.avg (fun r => contract a (S.mu P.q r - S.center P.q)
        (rankOne (cut c i x)) (rankOne (cut c i y))) := by
  rw [raw_apply, ← contract_split, ← add_sub_assoc, ← Law.avg_add]
  congr 1
  refine Law.avg_congr _ fun r _ => ?_
  rw [← contract_submatrix a (S.matched c r)]
  have eq : (S.wordMu P.q c r).submatrix (S.matched c r) =
      blocks (.refl _) (fun _ => P.q) := by
    ext j k : 2
    rw [wordMu_matched]
    simp only [submatrix_m, Matrix.submatrix_apply, blocks_apply, Equiv.symm_apply_apply,
      Equiv.refl_apply]
  simp only [bare, LinearMap.sub_apply, shuffled, submatrix_rankOne, eq, sub_add_cancel]

public lemma Pin.raw_bound {P : Patch} {a ε : ℝ} (hp : P.Pin a ε) (x y : QCol axis) :
    Biform.blocks c (fun _ => S.correct a (10^9 * ε) P.q) (rankOne x) (rankOne y) -
      (10^9 * ε) * S.residual c x y ≤
    P.raw a S c (rankOne x) (rankOne y) := by
  let K := 10^9 * ε
  let cost (r : idx → row) :=
    diagCost (rankOne (S.shuffled c r x)) (rankOne (S.shuffled c r y)) +
      ∑ s, ∑ t, moment s t (S.shuffled c r x) (S.shuffled c r y)^2
  have hk : 0 ≤ K := mul_nonneg (by norm_num) hp.nonneg
  have pin :
      -K * (S.law idx).avg cost ≤
      (S.law idx).avg (fun r => P.bare a (idx × pos) (rankOne (S.shuffled c r x))
          (rankOne (S.shuffled c r y))) := by
    rw [← Law.avg_const_mul]
    refine Law.avg_mono _ fun r _ => ?_
    rw [neg_mul]
    exact (abs_le.mp (hp.estimate _ _)).1
  rw [raw_split]
  apply le_trans _ (add_le_add pin le_rfl)
  simp only [Biform.blocks_apply, correct_apply, Law.avg_sub, Law.avg_const_mul,
    submatrix_rankOne, Finset.sum_sub_distrib, ← Finset.mul_sum]
  suffices h : ∀ X A B R : ℝ, A - R ≤ B → X - K * B - K * R ≤ -K * A + X by
    exact h _ _ _ _ (S.debit_split c x y)
  intro X A B R h
  linarith [mul_le_mul_of_nonneg_left h hk]

end Patch
end OAI.NumberTheory.BSD.C10
