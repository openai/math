module

public import OAI.NumberTheory.Langlands.OCGlobal
public import OAI.NumberTheory.Langlands.OC.RealizationBasic
public import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Cauchy

/-!
# Passing a Cauchy block system to the arithmetic base

Compression needs an intermediate wire with both input and output
matrices integral-at-`u`, but we want a genuine factorization on
reduction. A common twist away from `u` makes the input integral
globally.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal

open ArithmeticIntersections OC Filter
open scoped Ac

variable {B : Base} {s : Scale} {F : LField} {X Y : Space s}

variable (r : Realization s B)

open OC.Divisor

structure LocalCost (u : Place F) (c : ℝ) (M : Mat X Y F) : Prop where
  adm : M.Admissible
  bound : (M.atPlace u).AtMost c

variable {u : Place F} {c : ℝ} {M : Mat X Y F}

lemma LocalCost.lift (h : LocalCost u c M) :
    ∃ e : Divisor s F, 0 ≤ e ∧ e.coeff u = 0 ∧ M.Budget (single s u c + e) := by
  rcases s.U.eventually_or.mp (Eventually.of_forall fun i => em (M i = 0)) with z|nz
  · refine ⟨0,le_rfl,coeff_zero u,(Mat.budget_zero h.adm.grade _).congr ?_⟩
    exact z.mono fun _ h => h.symm
  · refine ⟨(M.divisor - single s u c) ⊔ 0, le_sup_right, ?_, h.adm.budget.mono ?_⟩
    · rw [coeff_sup,coeff_sub,coeff_single,coeff_zero,sup_eq_right]
      exact sub_nonpos.mpr ((h.adm.atMost_iff nz ..).mp h.bound)
    · rw [← sub_le_iff_le_add']
      exact le_sup_left

private lemma common [PathAPI] {ι : Type} [Fintype ι] {A G : Wire s}
    {M : ι → Mat A.space G.space F} (h : ∀ i, LocalCost u c (M i)) :
    ∃ H : B.R.Twist, 0 ≤ H ∧ H.Away (B.place F u) ∧
      ∀ i, (r.obj A).Budget (r.obj G) (r.map A G (M i)) ((B.place F u).twist c + H) := by
  choose e he eq bd using fun i => (h i).lift
  have nn : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun i _ => he i
  refine ⟨r.twist (∑ i, e i), (r.good F).twistLaw.nonneg nn,
    r.away nn (by rw [coeff_sum]; simp [eq]), fun i => ?_⟩
  rw [← r.path, ← (r.good F).twistLaw.add]
  apply (r.good F).budget
  exact (bd i).mono (add_le_add le_rfl
    (Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ i)))

variable [WireAPI] [PathAPI] {ι : Type} [Fintype ι] (Z W : Wire s)

lemma realize (v u : Place F) (x d : ℝ) (pole : ι → ι → B.R.Twist)
    (e : ι → ι → Mat Z.space Z.space F)
    (lo : ι → Mat Z.space W.space F) (hi : ι → Mat W.space Z.space F)
    (diag : ∀ i, e i i = Mat.id _)
    (cost : ∀ j i, j ≠ i → ∃ a : Divisor s F, (e j i).Budget a ∧
      r.twist a ≤ -(B.place F v).twist x + pole j i)
    (low : ∀ i, LocalCost u 0 (lo i))
    (high : ∀ j, LocalCost u 0 (hi j))
    (err : ∀ j i, ((e j i - (lo i).seq (hi j)).atPlace u).AtMost (-d)) :
    ∃ c : Cauchy (B.place F v) x (B.place F u) d pole,
      c.Z.rank = Z.space.rank ∧ c.W.rank = W.space.rank := by
  have adm (j i) : (e j i).Admissible := by
    by_cases eq : j = i
    · rw [eq,diag]; exact (Mat.budget_id ..).admissible
    · obtain ⟨_,h,_⟩ := cost j i eq; exact h.admissible
  have ok (j i) : ((lo i).seq (hi j)).Admissible :=
    (low i).adm.seq (high j).adm
  have loc (p : ι × ι) : LocalCost u (-d) (e p.1 p.2 - (lo p.2).seq (hi p.1)) :=
    ⟨(adm ..).sub (ok ..), err _ _⟩
  obtain ⟨L,l,a,p⟩ := common r low
  obtain ⟨R,k,b,q⟩ := common r high
  obtain ⟨J,h,c,t⟩ := common r loc
  simp only [Arith.Place.twist_zero,zero_add] at p q
  refine ⟨{
    Z := r.obj Z
    W := (r.obj W).twist L
    neutral := (r.good F).neutral_wire Z
    entry := fun j i => r.map Z Z (e j i)
    diag := fun i => by rw [diag,(r.good F).id]
    cost := ?_
    lo := fun i => r.map Z W (lo i)
    hi := fun j => r.map W Z (hi j)
    H := J+(R+L)
    away := c.add (b.add a)
    low := fun i => p i
    high := ?_
    err := ?_
  }, (r.good F).rank_wire Z, (Arith.Bundle.rank_twist ..).trans ((r.good F).rank_wire W)⟩
  · intro j i ne
    obtain ⟨_,z,f⟩ := cost j i ne
    exact ((r.good F).budget z).mono f
  · intro j
    rw [Arith.Bundle.budget_twist_left]
    exact (q j).mono (le_sub_iff_add_le.mpr (le_add_of_nonneg_left h))
  · intro j i
    rw [← (r.good F).seq (low i).adm (high j).adm,
      ← (r.good F).sub (adm ..) (ok ..), ← Arith.Place.twist_neg]
    exact (t (j,i)).mono (add_le_add le_rfl (le_add_of_nonneg_right (add_nonneg k l)))

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Pascal
