module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Grading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum

/-!
# Chain and summation rules for entire weights

For variable chains of series of polynomial length, joint weight
bounds on all factors give a weight bound on the composite. For
each desired coefficient index `m`, adjoin log(1+m) to the parameter,
so we can afford the number of paths (tuples of coefficient indices
summing to `m`). The second part establishes convergence and weight
bounds for summations over graded index sets with decay.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P3.Vol

/-- Expand the coefficient of the product of a chain as the sum over
all ways to choose a coefficient from each factor with given total degree. -/
lemma Formal.chain_apply {C : Type*} [Category C] [Preadditive C]
    {n : ℕ} {X : Fin (n+1) → Formal C}
    (F : ∀ j, X (src j) ⟶ X (tgt j)) (m : ℕ) :
    chain F m =
      ∑ a ∈ Finset.Nat.antidiagonalTuple n m,
        chain (X := fun j => (X j).base) (fun j => F j (a j)) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton, chain_nil, chain_nil]
      rfl
    | succ m =>
      rw [Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty, chain_nil]; rfl
  | succ n ih =>
    rw [chain_cons, comp_apply]
    simp only [ih, Preadditive.comp_sum, Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => consV p.1.1 p.2)
      (fun b => ⟨(b fstV, ∑ j, b (tgt j)), fun j => b (tgt j)⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨p,a⟩ ha
      simp [Finset.Nat.mem_antidiagonalTuple] at ha
      simp only [Finset.Nat.mem_antidiagonalTuple, sum_tgt, consV_fstV, consV_tgt, ha.2, ha.1]
    · simp [Finset.Nat.mem_antidiagonalTuple, sum_tgt]
    · rintro ⟨⟨i,j⟩,a⟩ ha
      simp [Finset.Nat.mem_antidiagonalTuple] at ha
      simp only [consV_fstV, consV_tgt, ha.2]
    · intro a _; exact consV_eta a
    · intro a _; rw [chain_cons]; rfl

private lemma card_paths (n m : ℕ) :
    (Finset.Nat.antidiagonalTuple n m).card ≤ (m+1)^n := by
  let f (a : Finset.Nat.antidiagonalTuple n m) (i : Fin n) : Fin (m+1) :=
    ⟨a.val i, Nat.lt_succ_of_le (le_trans
      (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.Nat.mem_antidiagonalTuple.mp a.property).le)⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

lemma moderate_card_antidiagonalTuple {ι : Type*} {n m : ι → ℕ} {u : ι → ℝ}
    (hn : Poly u (fun i => n i)) (hm : Moderate u (fun i => m i)) :
    Moderate u (fun i => (Finset.Nat.antidiagonalTuple (n i) (m i)).card) := by
  refine (hn.mul hm.ell).exp.of_le' ?_
  intro i
  rw [Real.exp_nat_mul, exp_ell]
  simp only [Nat.abs_cast]
  rw [add_comm]
  exact_mod_cast card_paths _ _

lemma EWeight.chain {ι : Type*} {C : ι → Type*} [∀ i, Category (C i)]
    [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
    {n : ι → ℕ} {u : ι → ℝ} {w : ∀ i, Fin (n i) → ℝ}
    {X : ∀ i, Fin (n i+1) → Formal (C i)}
    {F : ∀ i j, X i (src j) ⟶ X i (tgt j)}
    (hn : Poly u (fun i => n i))
    (hf : EWeight (fun x : Σ i, Fin (n i) => u x.1)
      (fun x => w x.1 x.2) (fun x => F x.1 x.2)) :
    EWeight u (fun i => ∑ j, w i j) (fun i => BSD.chain (X := X i) (F i)) := by
  intro c
  simp only [Formal.chain_apply]
  refine ScaledWeight.finset_sum _
    (moderate_card_antidiagonalTuple (by growth_bound) (by growth_bound)) ?_
  let S := Σ p : ι × ℕ, ↥(Finset.Nat.antidiagonalTuple (n p.1) p.2)
  refine (ScaledWeight.chain
    (Z := fun p : S => fun j => (X p.1.1 j).base)
    (F := fun p : S => fun j => F p.1.1 j (p.2.val j))
    (b := fun p : S => fun j => w p.1.1 j - c * p.2.val j)
    ?_ ?_).of_le ?_
  · growth_bound
  · exact ((hf.reindex (fun x : Σ p : S, Fin (n p.1.1) => ⟨x.1.1.1, x.2⟩)).coeff c
      (fun x => x.1.2.val x.2)).mono (by growth_bound)
  · intro p
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      Finset.Nat.mem_antidiagonalTuple.mp p.2.property]

namespace EWeight

variable {ι : Type*} {u w : ι → ℝ} {J : ι → Type*}
  {C : ι → Type*} [∀ i, Category (C i)]
  [∀ i, Preadditive (C i)] [∀ i, CostCat (C i)]
  {X Y : ∀ i, C i} {F : ∀ i, J i → Series (X i) (Y i)}

lemma summable (G : Grading u J)
    (hf : EWeight G.param (G.decay w) (fun x => F x.1 x.2)) (i : ι) :
    Summable (F i) :=
  Formal.summable_iff.mpr (fun n => Weight.summable (F := fun i j => F i j n)
    (w := w) G (hf.coeff' (fun _ => n)) i)

lemma subsum (G : Grading u J)
    (hf : EWeight G.param (G.decay w) (fun x => F x.1 x.2)) :
    EWeight (fun x : Σ i, Finset (J i) => u x.1)
      (fun x => w x.1) (fun x => ∑ j ∈ x.2, F x.1 j) := by
  intro c
  let H := G.reindex (Prod.fst : ι × ℕ → ι)
  let v := fun p : ι × ℕ => w p.1 - c * p.2
  let E := fun p : ι × ℕ => fun j => F p.1 j p.2
  have h : Weight H.param (H.decay v) (fun x => E x.1 x.2) := by
    refine ((hf.reindex (fun x : Σ p : ι × ℕ, J p.1 => ⟨x.1.1,x.2⟩)).coeff c
      (fun x => x.1.2)).of_le (fun x => ?_)
    simp only [H, v, Grading.decay, Grading.reindex_deg]
    exact (sub_right_comm ..).le
  simp only [Formal.sum_apply]
  exact ((Weight.subsum (F := E) H h).reindex
    (fun p : (Σ i, Finset (J i)) × ℕ => ⟨(p.1.1,p.2),p.1.2⟩)).mono (by growth_bound)

lemma tsum (G : Grading u J)
    (hf : EWeight G.param (G.decay w) (fun x => F x.1 x.2)) :
    EWeight u w (fun i => ∑' j, F i j) :=
  limit (J := fun i => Finset (J i)) (l := fun _ => Filter.atTop)
    (G := fun i s => ∑ j ∈ s, F i j) (subsum G hf)
    (fun i => (summable G hf i).hasSum)

end EWeight
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
