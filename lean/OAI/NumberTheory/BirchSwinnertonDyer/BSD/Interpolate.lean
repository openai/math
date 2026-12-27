module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cheb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Exp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Finite interpolation of series

Up to any degree `n`, a series can be matched by `n+1` atoms on a
chosen interval, with arrows given by moments (against Chebyshev-Gauss
interpolation polynomials). This also works for degenerate or empty
intervals if all moments supported there (in the weak sense of
annihilating the restriction kernel).

Consequently a moment of a product can be expressed by finite
interpolation of polynomial cost per factor. See
`Formal.Carried.chain_eq`. Use `chain_eq_sum` also for a choice of
decomposition where some factors are e.g. already atoms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial

namespace BSD

theorem chain_sum {C : Type*} [Category C] [Preadditive C]
    {l : ℕ} {M : Fin (l+1) → C} {J : Fin l → Type*} [∀ i, Fintype (J i)]
    (f : ∀ i : Fin l, J i → (M (src i) ⟶ M (tgt i))) :
    chain (X := M) (fun i => ∑ j, f i j) =
      ∑ s : ∀ i, J i, chain (X := M) (fun i => f i (s i)) := by
  induction l with
  | zero => rw [Fintype.sum_unique, chain_nil, chain_nil]
  | succ l ih =>
    rw [chain_cons, ih (M := fun i => M (tgt i)) (J := fun i => J (tgt i))
      (fun i => f (tgt i)), Preadditive.sum_comp]
    conv_rhs => rw [← (Fin.consEquiv J).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_rhs => rw [chain_cons]
    rfl

namespace P3.Vol

namespace Formal

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {l n : ℕ} {U V W : Formal C} {a b : ℝ}

/-- Agreement through degree `n`. -/
def EqThrough (n : ℕ) (f g : U ⟶ V) : Prop := ∀ i, i ≤ n → f i = g i

@[refl]
lemma EqThrough.refl (f : U ⟶ V) : EqThrough n f f := fun _ _ => rfl

lemma EqThrough.comp {f f' : U ⟶ V} {g g' : V ⟶ W}
    (hf : EqThrough n f f') (hg : EqThrough n g g') :
    EqThrough n (f ≫ g) (f' ≫ g') := by
  intro i hi
  rw [comp_apply, comp_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_antidiagonal] at ht
  rw [hf _ (by omega), hg _ (by omega)]

variable {M : Fin (l+1) → Formal C} {f g : ∀ i : Fin l, M (src i) ⟶ M (tgt i)}

lemma EqThrough.chain (h : ∀ i, EqThrough n (f i) (g i)) :
    EqThrough n (BSD.chain f) (BSD.chain g) := by
  induction l with
  | zero => rw [chain_nil, chain_nil]
  | succ l ih =>
    rw [chain_cons, chain_cons g]
    exact (h _).comp (ih (fun i => h (tgt i)))

variable [Linear ℝ C]

lemma EqThrough.moment {f g : U ⟶ V} {p : ℝ[X]} (h : EqThrough n f g)
    (hp : p.natDegree ≤ n) : moment f p = moment g p := by
  rw [moment_eq_sum, moment_eq_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h _ (by omega)]

lemma EqThrough.of_moment {f g : U ⟶ V}
    (h : ∀ p : ℝ[X], p.natDegree ≤ n → Vol.moment f p = Vol.moment g p) :
    EqThrough n f g := by
  intro i hi
  rw [← moment_to_coeff f i, ← moment_to_coeff g i, h _ (by simpa)]

lemma time_add (A : C) (s t : ℝ) : time A (s+t) = time A s * time A t := by
  rw [← Exp_smul_one, ← Exp_smul_one, ← Exp_smul_one, add_smul,
    Exp_add (((Commute.refl _).smul_left _).smul_right _)]

lemma time_comp_time (A : C) (s t : ℝ) : time A s ≫ time A t = time A (s+t) := by
  rw [add_comm, time_add]
  rfl

variable {A B D : C}

lemma time_comp_const (s : ℝ) (f : A ⟶ B) : time A s ≫ const f = atom s f := by
  ext n
  simp [time_apply, atom_apply]

lemma const_comp_time (f : A ⟶ B) (s : ℝ) : const f ≫ time B s = atom s f := by
  rw [← time_natural, time_comp_const]

lemma atom_comp_atom (s t : ℝ) (f : A ⟶ B) (g : B ⟶ D) :
    atom s f ≫ atom t g = atom (s+t) (f ≫ g) := by
  rw [← time_comp_const, ← time_comp_const, ← time_comp_const, Category.assoc,
    ← Category.assoc (const f), ← time_natural, Category.assoc (time A t), ← Category.assoc,
    time_comp_time, const_comp]

lemma chain_atom {N : Fin (l+1) → C} (t : Fin l → ℝ)
    (h : ∀ i : Fin l, N (src i) ⟶ N (tgt i)) :
    chain (X := fun i => of (N i)) (fun i => atom (t i) (h i)) =
      atom (∑ i, t i) (chain h) := by
  induction l with
  | zero =>
    rw [chain_nil, chain_nil, Fin.sum_univ_zero, atom_zero_time, const_id]
  | succ l ih =>
    rw [chain_cons, chain_cons h,
      ih (N := fun i => N (tgt i)) (fun i => t (tgt i)) (fun i => h (tgt i)),
      atom_comp_atom, sum_tgt t]

/-- Moment of a chain, given finite atomic decompositions through degree `n`. -/
lemma chain_eq_sum {J : Fin l → Type*} [∀ i, Fintype (J i)] (t : ∀ i, J i → ℝ)
    (h : ∀ i, J i → ((M (src i)).base ⟶ (M (tgt i)).base))
    (he : ∀ i, EqThrough n (f i) (∑ j, atom (t i j) (h i j)))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    moment (chain (X := M) f) p =
      ∑ s : ∀ i, J i, p.eval (∑ i, t i (s i)) •
        chain (X := fun i => (M i).base) (fun i => h i (s i)) := by
  rw [(EqThrough.chain he).moment hp, chain_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [chain_atom (N := fun i => (M i).base) (fun i => t i (s i)) (fun i => h i (s i)),
    moment_atom]

/-- The moment annihilates the restriction kernel (vacuous for `a < b`). -/
def Carried (a b : ℝ) (f : U ⟶ V) : Prop :=
  ∀ p : ℝ[X], (∀ x ∈ Set.Icc a b, p.eval x = 0) → moment f p = 0

lemma Carried.of_lt (hab : a < b) (f : U ⟶ V) : Carried a b f := by
  intro p hp
  have hi : (Set.Icc a b).Infinite := Set.infinite_coe_iff.mp (Set.Icc.infinite hab)
  rw [p.eq_zero_of_infinite_isRoot (hi.mono hp), map_zero]

/-- A series of `n+1` atoms for matching through degree `n`. -/
def interpolate (a b : ℝ) (n : ℕ) (f : U ⟶ V) : U ⟶ V :=
  ∑ i, atom (chebNode a b n i) (moment f (chebDual a b n i))

lemma Carried.interpolate {f : U ⟶ V} (hf : Carried a b f) (n : ℕ) :
    EqThrough n f (interpolate a b n f) := by
  refine EqThrough.of_moment fun p hp => ?_
  rw [Formal.interpolate, map_sum, LinearMap.sum_apply]
  simp only [moment_atom, ← map_smul (moment f), ← map_sum (moment f)]
  rw [← sub_eq_zero, ← map_sub]
  refine hf _ fun x hx => ?_
  rw [eval_sub, cheb_interpolate_eval hp x hx, sub_self]

lemma Carried.chain_of_eq {a b : Fin l → ℝ} (hf : ∀ i, Carried (a i) (b i) (f i))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) (q : ℝ → ℝ)
    (he : ∀ x ∈ Set.Icc (∑ i, a i) (∑ i, b i), p.eval x = q x) :
    moment (chain (X := M) f) p =
      ∑ s : Fin l → Fin (n+1), q (∑ i, chebNode (a i) (b i) n (s i)) •
        chain (X := fun i => (M i).base)
          (fun i => moment (f i) (chebDual (a i) (b i) n (s i))) := by
  rw [chain_eq_sum (fun i => chebNode (a i) (b i) n)
    (fun i j => moment (f i) (chebDual (a i) (b i) n j)) (fun i => (hf i).interpolate n) hp]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hab : ∀ i, a i ≤ b i
  · have hm := fun i => chebNode_mem (hab i) (s i)
    rw [he _ ⟨Finset.sum_le_sum (fun i _ => (hm i).1), Finset.sum_le_sum (fun i _ => (hm i).2)⟩]
  · obtain ⟨i, hi⟩ := not_forall.mp hab
    rw [chain_zero _ i, smul_zero, smul_zero]
    exact hf i _ (fun _ hx => (hi (hx.1.trans hx.2)).elim)

/-- Moment of a product via interpolation on the support box. -/
lemma Carried.chain_eq {a b : Fin l → ℝ} (hf : ∀ i, Carried (a i) (b i) (f i))
    {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    moment (chain (X := M) f) p =
      ∑ s : Fin l → Fin (n+1), p.eval (∑ i, chebNode (a i) (b i) n (s i)) •
        chain (X := fun i => (M i).base)
          (fun i => moment (f i) (chebDual (a i) (b i) n (s i))) :=
  Carried.chain_of_eq hf hp (fun x => p.eval x) (fun _ _ => rfl)

lemma Carried.chain {a b : Fin l → ℝ} (hf : ∀ i, Carried (a i) (b i) (f i)) :
    Carried (∑ i, a i) (∑ i, b i) (chain (X := M) f) := by
  intro p hp
  rw [Carried.chain_of_eq hf le_rfl (fun _ => 0) hp]
  exact Finset.sum_eq_zero fun _ _ => zero_smul ℝ _

lemma moment_comp_time (f : Series A B) (t : ℝ) (p : ℝ[X]) :
    moment (f ≫ time B t) p = moment f (p.comp (X + Polynomial.C t)) := by
  have h := (Carried.of_lt zero_lt_one f).interpolate p.natDegree
  have hd : (p.comp (X + Polynomial.C t)).natDegree ≤ p.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rw [(h.comp (EqThrough.refl _)).moment le_rfl, h.moment hd, interpolate, Preadditive.sum_comp]
  simp only [time, atom_comp_atom, map_sum, LinearMap.sum_apply, moment_atom, eval_comp, eval_add,
    eval_X, eval_C, Category.comp_id]

lemma moment_time_comp (t : ℝ) (f : Series A B) (p : ℝ[X]) :
    moment (time A t ≫ f) p = moment f (p.comp (X + Polynomial.C t)) := by
  rw [time_natural, moment_comp_time]

end Formal

namespace PMWeight

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type*} {C : I → Type*} [∀ i, Category (C i)] [∀ i, Preadditive (C i)]
  [∀ i, CostCat (C i)] [∀ i, Linear ℝ (C i)] [∀ i, CostLinear ℝ (C i)]
  {A B : ∀ i, C i} {u a b w : I → ℝ} {F : ∀ i, Series (A i) (B i)}

lemma carried (hf : PMWeight u a b w F) (i : I) : Formal.Carried (a i) (b i) (F i) :=
  hf.moment_eq_zero i

lemma test_chebDual (hf : PMWeight u a b w F) {n : I → ℕ} (j : ∀ i, Fin (n i+1))
    (hn : Moderate u (fun i => n i)) :
    Weight u w (fun i => moment (F i) (chebDual (a i) (b i) (n i) (j i))) := by
  refine hf.test_moderate (Moderate.const _ 2) (fun i => chebDual_bound (j i))
    (hn.of_le' fun i => ?_)
  rw [Nat.abs_cast, Nat.cast_le]
  exact chebDual_natDegree _ _ _

end PMWeight
end P3.Vol
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
