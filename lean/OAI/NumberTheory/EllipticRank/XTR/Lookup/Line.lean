module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Sequence
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

/-! Dirty address shifts by polynomial retrieval along a line. -/
namespace Line
open Polynomial

variable {A K : Type} [Field K] {m : ℕ}
abbrev V (K : Type) (m : ℕ) := Fin m → K

def bits (K : Type) [Field K] (a : Fin m → Bool) : V K m :=
  fun i => if a i then 1 else 0

/-- Multilinear cardinal polynomial. -/
def del (a : Fin m → Bool) (x : V K m) :=
  ∏ i, if a i then x i else 1 - x i

lemma delta (a b : Fin m → Bool) :
    del a (bits K b) = if a = b then 1 else 0 := by
  unfold del
  split
  next h =>
    subst b
    exact Finset.prod_eq_one fun i _ => by cases e : a i <;> simp [bits,e]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases x : a i <;> cases y : b i <;> simp_all [bits]

lemma poly (a : Fin m → Bool) (x y : V K m) :
    ∃ p : K[X], p.natDegree ≤ m ∧ ∀ t, p.eval t = del a (x + t • y) := by
  let u i : K[X] := C (x i) + X * C (y i)
  let v i := if a i then u i else 1 - u i
  have du i : (u i).natDegree ≤ 1 := by unfold u; compute_degree!
  have dv i : (v i).natDegree ≤ 1 := by
    unfold v; split
    · exact du i
    · exact (natDegree_sub_le ..).trans (max_le (by simp) (du i))
  refine ⟨∏ i, v i, (natDegree_prod_le ..).trans ?_, fun t => ?_⟩
  · exact (Finset.sum_le_sum (fun i _ => dv i)).trans (by simp)
  · rw [eval_prod,del]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases e : a i <;> simp [v,u,e] <;> exact mul_comm ..

def weight (t : Fin (m+1) → K) (i) :=
  (Lagrange.basis Finset.univ t i).eval 0

/-- Interpolate along line. -/
lemma recover (t : Fin (m+1) → K) (inj : Function.Injective t)
    (a : Fin m → Bool) (x y : V K m) :
    ∑ i, del a (x + t i • y) * weight t i = del a x := by
  obtain ⟨p,d,h⟩ := poly a x y
  have deg : p.degree < ((Finset.univ (α := Fin (m+1))).card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa using d))
  have e := congrArg (eval 0) (Lagrange.eq_interpolate inj.injOn deg)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,h,
    zero_smul,add_zero,weight] using e.symm

variable (T : Type)

def shift (z : V K m) : Perm (V K m × T) :=
  prodCongr (Equiv.addLeft z) (Equiv.refl _)

lemma shift_add (v w : V K m) : shift T (v+w) = shift T v * shift T w :=
  Equiv.ext fun _ => Prod.ext (add_assoc ..) rfl

lemma shift_zero : shift T (0 : V K m) = 1 :=
  Equiv.ext fun _ => Prod.ext (zero_add _) rfl

lemma shift_steps (c : A → Fin m → Bool) (s : K) :
    Steps Click m (fun a => shift T (s • bits K (c a))) := by
  let u (j : Fin m) : V K m := Pi.single j s
  let v j a := if c a j then u j else 0
  refine ⟨fun j a => shift T (v j a),
    fun j => ⟨shift T (u j), fun a => ?_⟩, fun a => ?_⟩
  · cases h : c a j <;> simp [v,h,shift_zero]
  · rw [word_of_add _ (shift_add T) (shift_zero T)]
    apply congrArg
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · cases h : c a i <;> simp [v,h,u,bits]
    · intro j _ ne
      cases h : c a j <;> simp [v,h,u,Ne.symm ne]
    · simp

lemma shift_back (c : A → Fin m → Bool) (s : K) :
    Steps Click m (fun a => (shift T (s • bits K (c a)))⁻¹) := by
  convert shift_steps T c (-s) using 1
  funext a
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← shift_add,← add_smul,neg_add_cancel,zero_smul,shift_zero]

/-- Shift by address/parameter and read a vector of Lagrange contributions,
using binary-linear projection. -/
lemma field_mask [Module B K] (c : A ↪ (Fin m → Bool))
    (e : Fin (m+1) ↪ Kˣ) :
    Mask A (V K m × T) m (m+1) := by
  let t i : K := e i
  have inj : Function.Injective t := Units.val_injective.comp e.injective
  obtain ⟨f,f1⟩ := Module.Projective.exists_dual_eq_one B (one_ne_zero (α := K))
  let read i (s : V K m × T) (a : A) :=
    f (del (c a) (t i • s.1) * weight t i)
  let move i a := shift T ((t i)⁻¹ • bits K (c a))
  refine ⟨read, move, fun i => shift_steps T c _, fun i => shift_back T c _,
    fun a s => funext fun b => ?_⟩
  have loc i : t i • (move i a s).1 = bits K (c a) + t i • s.1 := by
    change t i • ((t i)⁻¹ • bits K (c a) + s.1) = _
    rw [smul_add, smul_smul, mul_inv_cancel₀ (show t i ≠ 0 from (e i).ne_zero), one_smul]
  rw [Finset.sum_apply]
  simp only [read,loc]
  rw [← map_sum,recover t inj,delta]
  simp only [c.injective.eq_iff]
  by_cases h : b = a <;> simp [h,single,f1]

end Line

open Fintype in
public theorem mask {A S : Type} [Finite A] [Finite S] {m : ℕ}
    (a : Nat.card A ≤ 2^m)
    (s : 2^(m*(m+1)) ∣ Nat.card S) :
    Mask A S m (m+1) := by
  let := ofFinite A
  let := ofFinite S
  rw [Nat.card_eq_fintype_card] at a s
  obtain ⟨k,kS⟩ := s
  obtain ⟨c⟩ : Nonempty (A ↪ (Fin m → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using a)
  let K := GaloisField 2 (m+1)
  let := ofFinite K
  have q : card K = 2^(m+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (m+1) (by omega)
  obtain ⟨e⟩ : Nonempty (Fin (m+1) ↪ Kˣ) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [card_fin,card_units,q]
      have := Nat.lt_two_pow_self (n := m+1)
      omega)
  apply (Line.field_mask (Fin k) c e).frame
  exact equivOfCardEq (by simp [Line.V,q,kS,pow_mul'])
