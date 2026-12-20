module

import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.Exact.Basic

/-!
# Cyclic partitions and divisibility of coinvariants

Suppose an endomorphism `F` on an abelian group `M` admits partitions
of unity `P_i` of every length, cyclically permuted by `F`. Assume
each element is periodic. Then the coinvariants are uniquely divisible.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coinvar

variable {M : Type*} [AddCommGroup M] (F : AddMonoid.End M)

structure Partition (m : ℕ) [NeZero m] where
  P : ZMod m → AddMonoid.End M
  sum : ∀ x, ∑ i, P i x = x
  cyclic : ∀ i x, F (P (i+1) x) = P i (F x)

def tr (d : ℕ) : AddMonoid.End M := ∑ i ∈ Finset.range d, F ^ i

lemma tr_apply (d : ℕ) (x : M) :
    tr F d x = ∑ i ∈ Finset.range d, F^[i] x := by
  unfold tr
  refine (AddMonoidHom.finsetSum_apply (fun i : ℕ => F ^ i) _ x).trans ?_
  exact Finset.sum_congr rfl (fun i _ => congrFun (AddMonoid.End.coe_pow M F i) x)

lemma tr_mul (d n : ℕ) (x : M) (h : Function.IsPeriodicPt F d x) :
    tr F (d * n) x = n • tr F d x := by
  rw [tr_apply, tr_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [add_comm, Function.iterate_add_apply, (h.mul_const n).eq]

lemma sum_range_zmod (m : ℕ) [NeZero m] (f : ZMod m → M) :
    ∑ i ∈ Finset.range m, f i = ∑ j, f j := by
  refine Finset.sum_bij (fun i _ => (i : ZMod m)) (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb eq => ?_) (fun j _ => ?_) (fun _ _ => rfl)
  · simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using congrArg ZMod.val eq
  · exact ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt _), ZMod.natCast_zmod_val _⟩

variable {N : Type*} [AddCommGroup N] (q : M →+ N)
variable (ex : Function.Exact (1 - F : AddMonoid.End M) q)
include ex

lemma trace_eq {m : ℕ} [NeZero m] (P : Partition F m) (x : M) :
    q (P.P 0 (tr F m x)) = q x := by
  have inv (y : M) : q y = q (F y) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact (ex _).mpr ⟨y,rfl⟩)
  have eq (i : ℕ) : q (P.P i x) = q (P.P 0 (F^[i] x)) := by
    induction i generalizing x with
    | zero => simp
    | succ i ih =>
      rw [inv, Nat.cast_succ, P.cyclic, ih, Function.iterate_succ_apply]
  rw [tr_apply, map_sum, map_sum]
  simp_rw [← eq]
  rw [← map_sum, sum_range_zmod m (fun i => P.P i x), P.sum]

lemma bijective (sur : Function.Surjective q)
    (per : ∀ x, ∃ d, 0 < d ∧ Function.IsPeriodicPt F d x)
    (part : ∀ m, [NeZero m] → Nonempty (Partition F m))
    (n : ℕ) [NeZero n] :
    Function.Bijective (fun y : N => n • y) := by
  constructor
  · intro u v h
    obtain ⟨x,hx⟩ := sur (u - v)
    have hnx : q (n • x) = 0 := by rw [map_nsmul, hx, smul_sub]; exact sub_eq_zero.mpr h
    obtain ⟨y,hy⟩ := (ex _).mp hnx
    obtain ⟨a,ha,pa⟩ := per x
    obtain ⟨b,hb,pb⟩ := per y
    let d := a * b
    have : NeZero d := ⟨(Nat.mul_pos ha hb).ne'⟩
    obtain ⟨P⟩ := part (d * n)
    have ht : tr F (d * n) x = 0 := by
      rw [tr_mul _ _ _ _ (pa.mul_const b), ← map_nsmul, ← hy]
      change (tr F d * (1 - F)) y = 0
      rw [tr, geom_sum_mul_neg]
      change y - (F ^ d) y = 0
      rw [AddMonoid.End.coe_pow, (pb.const_mul a).eq, sub_self]
    apply sub_eq_zero.mp
    rw [← hx, ← trace_eq F q ex P x, ht, map_zero, map_zero]
  · intro u
    obtain ⟨x,rfl⟩ := sur u
    obtain ⟨d,hd,h⟩ := per x
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨P⟩ := part (d * n)
    rw [← trace_eq F q ex P x, tr_mul _ _ _ _ h, map_nsmul, map_nsmul]
    exact ⟨_,rfl⟩

omit ex

variable {F} {m : ℕ} [NeZero m]

def Partition.retract (P : Partition F m) (G : AddMonoid.End N)
    (q : M →+ N) (i : N →+ M)
    (hq : ∀ x, q (F x) = G (q x))
    (hi : ∀ y, i (G y) = F (i y))
    (h : ∀ y, q (i y) = y) :
    Partition G m where
  P j := q.comp ((P.P j).comp i)
  sum y := by
    change ∑ j, q (P.P j (i y)) = _
    rw [← map_sum, P.sum, h]
  cyclic j y := by
    change G (q (P.P (j+1) (i y))) = q (P.P j (i (G y)))
    rw [← hq, P.cyclic, hi]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Coinvar
