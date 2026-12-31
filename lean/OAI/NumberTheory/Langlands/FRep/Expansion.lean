module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.RootsExpand
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Newton
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Trace criterion for expansion identities
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Extensions

open _root_.Polynomial Polynomial

variable {k : Type} [Field k] [CharZero k]
variable {G : Type*} [Group G] (X : FRep k G) (g : G)

section

variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, Group (H i)]
variable {d : ι → ℕ} (hd : ∀ i, 0 < d i) (Y : ∀ i, FRep k (H i)) (h : ∀ i, H i)
variable (htr : ∀ n : ℕ, X.char (g ^ n) =
  ∑ i, if d i ∣ n then d i * (Y i).char ((h i) ^ (n / d i)) else 0)

include hd htr

theorem roots_eq_sum_expand_of_trace [IsAlgClosed k] :
    X.roots g = ∑ i, ((Y i).roots (h i)).expandRoots (d i) := by
  apply Multiset.eq_of_all_powerSum_eq
  intro n
  let p : Multiset k →+ k := {
    toFun s := s.powerSum n
    map_zero' := Multiset.zero_powerSum _
    map_add' _ _ := Multiset.add_powerSum ..
  }
  change _ = p _
  rw [powerSum_roots, htr, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = Multiset.powerSum _ n
  rw [Multiset.powerSum_expandRoots (hd i), powerSum_roots]

private theorem prod_algClosed [IsAlgClosed k] :
    X.charpoly g = ∏ i, expand k (d i) ((Y i).charpoly (h i)) := by
  rw [charpoly_eq, X.roots_eq_sum_expand_of_trace g hd Y h htr]
  generalize (Finset.univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Multiset.map_add, Multiset.prod_add, ih,
      Multiset.prod_expandRoots (hd i), (Y i).charpoly_eq]

theorem charpoly_eq_prod_expand_of_trace :
    X.charpoly g = ∏ i, expand k (d i) ((Y i).charpoly (h i)) := by
  let K := AlgebraicClosure k
  let σ := algebraMap k K
  have htr' (n : ℕ) : (X.baseChange K).char (g ^ n) =
      ∑ i, if d i ∣ n then d i * ((Y i).baseChange K).char ((h i) ^ (n / d i)) else 0 := by
    have hX : (X.baseChange K).char (g ^ n) = σ (X.char (g ^ n)) :=
      LinearMap.trace_baseChange _ K
    rw [hX, htr, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [_root_.map_mul, map_natCast]
      exact congrArg _ (LinearMap.trace_baseChange _ K).symm
    · exact map_zero _
  apply Polynomial.map_injective σ σ.injective
  rw [charpoly, ← LinearMap.charpoly_baseChange, Polynomial.map_prod]
  change (X.baseChange K).charpoly g = _
  rw [prod_algClosed _ _ hd (fun i => (Y i).baseChange K) h htr']
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_expand, charpoly, charpoly, ← LinearMap.charpoly_baseChange]
  rfl

theorem euler_eq_prod_expand_of_trace :
    X.euler g = ∏ i, expand k (d i) ((Y i).euler (h i)) := by
  rw [euler, X.charpoly_eq_prod_expand_of_trace g hd Y h htr]
  generalize (Finset.univ : Finset ι) = s
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (reverse_C (1 : k))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, reverse_mul_of_domain, ih, reverse_expand (hd i)]
    rfl

end

variable {H : Type*} [Group H]
variable {d : ℕ} (hd : 0 < d) (Y : FRep k H) (h : H)
variable (htr : ∀ n : ℕ, X.char (g ^ n) =
  if d ∣ n then d * Y.char (h ^ (n / d)) else 0)
include hd htr

theorem roots_eq_expand_of_trace [IsAlgClosed k] :
    X.roots g = (Y.roots h).expandRoots d := by
  simpa using X.roots_eq_sum_expand_of_trace g (fun _ : Unit => hd) (fun _ => Y)
    (fun _ => h) (by simpa using htr)

theorem charpoly_eq_expand_of_trace :
    X.charpoly g = expand k d (Y.charpoly h) := by
  simpa using X.charpoly_eq_prod_expand_of_trace g (fun _ : Unit => hd) (fun _ => Y)
    (fun _ => h) (by simpa using htr)

theorem euler_eq_expand_of_trace :
    X.euler g = expand k d (Y.euler h) := by
  rw [euler, X.charpoly_eq_expand_of_trace g hd Y h htr, reverse_expand hd]
  rfl

end OAI.NumberTheory.Langlands.FRep
