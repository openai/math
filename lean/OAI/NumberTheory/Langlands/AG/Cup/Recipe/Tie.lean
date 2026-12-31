module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# Ties in local rings

In a vanishing finite sum of nonzero terms (local domain) some pair
of terms are tied: neither strictly divides the other. For monomials
in two nonunits, distinct exponent pairs, such a tie implies a
positive rational slope. We track slopes under monomial transforms.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe
open IsLocalRing

variable {R : Type*} [CommRing R] {a b a' b' c : R}

/-- `a` does not strictly divide `b`. -/
def Nsd (a b : R) : Prop := ∀ d, a*d = b → IsUnit d

def Tie (a b : R) : Prop := Nsd a b ∧ Nsd b a

lemma Nsd.assoc (h : Nsd a b) (ha : Associated a a') (hb : Associated b b') :
    Nsd a' b' := by
  obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb
  intro d hd
  have e := h (x*d*↑y⁻¹) (by rw [← mul_assoc,← mul_assoc,hd]; simp)
  simpa using e

lemma Tie.assoc (h : Tie a b) (ha : Associated a a') (hb : Associated b b') :
    Tie a' b' := ⟨h.1.assoc ha hb, h.2.assoc hb ha⟩

lemma Tie.cancel (h : Tie (c*a) (c*b)) : Tie a b :=
  ⟨fun _ e ↦ h.1 _ (by rw [mul_assoc,e]), fun _ e ↦ h.2 _ (by rw [mul_assoc,e])⟩

lemma tie_of_sum [IsDomain R] [IsLocalRing R] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (f : ι → R) (hne : ∀ i ∈ s, f i ≠ 0) (hz : ∑ i ∈ s, f i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ Tie (f i) (f j) := by
  classical
  obtain ⟨i,hi,hmin⟩ := s.exists_minimalFor (fun i ↦ Associates.mk (f i)) hs
  have rev (j) (hj : j ∈ s) : Nsd (f j) (f i) := by
    intro d e
    obtain ⟨g,hg⟩ := Associates.mk_le_mk_iff_dvd.mp
      (hmin hj (Associates.mk_le_mk_iff_dvd.mpr ⟨_,e.symm⟩))
    exact IsUnit.of_mul_eq_one g (mul_left_cancel₀ (hne j hj) (by rw [mul_one,
      ← mul_assoc,e,← hg]))
  suffices ∃ j ∈ s.erase i, Nsd (f i) (f j) by
    obtain ⟨j,hj,h⟩ := this
    obtain ⟨ji,hj⟩ := Finset.mem_erase.mp hj
    exact ⟨i,hi,j,hj,ji.symm,h,rev j hj⟩
  unfold Nsd
  by_contra! hn
  choose! d hd hU using hn
  rw [← s.sum_erase_add f hi,← Finset.sum_congr rfl hd,← Finset.mul_sum] at hz
  have u : IsUnit (∑ j ∈ s.erase i, d j) := by
    have : (∑ j ∈ s.erase i, d j) = -1 :=
      mul_left_cancel₀ (hne i hi) (by rw [mul_neg_one]; exact eq_neg_of_add_eq_zero_left hz)
    simp [this]
  exact notMem_maximalIdeal.mpr u ((maximalIdeal R).sum_mem
    (fun j hj ↦ hU j hj))

/-- Tie after taking positive powers of bounded total degree. -/
def Slope (N : ℕ) (a b : R) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ i+j ≤ N ∧ Tie (a^i) (b^j)

variable {M N i j p q : ℕ}

lemma Slope.mono (h : Slope M a b) (e : M ≤ N) : Slope N a b := by
  obtain ⟨_,_,i,j,s,t⟩ := h
  exact ⟨_,_,i,j,s.trans e,t⟩

lemma Slope.symm (h : Slope N a b) : Slope N b a := by
  obtain ⟨_,_,i,j,s,t⟩ := h
  exact ⟨_,_,j,i,by omega,t.2,t.1⟩

lemma Slope.assoc (h : Slope N a b) (ha : Associated a a') (hb : Associated b b') :
    Slope N a' b' := by
  obtain ⟨_,_,i,j,s,t⟩ := h
  exact ⟨_,_,i,j,s,t.assoc ha.pow_pow hb.pow_pow⟩

lemma Nsd.no_le (ha : ¬ IsUnit a) (hb : ¬ IsUnit b)
    (h : Nsd (a^i*b^j) (a^p*b^q)) (hip : i ≤ p) (hjq : j ≤ q) :
    i = p ∧ j = q := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hip
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hjq
  have e := h (a^p*b^q) (by ring)
  obtain ⟨e,f⟩ := ((Commute.all _ _).isUnit_mul_iff).mp e
  have : p = 0 := by_contra fun hp ↦ ha ((isUnit_pow_iff hp).mp e)
  have : q = 0 := by_contra fun hq ↦ hb ((isUnit_pow_iff hq).mp f)
  omega

private lemma slope_lt (h : Tie (a^i*b^j) (a^p*b^q)) (hpi : p < i) (hjq : j < q)
    (hN : i+q ≤ N) : Slope N a b := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hpi.le
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hjq.le
  refine ⟨i,q,by omega,by omega,by omega,Tie.cancel (c := a^p*b^j) ?_⟩
  convert h using 1 <;> ring

lemma Tie.slope (ha : ¬ IsUnit a) (hb : ¬ IsUnit b)
    (h : Tie (a^i*b^j) (a^p*b^q)) (hne : ¬ (i = p ∧ j = q)) (hN : max (i+q) (p+j) ≤ N) :
    Slope N a b := by
  have := h.1.no_le ha hb
  have := h.2.no_le ha hb
  rcases le_total i p with l|l
  · exact slope_lt ⟨h.2,h.1⟩ (by omega) (by omega) (by omega)
  · exact slope_lt h (by omega) (by omega) (by omega)

lemma Slope.drop (ha : ¬ IsUnit a) (hb : ¬ IsUnit b)
    (h : Slope (N+1) (a*b) b) : Slope N a b := by
  obtain ⟨i,j,hi,hj,s,t⟩ := h
  rw [mul_pow, ← one_mul (b^j), ← pow_zero a] at t
  have e : i < j := by
    by_contra! l
    have := t.2.no_le ha hb (Nat.zero_le _) l
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e.le
  refine ⟨i,j,hi,by omega,by omega,Tie.cancel (c := b^i) ?_⟩
  convert t using 1 <;> ring

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
