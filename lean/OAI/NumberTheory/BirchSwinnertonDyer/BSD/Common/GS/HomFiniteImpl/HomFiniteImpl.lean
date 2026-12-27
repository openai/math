module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GeoDegree

/-!
# Finite generation of Hom by quadratic descent
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace GS.HomFiniteImpl

section Descent

variable {M : Type*} [AddCommGroup M] (q : M → ℕ)
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * (q x + q y))
    (hp : ∀ x, x ≠ 0 → 0 < q x)
include hq

lemma q_zero : q 0 = 0 := by
  have := hq 0 0
  rw [zero_add, sub_zero] at this
  omega

lemma q_nsmul (n : ℕ) (x : M) : q (n • x) = n ^ 2 * q x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [q_zero q hq]
  | one => simp
  | more n h₀ h₁ =>
    have e := hq ((n+1) • x) x
    rw [h₁, show (n+1) • x - x = n • x from by rw [succ_nsmul, add_sub_cancel_right],
      h₀, ← succ_nsmul] at e
    exact Nat.add_right_cancel (e.trans (by ring))


include hp

lemma torsion_free : IsAddTorsionFree M := by
  constructor
  intro n hn x y e
  rw [← sub_eq_zero]
  by_contra h
  have ep : 0 < q (n • (x-y)) := (q_nsmul q hq n _).symm ▸
    Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hn) _) (hp _ h)
  change n • x = n • y at e
  rw [smul_sub, e, sub_self, q_zero q hq] at ep
  exact Nat.lt_irrefl _ ep

lemma drop {n : ℕ} (hn : 2 < n) {x y z : M} (hx : x ≠ 0)
    (hy : q y ≤ q x) (hz : n • z = x - y) : q z < q x := by
  by_contra! h
  have et : 2 * (q x + q y) < q (x-y) := by
    rw [← hz, q_nsmul q hq]
    calc 2 * (q x + q y)
      _ ≤ 4 * q x := by omega
      _ < n ^ 2 * q x := Nat.mul_lt_mul_of_pos_right (by nlinarith only [hn]) (hp _ hx)
      _ ≤ n ^ 2 * q z := Nat.mul_le_mul_left _ h
  rw [← hq] at et
  omega


lemma moduleFinite {n : ℕ} (hn : 2 < n) (s : Set M) (hs : s.Finite)
    (h : ∀ u, ∃ t ∈ s, ∃ v, n • v = u - t) : Module.Finite ℤ M := by
  classical
  have repr (t : s) : ∃ y w, n • w = y - (t:M) ∧
      ∀ u v, n • v = u - (t:M) → q y ≤ q u := by
    have h : ∃ d, ∃ y w, n • w = y - (t:M) ∧ q y = d :=
      ⟨_,t,0,by simp,rfl⟩
    obtain ⟨y,w,hw,hy⟩ := Nat.find_spec h
    exact ⟨y,w,hw,fun u v e ↦ hy.trans_le (Nat.find_min' h ⟨u,v,e,rfl⟩)⟩
  choose y w hw hy using repr
  let P := Submodule.span ℤ (Set.range y)
  have hall : ∀ x, x ∈ P := fun x ↦ (measure q).wf.induction x <| by
    intro u ih
    by_cases hu : u = 0
    · rw [hu]; exact P.zero_mem
    obtain ⟨t,ht,v,hv⟩ := h u
    let i : s := ⟨t,ht⟩
    have e : n • (v - w i) = u - y i := by
      rw [smul_sub, hv, hw]
      change u - t - (y i - t) = _
      abel
    rw [← eq_sub_iff_add_eq.mp e]
    exact P.add_mem (nsmul_mem (ih _ (drop q hq hp hn hu (hy i u v hv) e)) _)
      (Submodule.subset_span ⟨i,rfl⟩)

  have := hs.fintype
  have e : P = ⊤ := top_unique (fun x _ ↦ hall x)
  exact ⟨e ▸ (show P.FG from Submodule.fg_span (Set.finite_range _))⟩

end Descent


variable {K : Type} [Field K] (G H : GS K) [G.IsAV] [H.IsAV]

lemma hom_isAddTorsionFree : IsAddTorsionFree (G ⟶ H) := by
  obtain ⟨q,hq,hp⟩ := exists_positive_quad G H
  exact torsion_free q hq hp

lemma hom_finite : Module.Finite ℤ (G ⟶ H) := by
  obtain ⟨q,hq,hp⟩ := exists_positive_quad G H
  obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, 2 < n ∧ (n:K) ≠ 0 := by
    by_cases h : ((3:ℕ):K) = 0
    · exact ⟨3+1,by decide,by rw [Nat.cast_add, h, zero_add, Nat.cast_one]; exact one_ne_zero⟩
    · exact ⟨3,by decide,h⟩
  obtain ⟨s,hs,h⟩ := hom_mod_finite G H hn'
  exact moduleFinite q hq hp hn s hs h

end GS.HomFiniteImpl

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
