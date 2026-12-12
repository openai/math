module

import Mathlib.Algebra.MonoidAlgebra.Support
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Arithmetic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds

/-
HeightBound on polynomials: support card, monomial exponents on support, coefficients.
-/

universe u v w
variable {r : ThermalInput} {q s t : GrowthTerm}
variable {R : Type u} {M : Type v} [HeightBound R] [HeightBound M]

section

variable [Semiring R]

open AddMonoidAlgebra

instance : HeightBound (AddMonoidAlgebra R M) where
  withinBound b n p :=
    p.coeff.support.card ≤ n ∧
    (∀ m ∈ p.coeff.support, HeightBound.withinBound b n m) ∧
    (∀ m, HeightBound.withinBound b n (p.coeff m))
  extend h hb hn :=
    ⟨h.1.trans hn, fun m hm => HeightBound.extend (h.2.1 m hm) hb hn,
      fun m => HeightBound.extend (h.2.2 m) hb hn⟩
  exists_height p := by
    obtain ⟨n,hn⟩ := HeightBound.exists_height (fun m : p.coeff.support => (m.val,p.coeff m))
    obtain ⟨k,hk⟩ := HeightBound.exists_height (0:R)
    exact ⟨n+k+p.coeff.support.card, by omega,
      fun m hm => HeightBound.extend (hn ⟨m,hm⟩).1 le_rfl (by omega),
      fun m => by
        by_cases h : p.coeff m = 0
        · rw [h]
          exact HeightBound.extend hk le_rfl (by omega)
        exact HeightBound.extend (hn ⟨m,Finsupp.mem_support_iff.mpr h⟩).2 le_rfl (by omega)⟩

namespace WithinBound
variable {p : AddMonoidAlgebra R M}

theorem amCard (h : WithinBound r p t) : WithinBound r p.coeff.support.card t := h.1

theorem amExp (h : WithinBound r p t) : ∀ m ∈ p.coeff.support, WithinBound r m t := h.2.1

theorem amCoeff (h : WithinBound r p t) : ∀ m, WithinBound r (p.coeff m) t := h.2.2

theorem amIntro (hc : WithinBound r p.coeff.support.card q)
    (he : ∀ m ∈ p.coeff.support, WithinBound r m s)
    (hf : ∀ m, WithinBound r (p.coeff m) t) : WithinBound r p (q.join (s.join t)) :=
  ⟨(hc.of_left (s := s.join t)).le, fun m h => (he m h).of_left.of_right,
   fun m => (hf m).of_right.of_right⟩

theorem singleCheap : Cheap (fun z : M × R => single z.1 z.2) := by
  classical
  apply Cheap.intro; start_ticket; intro r z h
  apply amIntro
  · rw [coeff_single]
    exact WithinBound.num.smaller ((Finset.card_le_card Finsupp.support_single_subset).trans_eq
      (Finset.card_singleton _))
  · rw [coeff_single]; intro m hm
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hm)]
    exact h.fst
  · intro m; rw [coeff_single, Finsupp.single_apply]
    exact WithinBound.ite _ h.snd .fixed

theorem amSingle {m : M} {x : R} (hm : WithinBound r m s) (hx : WithinBound r x t) :
    WithinBound r (single m x) ((singleCheap (M := M) (R := R)).bill.chain (s.join t)) :=
  singleCheap.run (hm.pair hx)

end WithinBound

open scoped Pointwise in
theorem shopAM [BoundedArithmetic R] [AddMonoid M]
    (hadd : Cheap (fun z : M × M => z.1 + z.2)) :
    BoundedArithmetic (AddMonoidAlgebra R M) where
  add := by
    classical
    apply Cheap.intro; start_ticket; intro r z h
    have hsub : (z.1 + z.2).coeff.support ⊆ z.1.coeff.support ∪ z.2.coeff.support := by
      rw [coeff_add]
      exact Finsupp.support_add
    apply WithinBound.amIntro
    · exact (h.fst.amCard.add h.snd.amCard).smaller
        ((Finset.card_le_card hsub).trans (Finset.card_union_le ..))
    · intro m hm
      exact (Finset.mem_union.mp (hsub hm)).elim (h.fst.amExp m) (h.snd.amExp m)
    · intro m; rw [coeff_add, Finsupp.add_apply]
      exact (h.fst.amCoeff m).add (h.snd.amCoeff m)
  mul := by
    classical
    apply Cheap.intro; start_ticket; intro r z h
    have hsub := support_coeff_mul_subset z.1 z.2
    apply WithinBound.amIntro
    · exact (h.fst.amCard.mul h.snd.amCard).smaller
        ((Finset.card_le_card hsub).trans Finset.card_add_le)
    · intro m hm
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (hsub hm)
      exact hadd.run ((h.fst.amExp _ ha).pair (h.snd.amExp _ hb))
    · intro m; rw [coeff_mul]
      apply WithinBound.sum h.fst.amCard; intro a _
      apply WithinBound.sum h.snd.amCard; intro b _
      exact WithinBound.ite _ ((h.fst.amCoeff a).mul (h.snd.amCoeff b)) .fixed

end

instance [Semiring R] [BoundedArithmetic R] : BoundedArithmetic (AddMonoidAlgebra R ℤ) :=
  shopAM BoundedArithmetic.add

section
variable {σ : Type v} [Finite σ]

instance : HeightBound (σ →₀ ℕ) := .map fun d i => d i

instance [Semiring R] [BoundedArithmetic R] :
    BoundedArithmetic (AddMonoidAlgebra R (σ →₀ ℕ)) := by
  apply shopAM
  apply Cheap.intro; start_ticket; intro r z h
  change WithinBound r (fun i => z.1 i + z.2 i) _
  apply WithinBound.pi
  intro i
  exact (show WithinBound r (z.1 i) .base from h.fst i).add
    (show WithinBound r (z.2 i) .base from h.snd i)

open MvPolynomial

namespace WithinBound
variable [CommSemiring R] {p : MvPolynomial σ R}

theorem mvCard (h : WithinBound r p t) : WithinBound r p.support.card t := h.amCard

theorem mvExp (h : WithinBound r p t) : ∀ d ∈ p.support, ∀ i, WithinBound r (d i) t := h.amExp

theorem mvCoeff (h : WithinBound r p t) : ∀ d, WithinBound r (p.coeff d) t := h.amCoeff

theorem mvCCheap : Cheap (fun x : R => (C x : MvPolynomial σ R)) := by
  apply Cheap.intro; start_ticket; intro r x h
  exact amSingle (m := (0:σ →₀ ℕ)) .fixed h

theorem mvC {x : R} (hx : WithinBound r x t) :
    WithinBound r (C x : MvPolynomial σ R)
      ((mvCCheap (R := R) (σ := σ)).bill.chain t) :=
  mvCCheap.run hx

variable {S : Type w} [CommSemiring S] [HeightBound S] [BoundedArithmetic S]

theorem mvEvalPaid :
    BoundExists fun u => ∀ {r} {p : MvPolynomial σ R} (φ : R →+* S) {x : σ → S},
      (∀ a, WithinBound r a t → WithinBound r (φ a) q) → WithinBound r p t → WithinBound r x s →
      WithinBound r (eval₂ φ x p) u := by
  classical
  let := Fintype.ofFinite σ
  start_ticket
  intro r p φ x hφ hp hx
  rw [eval₂_eq]
  apply sum hp.mvCard
  intro d hd
  apply mul (hφ _ (hp.mvCoeff d))
  apply prod (WithinBound.num.smaller (Finset.card_le_univ _))
  intro i _
  exact (hx.ap i).pow (hp.mvExp d hd i)

theorem mvEval (φ : R →+* S) {x : σ → S}
    (hp : WithinBound r p t) (hx : WithinBound r x s) (hφ : ∀ a, WithinBound r a t → WithinBound r (φ a) q) :
    WithinBound r (eval₂ φ x p)
      (mvEvalPaid (σ := σ) (R := R) (S := S) (t := t) (q := q) (s := s)).bill :=
  mvEvalPaid.pay φ hφ hp hx

end WithinBound
end

instance [Semiring R] [BoundedArithmetic R] : BoundedArithmetic (AddMonoidAlgebra R ℕ) :=
  shopAM BoundedArithmetic.add

instance [Semiring R] : HeightBound (Polynomial R) := .map Polynomial.toFinsupp

theorem WithinBound.toFinsupp [Semiring R] {p : Polynomial R} (h : WithinBound r p t) :
    WithinBound r p.toFinsupp t := h

theorem WithinBound.ofFinsupp [Semiring R] {p : Polynomial R} (h : WithinBound r p.toFinsupp t) :
    WithinBound r p t := h

instance [Semiring R] [BoundedArithmetic R] : BoundedArithmetic (Polynomial R) where
  add := by
    apply Cheap.intro; start_ticket; intro _ _ h
    apply WithinBound.ofFinsupp; rw [Polynomial.toFinsupp_add]
    exact h.fst.toFinsupp.add h.snd.toFinsupp
  mul := by
    apply Cheap.intro; start_ticket; intro _ _ h
    apply WithinBound.ofFinsupp; rw [Polynomial.toFinsupp_mul]
    exact h.fst.toFinsupp.mul h.snd.toFinsupp
