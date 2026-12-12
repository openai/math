module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialCost

/-!
# More polynomial cargo

Partial derivatives and finitary products/sums.
`diff_size` copied from OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.Finish
(including its OAI.NumberTheory.PadicHodge.Positive.Rational reuse).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard MvPolynomial

section
open Real OAI.NumberTheory.Transcendence.Arith
variable {ι : Type} {d M : ℝ}

lemma diff_size {P : MvPolynomial ι ℤ} (i : ι) (h : IntMvSize d M P) :
    IntMvSize d (M+d) (pderiv i P) := by
  constructor
  · refine (Nat.cast_le.mpr ?_).trans h.deg
    -- As in OAI.NumberTheory.PadicHodge.Positive.Rational totalDegree_pderiv_lt
    apply Finset.sup_le
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at this
    exact le_trans (Nat.le_add_right _ _) this
  · intro m
    rw [MvPolynomial.coeff, coeff_pderiv]
    by_cases z : AddMonoidAlgebra.coeff P (m + Finsupp.single i 1) = 0
    · rw [z,zero_mul,norm_zero]; exact (exp_pos _).le
    have u := monomial_le_degreeOf i (mem_support_iff.mpr z)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at u
    rw [exp_add, norm_mul, ← Nat.cast_add_one, Int.norm_natCast]
    apply mul_le_mul (h.coeff _) _ (Nat.cast_nonneg _) (exp_pos _).le
    exact (Nat.cast_le.mpr (u.trans (degreeOf_le_totalDegree ..))).trans
      (h.deg.trans (by linarith [add_one_le_exp d]))

end

theorem ZPay.partial_up :
    ∀ᵂ M, ∀ {i : Ix} {l : Tier}, Strong l →
      ∀ {p : ZPoly i}, ZPay l p →
        ∀ j : i.E, MPay l (i := i) ☆(pderiv j (map (algebraMap ℤ ℂ) p)) := by
  eventually M =>
  intro i l gl p hp j
  obtain ⟨d,h,hd,hh,h1,dh,size⟩ := (‡ZPay.request hp).get gl
  refine ⟨_,_,hd,gl.high.add hh (gl.lift hd (by positivity)),?_⟩
  transfer [size,h1,dh]
  rw [pderiv_map]
  exact Mass.of_int h1 (by linarith) (diff_size _ size)

namespace Cargo

abbrev Family [M : World] (k i : Ix) := ★(k.α → MvPolynomial i.α ℂ)

section
variable [M : World] {k i : Ix}

abbrev get (f : Family k i) (j : k.E) : MP i := ☆(f j)
abbrev sum (f : Family k i) (s : ★(Finset k.α)) : MP i := ☆(∑ j ∈ s, f j)
abbrev prod (f : Family k i) (s : ★(Finset k.α)) : MP i := ☆(∏ j ∈ s, f j)

end

theorem both :
    ∀ᵂ M, ∀ {l}, Strong l → ∀ {k i : Ix}, StdArity k → StdArity i →
      ∀ f : Family k i, (∀ j, MPay l (get f j)) →
        ∀ s, MPay l (sum f s) ∧ MPay l (prod f s) := by
  eventually M =>
  have := ‡book
  intro l gl k i hk hi f hf s
  obtain ⟨n,hs⟩ : Standard ☆(s.card) :=
    hk.of_le (by transfer; exact Finset.card_le_univ _)
  induction n generalizing s with
  | zero =>
    obtain ⟨e,g⟩ : sum f s = MP.zero i ∧ prod f s = MP.C i 1 := by
      transfer [hs]
      replace hs := hs.symm
      simp at hs
      simp [hs]
    rw [e,g]
    exact ⟨‡MPay.zero gl,‡MPay.const gl (Paid.one gl.toSound)⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hs
    obtain ⟨j,t,c,e,g⟩ : ∃ (j : k.E) (t : ★(Finset k.α)), ☆(t.card) = n ∧
        sum f s = (get f j).add (sum f t) ∧
        prod f s = (get f j).mul (prod f t) := by
      transfer [hs]
      obtain ⟨j,hj⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨j,s.erase j,by rw [Finset.card_erase_of_mem hj]; omega,
        (Finset.add_sum_erase s _ hj).symm,(Finset.mul_prod_erase s _ hj).symm⟩
    obtain ⟨p,q⟩ := ih t c.symm
    rw [e,g]
    exact ⟨‡MPay.add gl (hf _) p, ‡MPay.mul gl hi (hf _) q⟩

end Cargo

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
