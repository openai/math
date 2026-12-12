module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Bank
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width

/-!
# Seed payload basics
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {Z : ℝ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

/-- Pass to larger uniform constant. -/
theorem ValidAt.mono (h : S.ValidAt q m C Z V o) {C' : ℕ}
    (hm : 1 ≤ m) (hl : 1 ≤ Real.log m) (hc : C ≤ C') :
    S.ValidAt q m C' Z V o :=
  { h with
    M_upper := h.M_upper.trans (pow_le_pow_right₀ (by exact_mod_cast hm) hc)
    card_X := h.card_X.trans (pow_le_pow_right₀ hm hc)
    card_W := h.card_W.trans (pow_le_pow_right₀ hm hc)
    width_x i j e := (h.width_x i j e).mono (pow_le_pow_right₀ hl hc)
    width_y i j e := (h.width_y i j e).mono (pow_le_pow_right₀ hl hc) }

/-- Pull the payload along a projection respecting centered views. -/
theorem ValidAt.pull (h : S.ValidAt q m C Z V o)
    {E' : Type} {V' : View Plane E'} {f : E' → E} (hf : V.center.comap f ≤ V'.center) :
    (S.pull f).ValidAt q m C Z V' (fun i ↦ o i ∘ f) :=
  let hf' : V.comap f ≤ V'.center := fun _ _ _ h ↦ (hf h).1
  { h with
    width_x i j e := h.width_x i j _
    width_y i j e := h.width_y i j _
    holds_x i j := (h.holds_x i j).pull hf
    holds_y i j := (h.holds_y i j).pull hf
    perm_pos i := (h.perm_pos i).pull hf
    perm_neg i := (h.perm_neg i).pull hf
    eq := by
      rw [h.eq]
      funext j e
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    agree t ht i j P hp := h.agree _ (ht.project hf') i j P hp
    localize t ht i j P hh hp := h.localize _ (ht.project hf') i j P hh hp }

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
