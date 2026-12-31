module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Paying separately at infinity and at the primes
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pin

open Filter

variable (f : Nat.Primes → ℝ) (hf : ∀ᶠ p in cofinite, f p = 0) (c : ℝ)

private def assign : Place ℚ → ℝ
| .finite v => f v.p
| .infinite _ => c

include hf in
private lemma small : (Function.support (assign f c)).Finite := by
  refine (((eventually_cofinite.mp hf).image (fun p => Place.finite (FinPlace.ratEquiv.symm p))).union
    (Set.finite_range Place.infinite)).subset ?_
  rintro (v|v) h
  · exact Or.inl ⟨v.p,h,congrArg Place.finite (FinPlace.ratEquiv.symm_apply_apply _)⟩
  · exact Or.inr ⟨v,rfl⟩

def purse : Pin :=
  atField (algebraMap ℚ _) (.ofSupportFinite _ (small f hf c))

lemma purse_finite {x : PinPoint} {v : FinPlace ℚ} (hx : x.rational = .finite v) :
    purse f hf c x = f v.p := by
  simp only [purse, atField_apply, PinPoint.restrict_rat, hx]
  rfl

lemma purse_infinite {x : PinPoint} {v} (hx : x.rational = .infinite v) :
    purse f hf c x = c := by
  simp only [purse, atField_apply, PinPoint.restrict_rat, hx]
  rfl

lemma purse_nonneg (h : ∀ p, 0 ≤ f p) (hc : 0 ≤ c) : 0 ≤ purse f hf c := by
  intro x
  cases hx : x.rational
  · rw [purse_finite _ _ _ hx]
    exact h _
  · rw [purse_infinite _ _ _ hx]
    exact hc

end OAI.NumberTheory.Langlands.BlochKato.TP.Pin
