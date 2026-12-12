module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Size
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.BoundedEquations
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ScalarCost
import OAI.AlgebraicGeometry.ZilberPink.Period.Place
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Consequences of genericity

Vanishing persists, in particular for instrument base tests
and cheap integer equations.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period MvPolynomial

variable {ι κ : Type}

def Records (n : ℕ) (x : ι → ℂ) (Z : Set (ι → ℂ)) : Prop :=
  ∀ p : MvPolynomial ι ℂ, PSize n p → eval x p = 0 → ∀ y ∈ Z, eval y p = 0

namespace Records

variable {m n : ℕ} {x : ι → ℂ} {Z : Set (ι → ℂ)}

theorem mono (h : Records n x Z) (hm : m ≤ n) : Records m x Z :=
  fun p hp => h p (hp.mono hm)

theorem subset (h : Records n x Z) {Y : Set (ι → ℂ)} (hs : Y ⊆ Z) : Records n x Y :=
  fun p hp hx y hy => h p hp hx y (hs hy)

private theorem zero (hn : 1 ≤ n) : Cost n n 0 :=
  Cost.zero.mono (by exact_mod_cast hn) (Nat.cast_nonneg _)

theorem proj (h : Records n x Z) {π : κ → ι} (hi : Function.Injective π) (hn : 1 ≤ n) :
    Records n (x ∘ π) ((fun y => y ∘ π) '' Z) := by
  rintro p hp hx _ ⟨y, hy, rfl⟩
  rw [← eval_rename]
  exact h _ (hp.rename (zero hn) hi) (by rwa [eval_rename]) _ hy

private theorem X_size (j : ι) (hn : 1 ≤ n) : PSize n (X j) := by
  classical
  refine ⟨by rwa [totalDegree_X], fun d => ?_⟩
  rw [coeff_X]
  split
  · exact Cost.one.mono (by exact_mod_cast hn) (Nat.cast_nonneg _)
  · exact zero hn

theorem vanishes (h : Records n x Z) (hn : 1 ≤ n)
    {j : ι} (hx : x j = 0) {y} (hy : y ∈ Z) : y j = 0 := by
  simpa only [eval_X] using h _ (X_size j hn) (by rwa [eval_X]) _ hy

theorem zeros (h : Records n x Z) (hn : 1 ≤ n)
    {P : Set (MvPolynomial ι ℤ)} (hm : m ≤ n) (hc : ∀ p ∈ P, Tile.Cheap m p)
    (hx : x ∈ Tile.zeros P) :
    Z ⊆ Tile.zeros P := by
  intro y hy p hp
  obtain ⟨hd, hf⟩ := hc p hp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : PSize n (map (algebraMap ℤ ℂ) p) := by
    refine ⟨?_, fun d => ?_⟩
    · rw [OAI.NumberTheory.Transcendence.Arith.totalDegree_map_of_injective (by exact Int.cast_injective)]
      exact hd.trans hm
    rw [coeff_map]
    refine (Cost.intCast _).mono hn' ?_
    refine (Real.log_le_self (by positivity)).trans (max_le hn' ?_)
    simpa using ((Nat.cast_le (α := ℝ)).mpr ((hf d).trans hm))
  rw [aeval_def, ← eval_map]
  exact h _ hs (by rw [eval_map]; exact hx p hp) _ hy

theorem into_base (h : Records n x Z) {i : OAI.NumberTheory.Transcendence.Groups.FI}
    {A : AffineSystem i} (size : A.Size n) {π : i → ι} (hi : Function.Injective π)
    (hx : x ∘ π ∈ A.base) : Set.MapsTo (fun y => y ∘ π) Z A.base := by
  obtain ⟨s, hs⟩ := A.mem_base_iff.mp hx
  intro y hy
  apply size.base_of_test
  intro p hp
  rw [← eval_rename]
  exact h _ (hp.1.rename size.zero hi) (by rw [eval_rename, ← hs]; exact hp.2 s) _ hy

end Records
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
