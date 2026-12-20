module

public import OAI.NumberTheory.BSD.C04.RF.Defs
public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.BSD.C04.BDiag.Tensor
import OAI.NumberTheory.BSD.Cat.Exact

/-!
# Escaping radices

For the slot comparison isomorphisms, we need a prime sequence identical
across all slots, intervals and families. Also a total gadget
`leap` for advancing by a shift (which will be positive eventually);
functorial and respects crossings even off-filter.
-/

public section
noncomputable section

open Filter
namespace OAI.NumberTheory.BSD

variable {A : AC} {pr : Set Nat.Primes}

namespace PlaceEnv

variable [A.Tensor] (V : PlaceEnv A pr) {I : Type*} (u : Ultrafilter I)

/-- One common escaping prime sequence. -/
def escaping : I → pr :=
  letI := V.exists_prime
  Classical.epsilon fun f => Tendsto f u Filter.cofinite

theorem escaping_tendsto [UFree u] :
    Tendsto (V.escaping u) u Filter.cofinite := by
  let := V.exists_prime
  let := V.infinite.to_subtype
  apply Classical.epsilon_spec (p := fun f : I → pr => Tendsto f u Filter.cofinite)
  let j := Infinite.natEmbedding pr
  obtain ⟨n, hn⟩ := UFree.exists_tendsto (U := u)
  rw [← Nat.cofinite_eq_atTop] at hn
  exact ⟨_, j.injective.tendsto_cofinite.comp hn⟩

theorem escaping_ne [UFree u] (p : pr) :
    ∀ᶠ i in (u : Filter I), V.escaping u i ≠ p :=
  (V.escaping_tendsto u).eventually (eventually_cofinite_ne p)

end PlaceEnv

namespace BDiag
open AC ShaFiniteness Stage

@[expose] def leap (T : RadDiag A pr) (p : pr) (w c : ℝ) :
    T.obj w ⟶ᵦ T.obj (w+c) :=
  if h : 0 ≤ c then T.rad p (le_add_of_nonneg_right h) else 0

theorem leap_eq (T : RadDiag A pr) (p : pr) (w : ℝ) {c : ℝ} (h : 0 ≤ c) :
    T.leap p w c = T.rad p (le_add_of_nonneg_right h) :=
  dite_eq_left h

theorem Hom.natural_leap {T S : RadDiag A pr} (f : T ⟶ᴰ S) (p : pr) (w c : ℝ) :
    f.app (w+c) ∘ᵦ T.leap p w c = S.leap p w c ∘ᵦ f.app w := by
  unfold leap
  split
  · exact f.natural_rad ..
  · simp

theorem RadLaw.leap {T : RadDiag A pr} (hT : T.RadLaw) (p q : pr)
    {a b : ℝ} (h : a ≤ b) (c : ℝ) :
    T.rad q (add_le_add_left h c) ∘ᵦ T.leap p a c = T.leap p b c ∘ᵦ T.rad q h := by
  unfold BDiag.leap
  split
  · exact hT.rad_comm p q _ _ _ _ (by abel)
  · simp

theorem leap_rten [A.Tensor] (T : RadDiag A pr) (N : A.Bundle)
    (p : pr) (w c : ℝ) :
    (T.rten N).leap p w c = T.leap p w c ⊗ₕᵦ N.id := by
  unfold leap
  split
  · rfl
  · simp

theorem IsCross.leap {X : RDiag A pr} {v : A.BarePlace} {t B C f}
    (hf : X.IsCross v t B C f) (p : pr) (w c : ℝ) :
    (f (w+c)).comp (((X.slotRad B).leap p w c).red v t) =
      (((X.slotRad C).leap p w c).red v t).comp (f w) := by
  unfold BDiag.leap
  split
  · exact hf.rad ..
  · simp [Bundle.Hom.red]

end BDiag
end OAI.NumberTheory.BSD
