module
public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import OAI.NumberTheory.BSD.C04.RLim.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04
open HeckeWeil.AR ShaFiniteness Filter

variable {I γ : Type*} {u : Ultrafilter I} {k : I → ℝ}
variable {L : I → Type*} {K : Type*}
variable [∀ i, RankLat (L i)] [RankLat K] [∀ i, FTh (L i)] [FTh K]

/-- If we take joins of dilated flag generators and zero at each stage,
the recipe allowed to depend on the outer number only, and the resulting
flags are uniformly bounded eventually, there is a specified limit flag. -/
def FirstCriterion (r : RLim u k L K) (n : I → ℕ)
    (eval : ∀ i, γ → F (L i)) (S : F K → Prop) : Prop :=
  ∀ (ps : ℕ → List (ℝ × γ)) (x : ∀ i, F (L i)),
    (∀ᶠ i in (u : Filter I),
      x i = (ps (n i)).foldr (fun p z => dil p.1 (eval i p.2) ⊔ z) 0) →
    (∃ A : ℝ, ∀ᶠ i in (u : Filter I), InCap 0 A (x i)) →
    ∃ y : F K, S y ∧ ∀ (s t : ℝ), s < t →
      cut y t ≤ r.lim (fun i => cut (x i) s) ∧
      r.lim (fun i => cut (x i) t) ≤ cut y s

end OAI.NumberTheory.BSD.C04
