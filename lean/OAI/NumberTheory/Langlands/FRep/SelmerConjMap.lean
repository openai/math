module

public import OAI.NumberTheory.Langlands.FRep.FRepConjMap
public import OAI.NumberTheory.Langlands.FRep.SelmerMap

/-!
# Restriction of classes along conjugate maps
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable {k G H : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    (X : FRep k G)

lemma resH1_conjugate (i j : H →* G) (hi : Continuous i) (hj : Continuous j)
    (s : G) (h : ∀ g, s * i g = j g * s) (z) :
    (X.conjMapEquiv i j s h).congrH1 (X.resH1 i hi z) = X.resH1 j hj z := by
  induction z using H1.inductionOn with
  | mk c =>
    rw [resH1_mkH1, resH1_mkH1, Equiv.congrH1_mkH1, mkH1_eq_mkH1]
    refine ⟨c s, fun g => ?_⟩
    change X.ρ s (c (i g)) - c (j g) = X.ρ (j g) (c s) - c s
    have hx := congrArg c (h g)
    rw [c.map_mul, c.map_mul] at hx
    rw [sub_eq_sub_iff_add_eq_add, add_comm _ (c s), hx, add_comm]

lemma resH1_comp {H' : Type} [Group H'] [TopologicalSpace H']
    (i : H →* G) (j : H' →* H) (hi : Continuous i) (hj : Continuous j) (z) :
    (X.comp i).resH1 j hj (X.resH1 i hi z) =
      X.resH1 (i.comp j) (hi.comp hj) z := by
  induction z using H1.inductionOn; rfl

end OAI.NumberTheory.Langlands.FRep
