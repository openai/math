module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.SelmerGeometric

/-!
# Upper bound as numerical statement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open FRep

variable [PeriodRings] [LocalWDData]

def RatWith (R : ℤ → ℤ → Prop) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {V : FRep (QpBar p) (AbsGal ℚ)}
    {ι : QpBar p ≃+* ℂ},
    V.Geometric → V.Simple → V.HasWeight ι (-1) →
    R (V.hSelmer ∅) (V.ordL ι ∅)

open Module in
lemma UpperRat.ratWith [BK.Geo] (h : UpperRat) : RatWith (· ≤ ·) := by
  intro p _ V ι hg hs hw
  obtain ⟨x,hx⟩ := exists_linearIndependent_of_le_finrank
    (R := QpBar p) (M := V.selmer ∅) le_rfl
  choose c hc using fun i => V.mkH1_surjective (x i).val
  unfold hSelmer
  refine h hg hs hw c (fun i => ((c i).mkH1_mem_geomExt hg).mp ?_) ?_
  · rw [hc]
    exact V.selmer_le_geomExt ∅ (x i).property
  · rw [show V.mkH1 ∘ c = _ from funext hc]
    exact hx.map' (V.selmer ∅).subtype (Submodule.ker_subtype _)

end OAI.NumberTheory.Langlands.BlochKato
