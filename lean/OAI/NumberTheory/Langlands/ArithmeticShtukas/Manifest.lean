module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pickup
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ParadeRhythm.Rhythm
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.StandardLaw.Main

/-!
# Manifest as a rhythm with outer projection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply

namespace Manifest

variable {H : Type} {X : UFrame H} (M : Manifest V X)

lemma tendsto : Tendsto M.row V.f X.f := by
  intro s hs
  change ∀ᶠ j in V.f, M.row j ∈ s
  rw [← M.flat.eventually_iff, X.eventually_bind]
  exact (show ∀ᶠ k in X.f, k ∈ s from hs).mono fun k hk =>
    .of_forall fun _ => by rw [M.read]; exact hk

abbrev proj : V.Reindex X := ⟨M.row, M.tendsto⟩

abbrev beat (t : Tempo V) : ParadeRhythm X (fun _ => mainU) V :=
  ⟨M.flat, t, fun _ => mainTempo⟩

abbrev slice := M.flat.piece

@[simp] lemma row_slice (k j) : M.row (M.slice k j) = k := M.read k j

lemma steady [StandardLaw] {t : Tempo V} (ht : t.Valid) (main : M.Main t) :
    (M.beat t).Steady :=
  ⟨ht, .of_forall (fun _ => StandardLaw.main_valid), main⟩

lemma Meets.descend {α : Type*} {M : Manifest V X} {b : U.Branch V}
    (h : M.Meets b) (c : I → α) : ∃ c' : H → α, c' ∘ M.row = c ∘ b.base := by
  obtain ⟨f, hf⟩ := h
  refine ⟨c ∘ f, ?_⟩
  funext j
  obtain ⟨⟨k,i⟩,rfl⟩ := M.bij.2 j
  simp only [Function.comp_apply, M.read, hf]

end Manifest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
