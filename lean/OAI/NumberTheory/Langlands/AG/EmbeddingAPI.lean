module

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs
public import OAI.NumberTheory.Langlands.AG.QC.Generated
public import OAI.NumberTheory.Langlands.AG.ProjSpace.Lift

/-!
# Projective embeddings from ample lines
-/

@[expose] public section

open CategoryTheory Filter

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y : Space k}

/-- A linear system defining a quasi-compact immersion into projective space. -/
structure Embeds (f : X ⟶ Y) (L : Line X) {ι : Type} (s : ι → L.sheaf.Sec) : Prop where
  generates : Generates s
  immersion : Immersion (ProjSpace.lift f L s generates)
  quasiCompact : QuasiCompact (ProjSpace.lift f L s generates)

/-- Very ample in the sense of quasi-compact immersion into a fixed finite
projective space over the base. Mainly used over affine bases. -/
def VeryAmple (f : X ⟶ Y) (L : Line X) : Prop :=
  ∃ (d : ℕ) (s : Fin d → L.sheaf.Sec), Embeds f L s

variable {f : X ⟶ Y} {L : Line X}

lemma VeryAmple.generated (h : VeryAmple f L) : L.sheaf.Generated := by
  obtain ⟨_, _, hs⟩ := h
  exact hs.generates.generated

lemma VeryAmple.exists_immersion (h : VeryAmple f L) :
    ∃ (d : ℕ) (i : X ⟶ ProjSpace Y (Fin d)), Immersion i ∧ QuasiCompact i ∧
      i ≫ ProjSpace.π _ _ = f ∧ Nonempty (((ProjSpace.O1 _ _).pull i).sheaf ≅ L.sheaf) := by
  obtain ⟨d, s, hs⟩ := h
  exact ⟨_, _, hs.immersion, hs.quasiCompact, rfl, ⟨ProjSpace.liftIso f L s hs.generates⟩⟩

class EmbeddingAPI : Prop where
  eventually_veryAmple {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    Ample L → FiniteType f → IsAffine Y →
      ∀ᶠ n : ℤ in atTop, VeryAmple f (L.pow n)
  veryAmple_relAmple {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    VeryAmple f L → RelAmple f L
  veryAmple_finiteType {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    VeryAmple f L → FiniteType f
  veryAmple_of_iso {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L M : Line X} :
    VeryAmple f L → (L.sheaf ≅ M.sheaf) → VeryAmple f M

  embeds_veryAmple {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    ∀ {ι : Type} [Finite ι] {s : ι → _}, Embeds f L s → VeryAmple f L
  embeds_closedImm {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    ∀ {ι : Type} [Finite ι] {s : ι → _} (h : Embeds f L s),
      UniversallyClosed f → ClosedImm (ProjSpace.lift f L s h.generates)
  embeds_span {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    ∀ {ι ι' : Type} [Finite ι] [Finite ι'] {s : ι → _} {t : ι' → _},
      Embeds f L s → (∀ i, s i ∈ Submodule.span k (Set.range t)) → Embeds f L t

  veryAmple_of_immersion {k : Type} [CommRing k] {X Y : Space k} :
    ∀ {ι : Type} [Finite ι] {i : X ⟶ ProjSpace Y ι},
      Immersion i → QuasiCompact i →
        VeryAmple (i ≫ ProjSpace.π _ _) ((ProjSpace.O1 _ _).pull i)
  projMap_of_closedImm {k : Type} [CommRing k] {X Y : Space k} :
    ∀ {ι : Type} [Finite ι] {i : X ⟶ ProjSpace Y ι},
      ClosedImm i → ProjMap (i ≫ ProjSpace.π _ _)

alias Ample.eventually_veryAmple := EmbeddingAPI.eventually_veryAmple
alias VeryAmple.relAmple := EmbeddingAPI.veryAmple_relAmple
alias VeryAmple.finiteType := EmbeddingAPI.veryAmple_finiteType
alias VeryAmple.of_iso := EmbeddingAPI.veryAmple_of_iso
alias Embeds.veryAmple := EmbeddingAPI.embeds_veryAmple
alias Embeds.closedImm := EmbeddingAPI.embeds_closedImm
alias Embeds.span := EmbeddingAPI.embeds_span
alias VeryAmple.of_immersion := EmbeddingAPI.veryAmple_of_immersion
alias ProjMap.of_closedImm := EmbeddingAPI.projMap_of_closedImm

variable [EmbeddingAPI]

lemma VeryAmple.exists_closedImm (h : VeryAmple f L) (hf : UniversallyClosed f) :
    ∃ (d : ℕ) (i : X ⟶ ProjSpace Y (Fin d)), ClosedImm i ∧
      i ≫ ProjSpace.π _ _ = f ∧ Nonempty (((ProjSpace.O1 _ _).pull i).sheaf ≅ L.sheaf) := by
  obtain ⟨d, s, hs⟩ := h
  exact ⟨_, _, hs.closedImm hf, rfl, ⟨ProjSpace.liftIso f L s hs.generates⟩⟩

lemma Ample.exists_veryAmple (h : Ample L) (hf : FiniteType f) (hY : IsAffine Y) :
    ∃ n : ℤ, 0 < n ∧ VeryAmple f (L.pow n) :=
  ((eventually_gt_atTop (0 : ℤ)).and (h.eventually_veryAmple hf hY)).exists

lemma ProjMap.exists_closedImm (h : ProjMap f) (hY : IsAffine Y) :
    ∃ (d : ℕ) (i : X ⟶ ProjSpace Y (Fin d)), ClosedImm i ∧ i ≫ ProjSpace.π _ _ = f := by
  obtain ⟨_, hL⟩ := h.exists_ample hY
  obtain ⟨_, _, hv⟩ := hL.exists_veryAmple h.finiteType hY
  obtain ⟨d, i, hi, e, _⟩ := hv.exists_closedImm h.proper.universallyClosed
  exact ⟨d, i, hi, e⟩

lemma VeryAmple.quasiProjMap (h : VeryAmple f L) : QuasiProjMap f :=
  ⟨h.finiteType, ⟨_, h.relAmple⟩⟩

end OAI.NumberTheory.Langlands.AG
