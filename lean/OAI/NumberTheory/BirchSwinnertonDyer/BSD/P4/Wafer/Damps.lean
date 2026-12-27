module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LES

/-!
# Damping an arrow

Package next and previous terms witnessing kernel- and cokernel-level
vanishing, convenient to map along exact functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {A B A' B' : C}

def Damps (f : A ⟶ B) (f' : A' ⟶ B') (u : A ⟶ A') (v : B ⟶ B') : Prop :=
  (∃ (K : C) (k : K ⟶ A), ExactPair k f ∧ k ≫ u = 0) ∧
  ∃ (Q : C) (q : B' ⟶ Q), ExactPair f' q ∧ v ≫ q = 0

variable {f : A ⟶ B} {f' : A' ⟶ B'} {u : A ⟶ A'} {v : B ⟶ B'}

lemma Damps.map {D : Type*} [Category* D] [Abelian D]
    (h : Damps f f' u v) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Damps (F.map f) (F.map f') (F.map u) (F.map v) := by
  obtain ⟨⟨_, _, e, z⟩, _, _, r, w⟩ := h
  exact ⟨⟨_, _, e.map F, by rw [← F.map_comp, z, F.map_zero]⟩, _, _, r.map F,
    by rw [← F.map_comp, w, F.map_zero]⟩

lemma Damps.iso {T : Type*} [Category* T] {F G : T ⥤ C} {a b c d : T}
    {f : a ⟶ b} {g : c ⟶ d} {u : a ⟶ c} {v : b ⟶ d}
    (h : Damps (F.map f) (F.map g) (F.map u) (F.map v)) (e : F ≅ G) :
    Damps (G.map f) (G.map g) (G.map u) (G.map v) := by
  obtain ⟨⟨_, k, s, z⟩, _, q, t, w⟩ := h
  refine ⟨⟨_, k ≫ e.hom.app _, s.of_iso (.refl _) (e.app _) (e.app _) ?_ (e.hom.naturality f).symm, ?_⟩,
    _, e.inv.app _ ≫ q, t.of_iso (e.app _) (e.app _) (.refl _) (e.hom.naturality g).symm ?_, ?_⟩
  · simp
  · rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, z, zero_comp]
  · simp
  · rw [e.inv.naturality_assoc, w, comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
