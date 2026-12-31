module

public import OAI.NumberTheory.Langlands.AG.DeltaDef
public import OAI.NumberTheory.Langlands.AG.ExactAPI

/-!
# Long exact sequences and isomorphisms, composition
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory.Category

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {H K : ℕ → C ⥤ D}

theorem LES.of_iso (h : LES H) (e : ∀ n, H n ≅ K n) : LES K := by
  obtain ⟨d⟩ := h
  refine ⟨{
    add := ?_
    δ := fun s n => (e n).inv.app _ ≫ d.δ s n ≫ (e (n+1)).hom.app _
    naturality := ?_
    mono := ?_
    exact₁ := ?_
    exact₂ := ?_
    exact₃ := ?_
  }⟩
  · intro n
    have := d.add n
    exact Functor.additive_of_iso (e n)
  · intro A B C₀ f g A' B' C₀' f' g' s s' n a b c hf hg
    rw [(e n).inv.naturality_assoc, ← assoc ((H n).map c), d.naturality s s' n a b c hf hg,
      assoc (d.δ s n), (e _).hom.naturality]
    simp only [assoc]
  · intro A B C₀ f g s
    have := d.mono s
    have : Mono ((K 0).map f ≫ (e 0).inv.app B) := by
      rw [(e 0).inv.naturality]
      infer_instance
    exact mono_of_mono _ ((e 0).inv.app B)
  · intro A B C₀ f g s n
    exact (d.exact₁ s n).of_iso ((e n).app _) ((e _).app _) ((e _).app _)
      ((e n).hom_inv_id_app_assoc _ _) (((e _).hom.naturality _).symm)
  · intro A B C₀ f g s n
    exact (d.exact₂ s n).of_iso ((e n).app _) ((e _).app _) ((e _).app _)
      (((e _).hom.naturality _).symm) (((e _).hom.naturality _).symm)
  · intro A B C₀ f g s n
    exact (d.exact₃ s n).of_iso ((e n).app _) ((e _).app _) ((e _).app _)
      (((e _).hom.naturality _).symm) ((e n).hom_inv_id_app_assoc _ _)

variable {E : Type*} [Category* E] [Preadditive E]

theorem LES.precomp (h : LES H) (F : E ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    LES (fun n => F ⋙ H n) := by
  obtain ⟨d⟩ := h
  refine ⟨{
    add n := by have := d.add n; infer_instance
    δ := fun s n => d.δ (s.map F) n
    naturality := ?_
    mono := fun s => d.mono (s.map F)
    exact₁ := fun s n => d.exact₁ (s.map F) n
    exact₂ := fun s n => d.exact₂ (s.map F) n
    exact₃ := fun s n => d.exact₃ (s.map F) n
  }⟩
  intro A B C₀ f g A' B' C₀' f' g' s s' n a b c hf hg
  exact d.naturality (s.map F) (s'.map F) n (F.map a) (F.map b) (F.map c)
    (by rw [← F.map_comp, hf, F.map_comp]) (by rw [← F.map_comp, hg, F.map_comp])

theorem LES.postcomp (h : LES H) (F : D ⥤ E)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    LES (fun n => H n ⋙ F) := by
  obtain ⟨d⟩ := h
  refine ⟨{
    add n := by have := d.add n; infer_instance
    δ := fun s n => F.map (d.δ s n)
    naturality := ?_
    mono := fun {A B C₀ f g} s => by
      have := d.mono s
      exact inferInstanceAs (Mono (F.map ((H 0).map f)))
    exact₁ := fun s n => (d.exact₁ s n).map F
    exact₂ := fun s n => (d.exact₂ s n).map F
    exact₃ := fun s n => (d.exact₃ s n).map F
  }⟩
  intro A B C₀ f g A' B' C₀' f' g' s s' n a b c hf hg
  exact ((F.map_comp _ _).symm.trans (congrArg F.map (d.naturality s s' n a b c hf hg))).trans
    (F.map_comp _ _)

end OAI.NumberTheory.Langlands.AG
