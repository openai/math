module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LES

/-!
# Carrying equivariant LES
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D] [Abelian D]
  {X Y Z : C}

/-- The pair of arrows gives a long exact sequence under H, respecting
endomorphisms of the pair. -/
def CarriesLES (H : ℤ → C ⥤ D) (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ s : LES (fun i => (H i).map f) (fun i => (H i).map g),
    ∀ (x : X ⟶ X) (y : Y ⟶ Y) (z : Z ⟶ Z), x ≫ f = f ≫ y → y ≫ g = g ≫ z →
      s.Ladder s (fun i => (H i).map x) (fun i => (H i).map y) (fun i => (H i).map z)

namespace CarriesLES
variable {H K : ℤ → C ⥤ D} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma mk (s : LES (fun i => (H i).map f) (fun i => (H i).map g))
    (h : ∀ (x : X ⟶ X) (y : Y ⟶ Y) (z : Z ⟶ Z), x ≫ f = f ≫ y → y ≫ g = g ≫ z →
      ∀ i, (H i).map z ≫ s.δ i = s.δ i ≫ (H _).map x) :
    CarriesLES H f g := ⟨s, fun x y z hxy hyz => {
  comm₁ i := by rw [← Functor.map_comp,hxy,Functor.map_comp]
  comm₂ i := by rw [← Functor.map_comp,hyz,Functor.map_comp]
  comm₃' i j hij := by subst j; exact h x y z hxy hyz i
}⟩

lemma iso (h : CarriesLES H f g) (e : ∀ i, H i ≅ K i) :
    CarriesLES K f g := by
  obtain ⟨s,hs⟩ := h
  refine .mk (s.ofIso (fun i => (e i).app X) (fun i => (e i).app Y) (fun i => (e i).app Z)
    (fun i => ((e i).hom.naturality f).symm) (fun i => ((e i).hom.naturality g).symm)) ?_
  intro x y z hxy hyz i
  simp only [LES.ofIso, LES.δ, Iso.app_hom, Iso.app_inv]
  rw [(e i).inv.naturality_assoc, (hs x y z hxy hyz).comm₃'_assoc]
  simp

variable {E : Type*} [Category* E] [Abelian E]
  (F : D ⥤ E) [F.Full] [F.Faithful] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma reflect (h : CarriesLES (fun i => H i ⋙ F) f g) :
    CarriesLES H f g := by
  obtain ⟨s,hs⟩ := h
  let t : LES (fun i => (H i).map f) (fun i => (H i).map g) := {
    δ' i j h := F.preimage (s.δ' i j h)
    exact₁' i j h := by
      rw [← exactPair_map_iff F,F.map_preimage]
      exact s.exact₁' i j h
    exact₂ i := (exactPair_map_iff F).mp (s.exact₂ i)
    exact₃' i j h := by
      rw [← exactPair_map_iff F,F.map_preimage]
      exact s.exact₃' i j h
  }
  refine .mk t fun x y z hxy hyz i => ?_
  dsimp only [t,LES.δ]
  apply F.map_injective
  rw [F.map_comp,F.map_comp,F.map_preimage]
  exact (hs x y z hxy hyz).comm₃ i

end CarriesLES
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
