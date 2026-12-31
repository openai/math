module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic.Devise
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spatial
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Take
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Finite generators for levels under extensions and retracts -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} {S : Site} {X Y : Spc} {f : X ⟶ Y}

namespace Sh

/-- Closure under 0, extensions and retracts. -/
structure ER (P : Sh S X → Prop) : Prop where
  zero : ∀ ⦃A : Sh S X⦄, (∀ p, Subsingleton (A.pt p)) → P A
  ses : ∀ ⦃A B C⦄ ⦃f : Hom A B⦄ ⦃g : Hom B C⦄, SES f g → P A → P C → P B
  retract : ∀ ⦃A B⦄ (f : Hom A B) (g : Hom B A), g.comp f = A.id → P B → P A

private lemma ER.favorite {P : Sh S X → Prop} (e : ER P) : Favorite ℓ P :=
  fun _ => ⟨fun h => e.zero h, fun _ _ _ _ _ s => e.ses s, fun _ _ a => e.retract a⟩

lemma ER.iso {P : Sh S X → Prop} (e : ER P) {A B : Sh S X} (i : A.Iso B) (p : P A) :
    P B := by
  obtain ⟨f,h⟩ := i
  exact e.retract h.symm f (by ext; exact h.apply_symm_apply ..) p

lemma ER.extend {P : Sh S Y → Prop} (e : ER P) (h : S.Embedded f) :
    ER (fun A => P (A.extend h)) where
  zero A a := e.zero (fun p => by
    by_cases z : p.Hit f
    · obtain ⟨q,rfl⟩ := z
      have := a q
      exact (A.bijective_unextend h q).1.subsingleton
    exact A.supported_extend h p z)
  ses _ _ _ _ _ s := e.ses (s.extend h)
  retract _ _ a b c := e.retract (a.extend h) (b.extend h) (by rw [← Hom.comp_extend,c,id_extend])

lemma Constructible.er_extend [S.Geo] (hf : Immersion f) (h : S.Embedded f)
    {A : Sh S X} (a : A.Constructible) : (A.extend h).Constructible := by
  refine Stratified.cut hf (a.stratified.mono ?_) (Stratified.of_forall ?_)
  · intro U u l
    exact l.of_bijective ((A.unextend h).pull u) (fun p => A.bijective_unextend h _)
  · intro U u e
    apply (quiet_zero (ℓ := 0) (b := Beat.all S U) ?_).lisse
    exact fun p => A.supported_extend h _ (fun x => e p.loc (by simpa using x.loc))

end Sh

namespace Adic

def HasGenerators (A : Adic ℓ S X) : Prop :=
  ∃ t : Set (Sh S X), t.Finite ∧ (∀ F ∈ t, F.Constructible ∧ F.Killed ℓ) ∧
    ∀ P, Sh.ER P → (∀ F ∈ t, P F) → ∀ n, P (A.obj n)

lemma Extension.obj_level {B : Adic ℓ S Y} {A : Adic ℓ S X}
    (e : B.Extension f A) (n) : (B.obj n).Extension f (A.obj n) := by
  obtain ⟨g,h⟩ := e.iso
  exact ⟨e.support n,g.app n,h n⟩

lemma Good.hasGenerators [NoetherianScheme X] [Concrete] [IntegralBC] [Fact ℓ.Prime]
    {A : Adic ℓ etale X} (a : A.Good) : A.HasGenerators := by
  refine a.devise HasGenerators ?_ ?_ ?_
  · rintro B - z
    exact ⟨∅,Set.finite_empty, fun _ e => e.elim,fun _ e _ n => e.zero (z n)⟩
  · rintro B C D f g s - - - ⟨b,bf,t,h⟩ ⟨d,df,u,k⟩
    refine ⟨b ∪ d, bf.union df, fun x hx => hx.elim (t x) (u x),fun P e q n =>
      e.ses (s n) (h P e (fun x hx => q x (Or.inl hx)) n)
        (k P e (fun x hx => q x (Or.inr hx)) n)⟩
  · rintro T _ _ i hi B C - - ext ⟨b,h⟩
    obtain ⟨p,-⟩ := etale.loc_surjective (Spec T) (origin T)
    obtain ⟨E,l,k,test⟩ := single_test ℓ p (etale.pathBase (Spec T)) b
    have em := embedded hi
    refine ⟨{E.extend em}, Set.finite_singleton _, ?_,fun P e q n => ?_⟩
    · rintro _ rfl
      exact ⟨l.constructible.er_extend hi em,Sh.Killed.extend k em⟩
    apply e.iso (em.unique ((C.obj n).extension em) (ext.obj_level n))
    exact test _ (e.extend em).favorite (q _ rfl) (h n)

end Adic
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
