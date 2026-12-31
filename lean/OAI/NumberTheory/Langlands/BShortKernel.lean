module

public import OAI.NumberTheory.Langlands.AG.BShortOps
public import OAI.NumberTheory.Langlands.AG.QC.Surjective
import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic

/-!
# Kernel of a surjection onto a bundle

Even without a flat atlas, the pointwise kernel is quasi-coherent.
Also universal property for pointwise short exact sequences.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands

section
variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    {N P : Type} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {N' P' : Type} [AddCommGroup N'] [Module S N'] [AddCommGroup P'] [Module S P']
    {p : N →ₗ[R] P} {p' : N' →ₗ[S] P'}
    {f : N →ₛₗ[σ] N'} {g : P →ₛₗ[σ] P'} {i : LinearMap.ker p →ₛₗ[σ] LinearMap.ker p'}

lemma IsBC.ker_split (hf : IsBC f) (hg : IsBC g)
    (h : ∀ n, p' (f n) = g (p n))
    (hi : ∀ x, (i x : N') = f x)
    (s : P →ₗ[R] N) (hs : p ∘ₗ s = LinearMap.id) :
    IsBC i := by
  let r : N →ₗ[R] LinearMap.ker p :=
    (LinearMap.id - s ∘ₗ p).codRestrict _ fun n =>
      LinearMap.mem_ker.mpr ((map_sub p _ _).trans
        (sub_eq_zero.mpr (DFunLike.congr_fun hs (p n)).symm))
  have hr (x : LinearMap.ker p) : r x = x :=
    Subtype.ext (show x.val - s (p x) = x.val by simp)
  obtain ⟨s', hs', -⟩ := hg (f.comp s)
  obtain ⟨r', hr', -⟩ := hf (i.comp r)
  have he : (LinearMap.ker p').subtype ∘ₗ r' = LinearMap.id - s' ∘ₗ p' := by
    apply hf.ext
    intro n
    change (r' (f n) : N') = f n - s' (p' (f n))
    rw [hr', LinearMap.comp_apply, hi, h, hs']
    exact map_sub f _ _
  have hr'' (x : LinearMap.ker p') : r' x = x :=
    Subtype.ext ((DFunLike.congr_fun he x.val).trans
      (show x.val - s' (p' x) = x.val by simp))
  intro Q _ _ k
  obtain ⟨k', hk', hu⟩ := hf (k.comp r)
  refine ⟨k' ∘ₗ (LinearMap.ker p').subtype, fun x => ?_, fun l hl => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.subtype_apply, hi, hk', LinearMap.comp_apply, hr]
  · have e : l ∘ₗ r' = k' := hu _ fun n => by
      rw [LinearMap.comp_apply, hr', LinearMap.comp_apply, hl, LinearMap.comp_apply]
    ext x
    change l x = k' x
    rw [← e, LinearMap.comp_apply, hr'']

end

namespace AG.QC

variable {k : Type} [CommRing k] {X : Space k} {M N P Q : QC X} {i : M ⟶ N} {p : N ⟶ P}

lemma AppSEPair.mono (h : AppSEPair i p) : Mono i :=
  ⟨fun _ _ he => hom_ext fun _ x m =>
    h.injective x (congrArg (·.app x m) he)⟩

lemma AppSEPair.epi (h : AppSEPair i p) : Epi p :=
  Surjective.epi (fun _ x => h.surjective x)

lemma AppSEPair.exists_lift (h : AppSEPair i p) (a : Q ⟶ N) (ha : a ≫ p = 0) :
    ∃ u, u ≫ i = a := by
  choose l hl using fun {A} (x : X A) (q : Q.obj x) =>
    (h.exact x _).mp (congrArg (·.app x q) ha)
  exact ⟨{
    app := l
    app_add := fun x _ _ => h.injective x (by simp [hl])
    app_smul := fun x _ _ => h.injective x (by simp [hl])
    naturality := fun _ _ _ => h.injective _ (by simp [hl])
  }, hom_ext fun _ x q => hl x q⟩

lemma AppSEPair.exists_desc (h : AppSEPair i p) (a : N ⟶ Q) (ha : i ≫ a = 0) :
    ∃ u, p ≫ u = a :=
  ⟨_, Surjective.comp_desc (fun _ x => h.surjective x) a fun _ x _ hx => by
    obtain ⟨m, rfl⟩ := (h.exact x _).mp hx
    exact congrArg (·.app x m) ha⟩

lemma Surjective.exists_appSEPair (h : Surjective p) (hp : P.IsBundle) :
    ∃ (M : QC X) (i : M ⟶ N), AppSEPair i p := by
  let M : QC X := {
    obj := fun {A} x => ModuleCat.of A (LinearMap.ker (p.appL x))
    map := fun {A B x y} φ e n =>
      ⟨N.map φ e n, show p.app y _ = 0 by
        rw [p.naturality, show p.app x n = 0 from n.property, P.map_zero']⟩
    map_add' := fun _ _ _ _ => Subtype.ext (N.map_add' ..)
    map_smul' := fun _ _ _ _ => Subtype.ext (N.map_smul' ..)
    map_id := fun _ _ => Subtype.ext (N.map_id ..)
    map_map := fun _ _ _ _ _ => Subtype.ext (N.map_map ..)
    isBC' := by
      intro A B x y φ e
      have := (hp x).projective
      obtain ⟨s, hs⟩ := Module.projective_lifting_property (p.appL x) LinearMap.id (h x)
      exact IsBC.ker_split (p := p.appL x) (p' := p.appL y)
        (N.isBC φ e) (P.isBC φ e) (p.naturality φ e) (fun _ => rfl) s hs
  }
  let i : M ⟶ N := Hom.mk' (fun _ => Submodule.subtype _) fun _ _ _ => rfl
  refine ⟨M, i, fun _ x => sePair_module_iff.mpr
    ⟨Subtype.val_injective, fun n => ?_, h x⟩⟩
  exact ⟨fun hn => ⟨⟨n, hn⟩, rfl⟩, by rintro ⟨m, rfl⟩; exact m.property⟩

lemma Surjective.exists_bShort (h : Surjective p) (hn : N.IsBundle) (hp : P.IsBundle) :
    ∃ (M : QC X) (i : M ⟶ N), BShort i p := by
  obtain ⟨M, i, he⟩ := h.exists_appSEPair hp
  exact ⟨M, i, he.bShort_left hn hp⟩

end AG.QC
end OAI.NumberTheory.Langlands
