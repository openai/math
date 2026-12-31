module

public import OAI.NumberTheory.Langlands.AG.EO.Discrete
public import OAI.NumberTheory.Langlands.AG.EO.Descent
public import OAI.NumberTheory.Langlands.AG.Stack
public import OAI.NumberTheory.Langlands.AG.GD.Kernel.EffectiveKernel

/-!
# WK pullback to EO test
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y}
variable {f : X ⟶ Y}
variable {s : Set X.Pt} {t : Set Y.Pt}

namespace WK
variable [StackAPI k]
lemma pullG_kernel (a : GD.Map G (GD.discrete Y) f)
    (hf : FpqcSurj f) (sq : IsPullback G.src G.tgt f f)
    (e : ptMap f ⁻¹' t = s) : Function.Bijective (pullG a e.subset) := by
  obtain ⟨b,c,⟨τ⟩⟩ := GD.Kernel.bridge a sq
  have hb : ptMap (𝟙 X) ⁻¹' s = s := by ext; simp
  have li : Function.LeftInverse (pullG b hb.subset) (pullG c hb.subset) := fun x => by
    rw [← pullG_trans _ _ _ _ hb.subset, pullG_eq τ _ hb.subset, pullG_refl]
  have bij : Function.Bijective ((pullG c hb.subset) ∘ (pullG a e.subset)) := by
    have eq : (pullG c hb.subset) ∘ (pullG a e.subset) =
        (pullG ((GD.discrete Y).restrictMap f) e.subset : _ → _) := funext fun x => by
      rw [Function.comp_apply, ← pullG_trans _ _ _ _ e.subset,
        pullG_eq (GD.Kernel.transform _ _ rfl) _ e.subset]
    rw [eq]; exact StackAPI.restrict _ hf e
  exact (Function.Bijective.of_comp_iff' ⟨li.injective,bij.2.of_comp⟩ _).mp bij

end WK

namespace EO
section
variable [BM (Space k)] [Biv (Space k)]
lemma pull_kernel (a : GD.Map G (GD.discrete Y) f)
    (hf : ZarSurj f) (sq : IsPullback G.src G.tgt f f)
    (e : ptMap f ⁻¹' t = s) : Function.Bijective (pull a e) := by
  obtain ⟨b,c,⟨τ⟩⟩ := GD.Kernel.bridge a sq
  have hb : ptMap (𝟙 X) ⁻¹' s = s := by ext; simp
  have li : Function.LeftInverse (pull b hb) (pull c hb) := fun x => by
    rw [← pull_trans _ _ _ _ hb, pull_eq τ _ hb, pull_refl]
  have bij : Function.Bijective ((pull c hb) ∘ (pull a e)) := by
    have eq : (pull c hb) ∘ (pull a e) =
        (pull ((GD.discrete Y).restrictMap f) e : _ → _) := funext fun x => by
      rw [Function.comp_apply, ← pull_trans _ _ _ _ e,
        pull_eq (GD.Kernel.transform _ _ rfl) _ e]
    rw [eq]; exact by subst s; exact pull_restrict hf
  exact (Function.Bijective.of_comp_iff' ⟨li.injective,bij.2.of_comp⟩ _).mp bij

end
namespace Test
open WK

variable (T : Test G s)

abbrev loc := ptMap T.cover ⁻¹' T.locus

def kDiscrete : WK s G.steps →ₗ[ℚ] WK T.locus (GD.discrete T.space).steps :=
  Classical.epsilon fun F => ∀ x, pullG (GD.pairToDiscrete T.cover) (Set.Subset.refl T.loc) (F x)
    = pullG T.map T.cart.symm.subset x

def wk : WK s G.steps →ₗ[ℚ] WK T.locus := forget.comp T.kDiscrete

variable [StackAPI k]

lemma bij :
    Function.Bijective (pullG (GD.pairToDiscrete T.cover) (Set.Subset.refl T.loc)) :=
  pullG_kernel _ T.surj.fpqc (pb.isPullback ..) rfl

lemma pull_kDiscrete (x) :
    pullG (GD.pairToDiscrete T.cover) (Set.Subset.refl T.loc) (T.kDiscrete x)
    = pullG T.map T.cart.symm.subset x :=
  let e := LinearEquiv.ofBijective _ T.bij
  Classical.epsilon_spec (p := fun F : WK s G.steps →ₗ[ℚ] WK T.locus _ =>
    ∀ x, e (F x) = pullG T.map T.cart.symm.subset x) ⟨e.symm.toLinearMap.comp _, fun _ =>
      e.apply_symm_apply _⟩ x



lemma wk_post (a : GD.Map G H f) (e : ptMap f ⁻¹' t = s) (x) :
    T.wk (pullG a e.subset x) = (T.post a e).wk x := by
  have h := (T.post a e).pull_kDiscrete x
  change pullG (GD.pairToDiscrete T.cover) _ _ = pullG (T.map.trans a) _ x at h
  apply congrArg forget
  apply T.bij.1
  rw [pull_kDiscrete]
  exact ((pullG_trans _ _ T.cart.symm.subset e.subset _ _).symm.trans h.symm)

lemma pull_wk_cover (x) :
    WK.pull T.cover (Set.Subset.refl T.loc) (T.wk x) =
      WK.pull T.f T.cart.symm.subset (forget x) := by
  have h := congrArg forget (T.pull_kDiscrete x)
  rw [forget_pullG,forget_pullG] at h
  exact h

lemma pull_wk {U : Test G s} {g : T.space ⟶ U.space}
    (o : T.Over U g) (e : ptMap g ⁻¹' U.locus ⊆ T.locus) (x) :
    WK.pull g e (U.wk x) = T.wk x := by
  obtain ⟨v,h,⟨τ⟩⟩ := o
  have eu : ptMap (T.cover ≫ g) ⁻¹' U.locus ⊆ T.loc := fun z hz => e (by
    simpa only [Set.mem_preimage,ptMap_comp] using hz)
  have ev : ptMap v ⁻¹' U.loc ⊆ T.loc := fun z hz => eu (by
    rw [← h]; simpa only [Set.mem_preimage,ptMap_comp] using hz)
  have e' : ptMap (v ≫ U.f) ⁻¹' s ⊆ T.loc := fun z hz => ev (U.cart.symm.subset (by
    simpa only [Set.mem_preimage,ptMap_comp] using hz))
  let m := (GD.discrete _).fromDiscrete g
  have z : pullG m e (U.kDiscrete x) = T.kDiscrete x := by
    apply T.bij.1
    rw [pull_kDiscrete, ← pullG_trans _ _ _ _ eu,
      pullG_eq (GD.Kernel.transform _ ((GD.pairMap h).trans (GD.pairToDiscrete U.cover)) h.symm)
        _ (h.symm ▸ eu),
      pullG_trans _ _ ev (Set.Subset.refl U.loc), U.pull_kDiscrete,
      ← pullG_trans _ _ _ _ e', pullG_eq τ T.cart.symm.subset e']
  exact (forget_pullG m e _).symm.trans (congrArg forget z)

lemma wk_atlas (x : WK s G.steps) : (atlas G s).wk x = forget x := by
  have inj {t : Set X.Pt} (e : t = s) (h : ptMap (𝟙 X) ⁻¹' s ⊆ t) :
      Function.Injective (WK.pull (𝟙 X) h) := by
    subst t; intro x y e; rwa [WK.pull_id,WK.pull_id] at e
  exact inj (t := ptMap (𝟙 X) ⁻¹' s) (by ext; simp) .rfl ((atlas G s).pull_wk_cover x)

end Test
end EO
end OAI.NumberTheory.Langlands.AG
