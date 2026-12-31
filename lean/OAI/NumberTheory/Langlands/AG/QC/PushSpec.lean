module

public import OAI.NumberTheory.Langlands.AG.QC.SecModel
public import OAI.NumberTheory.Langlands.AG.QC.Secs

/-!
# Pushforward: universal property, pushforward to an affine base
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

open Space Function

section

variable {M : QC X} {N : QC Y} {f : X ⟶ Y}

/-- Universal property for pushforward. -/
def IsPush (g : (pull f).obj N ⟶ M) : Prop :=
  ∀ Z : QC Y, Bijective (fun a : Z ⟶ N => (pull f).map a ≫ g)

lemma pushCounit_isPush (f : X ⟶ Y) [HasPush f] (M : QC X) :
    IsPush (pushCounit f M) := by
  intro Z
  rw [show (fun a => (pull f).map a ≫ pushCounit f M) =
    (pushHomEquiv f Z M).symm from funext (fun a => (pushHomEquiv_symm _ _).symm)]
  exact LinearEquiv.bijective _

lemma hasPush_of_exists
    (h : ∀ M : QC X, ∃ (N : QC Y) (g : (pull f).obj N ⟶ M), IsPush g) :
    HasPush f := by
  choose F g h using h
  let e (Z : QC Y) (M : QC X) : ((pull f).obj Z ⟶ M) ≃ (Z ⟶ F M) :=
    (Equiv.ofBijective _ (h M Z)).symm
  refine (Adjunction.adjunctionOfEquivRight e ?_).isLeftAdjoint
  intro Z Z' M a b
  apply (e _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (pull f).map (a ≫ e Z' M b) ≫ g M
  rw [Functor.map_comp, Category.assoc]
  exact congrArg ((pull f).map a ≫ ·) ((e Z' M).symm_apply_apply b).symm

lemma hasPush_comp {Z : Space k} (f : X ⟶ Y) (j : Y ⟶ Z)
    [HasPush f] [HasPush j] : HasPush (f ≫ j) :=
  inferInstanceAs ((pull j ⋙ pull f).IsLeftAdjoint)

/-- Pullback along an isomorphism. -/
def pullEquivalence (e : X ≅ Y) : QC Y ≌ QC X :=
  CategoryTheory.Equivalence.mk (pull e.hom) (pull e.inv)
    (eqToIso (by rw [← pull_comp, e.inv_hom_id, pull_id]))
    (eqToIso (by rw [← pull_comp, e.hom_inv_id, pull_id]))

lemma hasPush_of_iso (f : X ⟶ Y) [IsIso f] : HasPush f :=
  (pullEquivalence (asIso f)).isLeftAdjoint_functor

end

variable {M : QC X} {N : QC (Spec A)} {f : X ⟶ Spec A}

/-- Section map associated to a morphism from a pullback. -/
def specSections (g : (pull f).obj N ⟶ M) : N.obj (𝟙 A) → M.Sec :=
  fun n => ((specSec n).pull f).map g

lemma specSections_eval (g : (pull f).obj N ⟶ M) (n : N.obj (𝟙 A))
    {B} (x : X B) :
    (specSections g n).eval x = g.app x (N.specMap (f.app x) n) := rfl

lemma specSections_add (g : (pull f).obj N ⟶ M) (n n' : N.obj (𝟙 A)) :
    specSections g (n+n') = specSections g n + specSections g n' :=
  Sec.ext fun _ x => by
    erw [Sec.eval_add, specSections_eval, map_add, g.app_add]
    rfl

lemma specSections_smul (g : (pull f).obj N ⟶ M) (a : A) (n : N.obj (𝟙 A)) :
    specSections g (a • n) = Sec.scale f a (specSections g n) :=
  Sec.ext fun _ x => by
    erw [specSections_eval, LinearMap.map_smulₛₗ, g.app_smul]
    rfl

lemma specSections_comp {N' : QC (Spec A)} (a : N' ⟶ N)
    (g : (pull f).obj N ⟶ M) (n : N'.obj (𝟙 A)) :
    specSections ((pull f).map a ≫ g) n = specSections g (a.app (𝟙 A) n) :=
  Sec.ext fun _ x => congrArg (g.app x) (a.app_specMap _ _)

lemma ext_specSections {g g' : (pull f).obj N ⟶ M}
    (h : ∀ n, specSections g n = specSections g' n) :
    g = g' := by
  refine hom_ext fun _ x n => ?_
  change (N.obj (f.app x) : Type) at n
  induction n using (N.specMap_isBC (f.app x)).inductionOn with
  | mem n => exact congrArg (·.eval x) (h n)
  | add _ _ h h' => erw [g.app_add, g'.app_add, h, h']
  | smul _ _ h => erw [g.app_smul, g'.app_smul, h]

lemma isPush_of_specSections {g : (pull f).obj N ⟶ M}
    (h : Bijective (specSections g)) : IsPush g := by
  intro Z
  constructor
  · intro a b e
    beta_reduce at e
    refine spec_hom_ext fun n => h.1 ?_
    rw [← specSections_comp, ← specSections_comp, e]
  · intro b
    choose i hi using fun n => h.2 (specSections b n)
    let a : Z.obj (𝟙 A) →ₗ[A] N.obj (𝟙 A) :=
      { toFun := i
        map_add' := fun _ _ => h.1 (by simp only [hi, specSections_add])
        map_smul' := fun r n => by
          change i _ = r • i n
          exact h.1 (by simp only [hi, specSections_smul]) }
    refine ⟨specHom a, ext_specSections fun n => ?_⟩
    rw [specSections_comp, specHom_app]
    exact hi n

lemma pushCounit_specSections (f : X ⟶ Spec A) [HasPush f] (M : QC X) :
    Bijective (specSections (pushCounit f M)) := by
  let e : ((push f).obj M).obj (𝟙 A) ≃ ((push f).obj M).Sec :=
    ⟨specSec, fun s => s.eval (𝟙 A), specMap_id, specSec_inverse⟩
  have : specSections (pushCounit f M) = pushSecEquiv f M ∘ e :=
    funext fun _ => (pushSecEquiv_apply ..).symm
  rw [this]
  exact (pushSecEquiv f M).bijective.comp e.bijective

lemma SecModel.exists_isPush (S : SecModel f M) :
    ∃ g : (pull f).obj (tilde S.P) ⟶ M, IsPush g := by
  let e := (equivTilde S.P).symm
  let g : (pull f).obj (tilde S.P) ⟶ M :=
    fromSpec f (fun x => (S.eval x).comp e.toLinearMap) (fun φ h n => S.map_eval φ h (e n))
  refine ⟨g, isPush_of_specSections ?_⟩
  have t (n) : specSections g n = S.sec (e n) := by
    refine Sec.ext fun _ x => ?_
    unfold g
    rw [specSections_eval, fromSpec_app]
    rfl
  rw [show specSections g = S.sec ∘ e from funext t]
  exact S.sec.bijective.comp e.bijective

lemma hasPush_spec (f : X ⟶ Spec A) (h : ∀ M : QC X, Small.{0} M.Sec) :
    HasPush f := by
  apply hasPush_of_exists
  intro M
  obtain ⟨S⟩ := SecModel.nonempty f M
  exact ⟨_, S.exists_isPush⟩

lemma hasPush_toPt (h : ∀ M : QC X, Small.{0} M.Sec) :
    HasPush (toPt X) := by
  let e := ptIso k
  have := hasPush_of_iso e.inv
  have := hasPush_spec (toPt X ≫ e.hom) h
  exact hasPush_comp (toPt X ≫ e.hom) e.inv

/-- The section model over an affine base given by evaluation of pushforward. -/
def pushModel (f : X ⟶ Spec A) [HasPush f] (M : QC X) : SecModel f M where
  P := ((push f).obj M).obj (𝟙 A)
  sec := {
    __ := Equiv.ofBijective _ (pushCounit_specSections f M)
    map_add' := specSections_add _
  }
  smul a p _ x := congrArg (·.eval x) (specSections_smul (pushCounit f M) a p)

lemma pushModel_sec (f : X ⟶ Spec A) [HasPush f] (M : QC X)
    (n : ((push f).obj M).obj (𝟙 A)) :
    (pushModel f M).sec n = specSections (pushCounit f M) n := rfl

lemma pushModel_sec_naturality (f : X ⟶ Spec A) [HasPush f] {M M' : QC X}
    (g : M ⟶ M') (n : ((push f).obj M).obj (𝟙 A)) :
    (pushModel f M').sec (((push f).map g).app (𝟙 A) n) =
      ((pushModel f M).sec n).map g := by
  erw [pushModel_sec, pushModel_sec, ← specSections_comp,
    pushCounit_naturality]
  rfl

end OAI.NumberTheory.Langlands.AG.QC
