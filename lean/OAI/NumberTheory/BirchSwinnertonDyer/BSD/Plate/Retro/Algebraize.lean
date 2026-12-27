module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.Top
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.BinaryGlue
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Zariski-local algebraization

For a finite topological cover `p : T → X.pt σ`, `HasModel p i`
means there's an algebraic (finite étale) model of the topological
cover pulled back to i. Prove the passage from local models to
a global model, by fullness and binary gluing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Plate.Retro
open Sch _root_.Topology Topology

variable {k : Type} [Field k] {X Y Z U V A B : Sch k} {σ : k →+* ℂ}
  {T : Type} [TopologicalSpace T]

def HasModel (p : T → X.pt σ) (i : U ⟶ X) : Prop :=
  ∃ (A : Sch k) (u : A ⟶ U), u.IsEtCover ∧
    ∃ t, TopPB t (u.app σ) p (i.app σ)

variable {p : T → X.pt σ}

namespace HasModel

lemma realize (h : HasModel p (𝟙 X)) :
    ∃ (Y : Sch k) (u : Y ⟶ X), u.IsEtCover ∧
      ∃ e : Y.pt σ ≃ₜ T, p ∘ e = u.app σ := by
  obtain ⟨Y,u,hu,t,ht⟩ := h
  have h := ht.isHomeomorph_fst (Homeomorph.refl _).isHomeomorph
  exact ⟨Y,u,hu,h.homeomorph,funext ht.w⟩

private lemma topPB {i : U ⟶ X} {u : A ⟶ X} {a : B ⟶ A} {b : B ⟶ U}
    (h : PtPullback a b u i) (σ : k →+* ℂ) : TopPB (a.app σ) (b.app σ) (u.app σ) (i.app σ) :=
  ⟨a.continuous_app _, b.continuous_app _, u.continuous_app _, i.continuous_app _,
    fun x => congr($(h.w).app σ x), fun x y => h.lift x y, fun h₁ h₂ => h.ext h₁ h₂,
    fun e e' => h.continuous_iff.mpr ⟨e,e'⟩⟩

lemma pull {i : U ⟶ X} (h : HasModel p i) (j : V ⟶ U) : HasModel p (j ≫ i) := by
  obtain ⟨A,u,hu,f,hf⟩ := h
  exact ⟨_,_,hu.of_ptPullback (fiberSquare u j),_,
    (topPB (fiberSquare u j) _).paste_horiz hf⟩

private lemma pb {i : U ⟶ X} {u : A ⟶ X} {a : B ⟶ A} {b : B ⟶ U}
    [Etale u.scheme.left] [LocallyOfFiniteType U.scheme.hom] [Etale b.scheme.left]
    (w : a ≫ u = b ≫ i) (h : TopPB (a.app σ) (b.app σ) (u.app σ) (i.app σ)) :
    IsPullback a b u i := by
  let g := fiberLift a b w
  have : Etale (fiberSnd u i).scheme.left :=
    MorphismProperty.of_isPullback (fiberSquare u i).scheme inferInstance
  have : Etale (g.scheme.left ≫ (fiberSnd u i).scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp]; exact ‹Etale b.scheme.left›
  have : Etale g.scheme.left := Etale.of_comp _ (fiberSnd u i).scheme.left
  have : LocallyOfFiniteType (fiberProd u i).scheme.hom := by
    rw [← Over.w (fiberSnd u i).scheme]; infer_instance
  have : IsIso g := NatHom.isIso_of_etale_bijective g
    (h.factor_isHomeomorph (topPB (fiberSquare u i) _) (fun _ => rfl) (fun _ => rfl)).bijective
  apply (fiberSquare u i).pb.of_iso (asIso g).symm (.refl _) (.refl _) (.refl _)
  · rw [← cancel_epi g, (asIso g).symm_hom, ← Category.assoc, ← Category.assoc,
      asIso_inv, IsIso.hom_inv_id, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  · rw [← cancel_epi g, (asIso g).symm_hom, ← Category.assoc, ← Category.assoc,
      asIso_inv, IsIso.hom_inv_id, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  · simp
  · simp

private lemma compare [IsAlgClosed k] {i : U ⟶ X} {u : A ⟶ U} (hu : u.IsEtCover)
    {f : A.pt σ → T} (hf : TopPB f (u.app σ) p (i.app σ))
    {j : V ⟶ X} {v : B ⟶ V} (hv : v.IsEtCover)
    [LocallyOfFiniteType V.scheme.hom] [IsSeparated V.scheme.hom]
    {g : B.pt σ → T} (hg : TopPB g (v.app σ) p (j.app σ))
    (l : V ⟶ U) (hl : l ≫ i = j) :
    ∃ a : B ⟶ A, IsPullback a v u l ∧ f ∘ a.app σ = g := by
  subst j
  obtain ⟨_,_⟩ := hv
  have := hu.etale
  have : LocallyOfFiniteType B.scheme.hom := by rw [← Over.w v.scheme]; infer_instance
  have : IsSeparated B.scheme.hom := by rw [← Over.w v.scheme]; infer_instance
  obtain ⟨t, ht, e⟩ := hg.factor hf (l.continuous_app _) (fun _ => rfl)
  obtain ⟨a,w,rfl⟩ := hu.full _ (v ≫ l) _ ht.continuous_fst ht.w
  exact ⟨a,pb w ht,funext fun b => (e b).symm⟩

variable {C W : Sch k}

private lemma glueEmb {a : A ⟶ C} {b : B ⟶ C} (cov : BinaryCover a b)
    {f : A.pt σ → T} {g : B.pt σ → T}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : ∀ x y, f x = g y ↔ a.app σ x = b.app σ y) :
    ∃ t, IsOpenEmbedding t ∧ t ∘ a.app σ = f ∧ t ∘ b.app σ = g := by
  have := cov.left
  have := cov.right
  have ha := a.isOpenEmbedding_app σ
  have hb := b.isOpenEmbedding_app σ
  let q := Sum.elim (a.app σ) (b.app σ)
  let r := Sum.elim f g
  have qs : Function.Surjective q := by
    intro z
    rcases cov.cov z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact ⟨.inl x,rfl⟩
    · exact ⟨.inr y,rfl⟩
  have qq : IsQuotientMap q :=
    (ha.isOpenMap.sumElim hb.isOpenMap).isQuotientMap (ha.continuous.sumElim hb.continuous) qs
  have iff (x y) : r x = r y ↔ q x = q y := by
    rcases x with x|x <;> rcases y with y|y
    · exact hf.injective.eq_iff.trans ha.injective.eq_iff.symm
    · exact h x y
    · exact eq_comm.trans ((h y x).trans eq_comm)
    · exact hg.injective.eq_iff.trans hb.injective.eq_iff.symm
  obtain ⟨s,hs⟩ := qs.hasRightInverse
  let t := r ∘ s
  have e : t ∘ q = r := funext fun x => (iff _ _).mpr (hs _)
  refine ⟨t,.of_continuous_injective_isOpenMap ?_ ?_ ?_,
    funext fun x => congrFun e (.inl x), funext fun y => congrFun e (.inr y)⟩
  · rw [qq.continuous_iff, e]
    exact hf.continuous.sumElim hg.continuous
  · intro x y h
    simpa only [hs _] using (iff (s x) (s y)).mp h
  · exact IsOpenMap.of_comp qq.continuous qs
      (e.symm ▸ hf.isOpenMap.sumElim hg.isOpenMap)

private lemma pair {i : U ⟶ X} {j : V ⟶ X} (cov : BinaryCover i j) :
    IsCover (Bool.rec (motive := fun b => (Bool.rec U V b : Sch k) ⟶ X) i j) := by
  refine IsCover.of_field (Bool.rec cov.left cov.right) ?_
  intro K _ σ x
  rcases cov.cov x with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

private lemma etCoverGlue {i : U ⟶ W} {j : V ⟶ W} (cov : BinaryCover i j)
    [LocallyOfFiniteType U.scheme.hom] [LocallyOfFiniteType V.scheme.hom]
    {u : A ⟶ U} {v : B ⟶ V} {w : C ⟶ W} (hu : u.IsEtCover) (hv : v.IsEtCover)
    {a : A ⟶ C} {b : B ⟶ C} (abc : BinaryCover a b)
    (wa : a ≫ w = u ≫ i) (wb : b ≫ w = v ≫ j)
    (pa : TopPB (a.app σ) (u.app σ) (w.app σ) (i.app σ))
    (pb' : TopPB (b.app σ) (v.app σ) (w.app σ) (j.app σ)) : w.IsEtCover := by
  have := hu.etale
  have := hv.etale
  have := cov.left
  have := cov.right
  have et : Etale w.scheme.left := by
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (pair abc).cover]
    rintro (_ | _)
    · change Etale (a.scheme.left ≫ _)
      rw [← Over.comp_left, ← scheme_comp, wa, scheme_comp, Over.comp_left]
      infer_instance
    · change Etale (b.scheme.left ≫ _)
      rw [← Over.comp_left, ← scheme_comp, wb, scheme_comp, Over.comp_left]
      infer_instance
  have ha := pb_scheme (pb wa pa)
  have hb := pb_scheme (pb wb pb')
  refine ⟨?_,et⟩
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsFinite) (pair cov).cover]
  rintro (_ | _)
  · change IsFinite (Limits.pullback.snd w.scheme.left i.scheme.left)
    rw [← MorphismProperty.cancel_left_of_respectsIso (@IsFinite) ha.isoPullback.hom,
      ha.isoPullback_hom_snd]
    exact hu.finite
  · change IsFinite (Limits.pullback.snd w.scheme.left j.scheme.left)
    rw [← MorphismProperty.cancel_left_of_respectsIso (@IsFinite) hb.isoPullback.hom,
      hb.isoPullback_hom_snd]
    exact hv.finite

variable [IsAlgClosed k]

private lemma glue {i : U ⟶ W} {j : V ⟶ W} (cov : BinaryCover i j)
    [LocallyOfFiniteType W.scheme.hom] [IsSeparated W.scheme.hom]
    {l : W ⟶ X} [IsOpenImmersion l.scheme.left]
    (hu₀ : HasModel p (i ≫ l)) (hv₀ : HasModel p (j ≫ l)) : HasModel p l := by
  have := cov.left
  have := cov.right
  have : LocallyOfFiniteType U.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  have : LocallyOfFiniteType V.scheme.hom := by rw [← Over.w j.scheme]; infer_instance
  have : IsSeparated U.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  -- intersection
  let R := fiberProd i j
  let r₁ : R ⟶ U := fiberFst i j
  let r₂ : R ⟶ V := fiberSnd i j
  have sq : PtPullback r₁ r₂ i j := fiberSquare i j
  have : IsOpenImmersion r₁.scheme.left :=
    MorphismProperty.of_isPullback sq.scheme.flip inferInstance
  have : IsOpenImmersion r₂.scheme.left :=
    MorphismProperty.of_isPullback sq.scheme inferInstance
  have : LocallyOfFiniteType R.scheme.hom := by rw [← Over.w r₁.scheme]; infer_instance
  have : IsSeparated R.scheme.hom := by rw [← Over.w r₁.scheme]; infer_instance
  obtain ⟨D,d,hd,h,hh⟩ := hu₀.pull r₁
  obtain ⟨A,u,hu,f,hf⟩ := hu₀
  obtain ⟨B,v,hv,g,hg⟩ := hv₀
  obtain ⟨s₁,p₁,e₁⟩ := compare hu hf hd hh r₁ rfl
  obtain ⟨s₂,p₂,e₂⟩ := compare hv hg hd hh r₂
    (by rw [← Category.assoc, ← sq.w, Category.assoc])
  have : IsOpenImmersion s₁.scheme.left :=
    MorphismProperty.of_isPullback (pb_scheme p₁).flip inferInstance
  have : IsOpenImmersion s₂.scheme.left :=
    MorphismProperty.of_isPullback (pb_scheme p₂).flip inferInstance
  -- Zariski gluing
  obtain ⟨C,a,b,cov',pb⟩ := BinaryCover.exists_glue s₁ s₂
  obtain ⟨w,wa,wb⟩ := (cov'.pushout pb).exists_desc (u ≫ i) (v ≫ j)
    (by rw [← Category.assoc, p₁.w, Category.assoc, sq.w, ← Category.assoc,
      ← p₂.w, Category.assoc])
  -- Topological gluing
  have hl := l.isOpenEmbedding_app σ
  have of' := hf.isOpenEmbedding_fst (hl.comp (i.isOpenEmbedding_app σ))
  have og := hg.isOpenEmbedding_fst (hl.comp (j.isOpenEmbedding_app σ))
  have iff (x y) : f x = g y ↔ a.app σ x = b.app σ y := by
    constructor
    · intro e
      obtain ⟨z,ex,-⟩ := sq.lift (u.app σ x) (v.app σ y)
        (hl.injective ((hf.w x).symm.trans ((congrArg p e).trans (hg.w y))))
      obtain ⟨z',rfl,-⟩ := (PtPullback.of p₁).lift x z ex.symm
      have : s₂.app σ z' = y :=
        og.injective ((congrFun (e₂.trans e₁.symm) z').trans e)
      subst y
      exact congr($(pb.w).app σ z')
    · intro e
      obtain ⟨z,rfl,rfl⟩ := (PtPullback.of pb).lift x y e
      exact congrFun (e₁.trans e₂.symm) z
  obtain ⟨t,ht,rfl,rfl⟩ := glueEmb cov' of' og iff
  have ea (x) : w.app σ (a.app σ x) = i.app σ (u.app σ x) := congr($(wa).app σ x)
  have eb (y) : w.app σ (b.app σ y) = j.app σ (v.app σ y) := congr($(wb).app σ y)
  have sq' : TopPB t (w.app σ) p (l.app σ) := by
    refine ⟨ht.continuous, w.continuous_app σ, hf.continuous_right, hl.continuous, ?_, ?_,
      fun e _ => ht.injective e, fun c _ => ht.continuous_iff.mpr c⟩
    · intro z
      rcases cov'.cov z with ⟨x,rfl⟩|⟨y,rfl⟩
      · rw [ea]; exact hf.w x
      · rw [eb]; exact hg.w y
    · intro s z e
      rcases cov.cov z with ⟨x,rfl⟩|⟨y,rfl⟩
      · obtain ⟨x',h,rfl⟩ := hf.exists_lift s x e
        exact ⟨_,h,ea x'⟩
      · obtain ⟨y',h,rfl⟩ := hg.exists_lift s y e
        exact ⟨_,h,eb y'⟩
  change TopPB _ _ _ (l.app σ ∘ i.app σ) at hf
  change TopPB _ _ _ (l.app σ ∘ j.app σ) at hg
  exact ⟨C,w,etCoverGlue cov hu hv cov' wa wb
    (hf.of_right sq' (i.continuous_app _) ea) (hg.of_right sq' (j.continuous_app _) eb), t, sq'⟩

variable [LocallyOfFiniteType X.scheme.hom] [IsSeparated X.scheme.hom]
    [QuasiCompact X.scheme.hom]

open OpenSub

lemma global (hp : Continuous p)
    (h : ∀ x : X.pt (.id k), ∃ (U : Sch k) (i : U ⟶ X),
      IsOpenImmersion i.scheme.left ∧ x ∈ Set.range (i.app _) ∧ HasModel p i) :
    HasModel p (𝟙 X) := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have := LocallyOfFiniteType.jacobsonSpace X.scheme.hom
  have : CompactSpace X.scheme.left := (quasiCompact_iff_compactSpace X.scheme.hom).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian X.scheme.left := {}
  have wf := InvImage.wf (orderIso X) wellFounded_gt
  obtain ⟨P,hP,max⟩ := wf.has_min {P | HasModel p P.ι} (by
    refine ⟨⊥,_,𝟙 _,.of_isIso _,?_⟩
    have : IsEmpty ((⊥ : X.OpenSub).obj.pt σ) := by
      refine ⟨fun x => ?_⟩
      have hx := x.2
      rw [contains_local, opens_bot] at hx
      exact hx
    exact ⟨isEmptyElim,continuous_of_const (fun x => isEmptyElim x),continuous_id,hp,
      (⊥ : X.OpenSub).ι.continuous_app _,fun x => isEmptyElim x,
      fun _ y => isEmptyElim y,fun {_ y} => isEmptyElim y,fun _ hy => hy⟩)
  have hall (x : X.pt (.id k)) : X.support x ∈ P.opens := by
    obtain ⟨U,i,_,⟨y,rfl⟩,hu⟩ := h x
    let Q := ofHom i
    have hQ : HasModel p Q.ι := by
      rw [← (isoOfHom i).inv_hom_id_assoc Q.ι]
      exact hu.pull _
    have : LocallyOfFiniteType (P ⊔ Q).obj.scheme.hom := by
      rw [← Over.w (P ⊔ Q).ι.scheme]; infer_instance
    have : IsSeparated (P ⊔ Q).obj.scheme.hom := by
      rw [← Over.w (P ⊔ Q).ι.scheme]; infer_instance
    have eq : P = P ⊔ Q := by
      by_contra ne
      exact max (P ⊔ Q) (glue (binary_sup P Q) hP hQ)
        ((orderIso X).lt_iff_lt.mpr (lt_of_le_of_ne le_sup_left ne))
    rw [eq, opens_sup]
    exact Or.inr ((Q.contains_local _).mp ⟨y,rfl⟩)
  have : P = ⊤ := by
    apply opens_injective
    rw [opens_top]
    apply SetLike.coe_injective
    change (P.opens : Set X.scheme.left) = Set.univ
    rw [← Set.compl_empty_iff, ← closure_inter_closedPoints P.opens.isOpen.isClosed_compl,
      ← closure_empty, ← range_support]
    congr 1
    exact Set.eq_empty_of_forall_notMem (by rintro _ ⟨h, x, rfl⟩; exact h (hall x))
  subst P
  rw [← (topIso X).inv_hom_id]
  exact pull hP _

end HasModel
end BSD.Plate.Retro

end OAI.NumberTheory.BirchSwinnertonDyer
