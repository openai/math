module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Beta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Fine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.AlgCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.SpreadEtale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Along
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineDescent
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.EtCover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs

/-!
# Erasing degree-one Betti cohomology

First erase on a finite topological cover: transport the primitive value for
a representative of each class simultaneously. Then show that a finite cover
is dominated by a canopy. Over an algebraically closed field this is immediate
by RET. Spread over a finite extension. Restricting down to k gives a cover;
over the complex points we need specifically the piece for the chosen embedding.
We get this using cofinality along the finite field extension.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Plate

open CategoryTheory Common AlgebraicGeometry
open scoped Analytic

namespace Canopy

section

open Sing


private lemma fadeTop (X : Type) [TopologicalSpace X] [OpenLC X]
    (A : Type) [AddCommGroup A] [Finite A] [Finite (Betti X A)] :
    ∃ (T : Type) (_ : TopologicalSpace T) (p : T → X) (hp : IsFiniteCover p),
      Function.Surjective p ∧
        ∀ b, (Betti X A).Deg 1 b → bPull hp.continuous A b = 0 := by
  choose c hc e using (Co X A).exists_cl
  let t : PathSys (fun _ : X => Betti X A → A) :=
    { along := fun γ u b => u b + evalPath γ (c b) (hc b)
      along_refl := by intros; funext; simp
      along_trans := by intros; funext; simp [add_assoc] }
  let hp := t.isFiniteCover_proj fun _ => inferInstance
  refine ⟨t.Total,inferInstance,t.proj,hp,fun x => ⟨⟨x,0⟩,rfl⟩,fun b hb => ?_⟩
  refine evalLoop_ext_all ((bPull hp.continuous A).deg₀ hb) (DG.deg_zero ..) fun x γ => ?_
  have h : t.along (γ.push hp.continuous) x.val = x.val :=
    (t.fiber _).injective ((t.maps_fiber _ _).trans (hp.isCoveringMap.monodromy_map γ))
  rw [map_zero, evalLoop_bPull, ← e b, evalLoop_cl]
  exact add_left_cancel ((congrFun h b).trans (add_zero _).symm)

end

section

variable {k l : Type} [Field k] [Field l] {X : QP k}

private lemma surjAC {X Y : QP ℂ} {f : X ⟶ Y} (hf : f.IsEtCover)
    (hs : Function.Surjective (f.hom.app (.id ℂ))) :
    Surjective f.hom.scheme.left := by
  have := hf.finite
  have h : Set.range (Y.space.support (f := .id ℂ)) ⊆ Set.range f.hom.scheme.left := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨_,(Sch.support_app f.hom x).symm⟩
  exact ⟨fun y => closure_minimal h f.hom.scheme.left.isClosedMap.isClosed_range
    (Sch.dense_support y)⟩

private lemma surjScheme {Y : QP k} {f : X ⟶ Y} (hf : f.IsEtCover)
    {σ : k →+* ℂ} (hs : Function.Surjective (f.hom.app σ)) :
    Surjective f.hom.scheme.left :=
  Sch.descend_left @Surjective (ff_field σ) _ (surjAC (hf.bc σ) hs)

private lemma counit {a : k →+* l} (he : a.IsEtCover) (ha : a.Smooth) :
    (X.restrictCounit a ha).IsEtCover := by
  obtain ⟨hf,he⟩ := (RingHom.isEtCover_iff_spMap a).mp he
  have : IsFinite (X.space.bcProj a) :=
    MorphismProperty.of_isPullback (X.space.isPullback_bc a).flip hf
  have : Etale (X.space.bcProj a) :=
    MorphismProperty.of_isPullback (X.space.isPullback_bc a).flip he
  change (Sch.restrictLift _ a (𝟙 (X.space.bc a))).IsEtCover
  constructor <;> rw [Sch.restrictLift_back, Sch.scheme_id, Over.id_left, Category.id_comp] <;> infer_instance

variable {T : Type} [TopologicalSpace T]

private def Aims (B : Vista k) (X : QP k) (p : T → B.pt X) : Prop :=
  ∃ (P : Canopy B X) (g : B.pt P.Y → T), Continuous g ∧ p ∘ g = P.map

private lemma overSection {Y : QP k} {B : Vista k}
    {f : Y ⟶ X} (hf : f.IsEtCover) (Q : Canopy B Y)
    {i : B.pt X → B.pt Y} {j : T → B.pt Q.Y} {p : T → B.pt X}
    (h : TopPB p j i Q.map) (hi : ∀ x, B.map f (i x) = x) :
    Aims B X p := by
  obtain ⟨P,⟨u⟩⟩ := Q.cofinal hf
  let s y := (P.pb f).lift y _ (hi _).symm
  have cs : Continuous s :=
    (P.pb f).continuous_lift continuous_id (h.continuous_right.comp P.continuous) _
  have e y : i (P.map y) = Q.map (u.g (s y)) :=
    ((u.w _).trans ((P.pb f).lift_snd ..)).symm
  exact ⟨P,fun y => h.lift _ _ (e y),
    h.continuous_lift P.continuous (u.continuous.comp cs) _, funext fun _ => h.lift_fst ..⟩

private lemma descend {a : k →+* l} (he : a.IsEtCover) (σ : l →+* ℂ)
    {Y : QP l} {f : Y ⟶ X.bc a} (hf : f.IsEtCover)
    (hs : Function.Surjective (f.hom.app σ))
    (inc : AlgebraicClosure k →+* ℂ)
    (e : inc.comp (algebraMap k _) = σ.comp a) :
    Aims ⟨σ.comp a,inc,e⟩ X (f.hom.app σ) := by
  have ha : a.Smooth := by
    let := a.toAlgebra
    have : Algebra.Etale k l := he.etale
    change Algebra.Smooth k l
    infer_instance
  have h : (f.restrict a ha).IsEtCover :=
    ⟨f.prop_along @IsFinite hf.finite _,f.prop_along @Etale hf.etale _⟩
  have : Surjective (f.restrict a ha).hom.scheme.left :=
    f.prop_along @Surjective (surjScheme hf hs) _
  have := h.etale
  let Q : Canopy ⟨σ.comp a,inc,e⟩ ((X.bc a).restrict a ha) :=
    ⟨_,_,h,Sch.surjective_app_ac _ _⟩
  exact overSection (counit he ha) Q ((f.pb_restrictIncl a ha).top σ)
    (Sch.restrictLift_app _ a (𝟙 _) σ)

private lemma stage {F : Type} [Field F]
    {a : k →+* l} (ha : a.IsEtCover) (j : l →+* F) (σ : F →+* ℂ)
    (inc : AlgebraicClosure k →+* ℂ)
    (h : inc.comp (algebraMap k _) = (σ.comp j).comp a)
    {Z : QP l} {g : Z ⟶ X.bc a} (hg : g.IsEtCover)
    {Y : QP F} {f : Y ⟶ X.bc (j.comp a)} (e : Z.bc j ≅ Y)
    (he : e.hom ≫ f = g.bc j)
    (hs : Function.Surjective (f.hom.app σ)) :
    Aims ⟨(σ.comp j).comp a,inc,h⟩ X (f.hom.app σ) := by
  have s : Function.Surjective (g.hom.app (σ.comp j)) := by
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨e.inv.hom.app σ y,congrArg (fun t => t.hom.app σ y)
      (show e.inv ≫ g.bc j = f by rw [← he, Iso.inv_hom_id_assoc])⟩
  obtain ⟨P,u,cu,eq⟩ := descend ha _ hg s inc h
  refine ⟨P,_,(e.hom.hom.continuous_app σ).comp cu,funext fun y => ?_⟩
  exact (congrArg (fun t => t.hom.app σ (u y)) he).trans (congrFun eq y)

private lemma spread
    (σ : AlgebraicClosure k →+* ℂ)
    {Y : QP (AlgebraicClosure k)} {f : Y ⟶ X.bc (algebraMap k _)}
    (hf : f.IsEtCover) (hs : Function.Surjective (f.hom.app σ)) :
    Aims ⟨_,σ,rfl⟩ X (f.hom.app σ) := by
  have : CharZero k := (σ.comp (algebraMap k _)).charZero
  obtain ⟨i,Z,g,hf,he,e,h⟩ :=
    (QP.eventually_finite_etale (RingNet.finFieldBase k _) f hf.finite hf.etale).exists
  have := i.finite
  have : Algebra.FormallyEtale k i.field := .of_isSeparable ..
  have : Algebra.Etale k i.field :=
    ⟨this,Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have ha : (algebraMap k i.field).IsEtCover := .algebra_map
  exact stage ha i.field.val.toRingHom σ σ rfl (g := g) ⟨hf,he⟩ e h hs

private lemma dominates
    (B : Vista k) {p : T → B.pt X} (hp : IsFiniteCover p)
    (hs : Function.Surjective p) : Aims B X p := by
  obtain ⟨_,σ,rfl⟩ := B
  obtain ⟨Y,f,hf,u,eq⟩ := (X.bc (algebraMap k _)).exists_etCover σ p hp
  obtain ⟨P,g,cg,h⟩ := spread σ hf (eq ▸ hs.comp u.surjective)
  exact ⟨P,_,u.continuous.comp cg, (Function.comp_assoc ..).symm.trans (eq.symm ▸ h)⟩

end


namespace Impl
variable {k : Type} [Field k] (B : Vista k) (X : QP k) (A : Type) [CommRing A] [Finite A]

open Sing

theorem finite_betti : Finite (X.B B.emb A) :=
  (X.finiteType_pt B.emb).finite_type A

theorem fade :
    ∃ P : Canopy B X,
      ∀ b, (X.B B.emb A).Deg 1 b → P.p.B B.emb A b = 0 := by
  have : Finite (Betti (B.pt X) A) := finite_betti B X A
  obtain ⟨T,_,p,hp,hs,h⟩ := fadeTop (B.pt X) A
  obtain ⟨P,g,cg,e⟩ := dominates B hp hs
  refine ⟨P,fun b hb => ?_⟩
  change bPull P.continuous A b = 0
  rw [← bPull_congr (hp.continuous.comp cg) _ _ (congrFun e),
    ← bPull_bPull cg hp.continuous, h _ hb, map_zero]

end Impl
end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
