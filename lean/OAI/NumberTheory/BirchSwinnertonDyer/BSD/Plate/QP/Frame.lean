module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Et
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Framing fibers of a finite étale morphism

Finite étale trivialization over a connected base by enumerating the fiber.
Over arbitrary base we obtain a finite family of framing covers, jointly surjective.

For a finite tuple length, the framing cover starts with the corresponding fiber power.
We select (open and closed) those tuples which give bijections to fibers. To see that
this works algebraically over k and gives the desired predicate on complex points, we
prove closure properties of the class of predicates represented by finite étale images.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common
open scoped Analytic

namespace BSD.Plate.QP

variable {k : Type} [Field k] {σ : k →+* ℂ}
variable {X Y Z : QP k} {p : Y ⟶ X}

/-- Predicates realized by images of finite étale morphisms. -/
def EtPred (S : X.space.pt σ → Prop) : Prop :=
  ∃ (Y : QP k) (p : Y ⟶ X), p.IsEtCover ∧ ∀ x, S x ↔ x ∈ Set.range (p.hom.app σ)


lemma Hom.IsEtCover.isClopen_range (hp : p.IsEtCover) :
    IsClopen (Set.range p.hom.scheme.left) :=
  have := hp.etale
  have := hp.finite
  ⟨p.hom.scheme.left.isClosedMap.isClosed_range,p.hom.scheme.left.isOpenMap.isOpen_range⟩

lemma etPred_iff {S : X.space.pt σ → Prop} :
    EtPred S ↔ ∃ U : Set X.space.scheme.left, IsClopen U ∧
      ∀ x, S x ↔ X.space.support x ∈ U := by
  constructor
  · rintro ⟨Y,p,hp,e⟩
    have := hp.etale
    exact ⟨_,hp.isClopen_range,fun x => (e x).trans (Sch.range_app_ac _ _)⟩
  · rintro ⟨U,hU,e⟩
    let V : X.space.OpenSub := Sch.OpenSub.ofOpens ⟨U,hU.2⟩
    have hr : Set.range V.ι.scheme.left = U := by simp [V,Sch.OpenSub.range_ι]
    have : IsClosedImmersion V.ι.scheme.left := .of_isPreimmersion _ (hr.symm ▸ hU.1)
    refine ⟨_,X.incl V inferInstance,?_,fun x => ?_⟩
    · change V.ι.IsEtCover
      constructor <;> infer_instance
    · change S x ↔ x ∈ Set.range (V.ι.app σ)
      rw [Sch.range_app_ac,hr,e]

namespace EtPred

variable {S T : X.space.pt σ → Prop}

lemma congr (h : EtPred S) (e : ∀ x, S x ↔ T x) : EtPred T := by
  rwa [← funext (fun x => propext (e x))]

lemma range (hp : p.IsEtCover) : EtPred (fun x => x ∈ Set.range (p.hom.app σ)) :=
  ⟨_,p,hp,fun _ => Iff.rfl⟩

lemma not (h : EtPred S) : EtPred (fun x => ¬ S x) := by
  obtain ⟨_,h,e⟩ := etPred_iff.mp h
  exact etPred_iff.mpr ⟨_,h.compl, fun x => not_congr (e x)⟩

lemma and (h : EtPred S) (k : EtPred T) : EtPred (fun x => S x ∧ T x) := by
  obtain ⟨_,h,e⟩ := etPred_iff.mp h
  obtain ⟨_,k,f⟩ := etPred_iff.mp k
  exact etPred_iff.mpr ⟨_,h.inter k,fun x => and_congr (e x) (f x)⟩

lemma all {I : Sort*} [Finite I] {S : I → X.space.pt σ → Prop} (h : ∀ i, EtPred (S i)) :
    EtPred (fun x => ∀ i, S i x) := by
  choose U h e using fun i => etPred_iff.mp (h i)
  exact etPred_iff.mpr ⟨_,isClopen_iInter_of_finite h, by simp [e]⟩

lemma preimage (h : EtPred S) (p : Y ⟶ X) : EtPred (fun x => S (p.hom.app σ x)) := by
  obtain ⟨U,h,e⟩ := etPred_iff.mp h
  exact etPred_iff.mpr ⟨_,h.preimage p.hom.scheme.left.continuous,by simp [e,Sch.support_app]⟩

lemma image {S : Y.space.pt σ → Prop} (h : EtPred S) (hp : p.IsEtCover) :
    EtPred (fun x => ∃ y, S y ∧ p.hom.app σ y = x) := by
  obtain ⟨Z,g,hg,e⟩ := h
  refine ⟨_,_,hg.comp hp, fun x => ?_⟩
  simp only [e]
  constructor
  · rintro ⟨y,⟨z,rfl⟩,rfl⟩
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨z,rfl⟩,rfl⟩

lemma eq (hp : p.IsEtCover) {a b : Z ⟶ Y} (h : a ≫ p = b ≫ p) :
    EtPred (fun z => a.hom.app σ z = b.hom.app σ z) := by
  let d := fiberLift (hp.fiberSmooth p) (𝟙 _) (𝟙 _) rfl
  have hd : d.IsEtCover := .of_comp (by exact .id Y) (hp.fiberSnd p)
  refine ((range (σ := σ) hd).preimage (fiberLift _ a b h)).congr ?_
  intro z
  constructor
  · rintro ⟨y,e⟩
    obtain ⟨e,f⟩ := Prod.mk.inj (congrArg (fun t => t.1) e)
    exact e.symm.trans f
  · intro e
    exact ⟨_,Subtype.ext (Prod.ext rfl e)⟩

end EtPred

structure Framer (p : Y ⟶ X) (σ : k →+* ℂ) where
  n : ℕ
  W : QP k
  q : W ⟶ X
  cov : q.IsEtCover
  v : Fin n → (W ⟶ Y)
  fac (i) : v i ≫ p = q
  inj (w) : Function.Injective (fun i => (v i).hom.app σ w)
  hit (w y) : p.hom.app σ y = q.hom.app σ w → ∃ i, (v i).hom.app σ w = y

namespace Hom.IsEtCover

variable (hp : p.IsEtCover)

include hp

private lemma surjPred {I : Type} [Finite I] (b : Z ⟶ X) (v : I → (Z ⟶ Y))
    (h : ∀ i, v i ≫ p = b) :
    EtPred (fun z => ∀ y, p.hom.app σ y = b.hom.app σ z → ∃ i, (v i).hom.app σ z = y) := by
  have e (i) : (QP.fiberSnd (hp.fiberSmooth b) ≫ v i) ≫ p = QP.fiberFst _ ≫ p := by
    rw [Category.assoc,h, (fiberSquare _).comm]
  refine ((EtPred.all (fun i => (EtPred.eq (σ := σ) hp (e i)).not)).image
    (hp.fiberSnd b)).not.congr ?_
  intro z
  constructor
  · intro hn y eq
    by_contra! he
    exact hn ⟨⟨(y,z),eq⟩,he,rfl⟩
  · rintro hs ⟨⟨⟨y,z⟩,eq⟩,he,rfl⟩
    obtain ⟨i,hi⟩ := hs y eq
    exact he i hi

private lemma injPred {I : Type} [Finite I] (b : Z ⟶ X) (v : I → (Z ⟶ Y))
    (h : ∀ i, v i ≫ p = b) :
    EtPred (fun z => Function.Injective (fun i => (v i).hom.app σ z)) := by
  have k (i j) := (EtPred.eq (σ := σ) hp ((h i).trans (h j).symm)).not
  refine (EtPred.all fun i => EtPred.all fun j =>
    EtPred.all fun (_ : i ≠ j) => k i j).congr ?_
  intro z
  exact ⟨fun h _ _ e => by_contra fun n => h _ _ n e,
    fun h _ _ n e => n (h e)⟩

lemma exists_framer_at (x : X.space.pt σ) :
    ∃ D : Framer p σ, x ∈ Set.range (D.q.hom.app σ) := by
  have : Finite (p.hom.app σ ⁻¹' {x}) := (hp.top σ).finite x
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (p.hom.app σ ⁻¹' {x})
  let b := hp.flagsX (Fin n)
  let v := hp.flagsV (Fin n)
  have h (i) : v i ≫ p = b := hp.flags_w _ i
  obtain ⟨W,f,hf,hf'⟩ := (injPred (σ := σ) hp b v h).and (surjPred hp b v h)
  let D : Framer p σ :=
    { n := n
      W := W
      q := f ≫ b
      cov := hf.comp (hp.flagsCov _)
      v := fun i => f ≫ v i
      fac := fun i => by rw [Category.assoc,h]
      inj := fun w => ((hf' _).mpr ⟨w,rfl⟩).1
      hit := fun w => ((hf' _).mpr ⟨w,rfl⟩).2 }
  obtain ⟨w,hw⟩ := (hf' ((hp.flagsHomeo _ σ).symm (.over x e.symm))).mp
    ⟨fun _ _ t => e.symm.injective (Subtype.ext t),fun y hy =>
    ⟨e ⟨y,hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)⟩⟩
  exact ⟨D,w,congrArg (b.hom.app σ) hw⟩

lemma isClopen_range_app (σ : k →+* ℂ) : IsClopen (Set.range (p.hom.app σ)) := by
  have := hp.etale
  have e : Set.range (p.hom.app σ) = X.space.support ⁻¹' Set.range p.hom.scheme.left :=
    Set.ext fun _ => Sch.range_app_ac _ _
  rw [e]
  exact hp.isClopen_range.preimage (X.space.continuous_support σ)

lemma exists_framer (σ : k →+* ℂ) [ConnectedSpace (X.space.pt σ)] :
    ∃ D : Framer p σ, Function.Surjective (D.q.hom.app σ) := by
  obtain ⟨D,h⟩ := hp.exists_framer_at (Classical.ofNonempty : X.space.pt σ)
  exact ⟨D, Set.range_eq_univ.mp ((D.cov.isClopen_range_app σ).eq_univ ⟨_,h⟩)⟩

lemma exists_framers (σ : k →+* ℂ) :
    ∃ (I : Type) (_ : Finite I) (D : I → Framer p σ),
      ∀ x, ∃ i, x ∈ Set.range ((D i).q.hom.app σ) := by
  choose D h using hp.exists_framer_at (σ := σ)
  choose U hU e using fun x => etPred_iff.mp (EtPred.range (σ := σ) (D x).cov)
  obtain ⟨s,hs⟩ := (TopologicalSpace.NoetherianSpace.isCompact _).elim_finite_subcover
    U (fun x => (hU x).2) Set.Subset.rfl
  refine ⟨s,inferInstance,fun i => D i, fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_iUnion.mpr ⟨x,(e x x).mp (h x)⟩))
  exact ⟨⟨i,hi⟩,(e i x).mpr hx⟩

end Hom.IsEtCover

namespace Framer
variable (D : Framer p σ) (w : D.W.space.pt σ)

lemma app (i) :
    p.hom.app σ ((D.v i).hom.app σ w) = D.q.hom.app σ w :=
  congrArg (fun t => t.hom.app σ w) (D.fac i)

@[expose]
def equiv : Fin D.n ≃ (p.hom.app σ ⁻¹' {D.q.hom.app σ w}) :=
  Equiv.ofBijective (fun i => ⟨_,D.app w i⟩)
    ⟨fun _ _ e => D.inj w (congrArg Subtype.val e), fun y =>
     (D.hit w y y.2).imp fun _ => Subtype.ext⟩

lemma equiv_apply (i) : ↑(D.equiv w i) = (D.v i).hom.app σ w := rfl

end Framer
end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
