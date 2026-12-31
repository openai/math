module

public import OAI.NumberTheory.Langlands.AG.NormalAPI
import OAI.NumberTheory.Langlands.AG.Seed
import OAI.NumberTheory.Langlands.AG.Space.Patching
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Normalization in the field of a point -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

namespace Seed

variable {k : Type} [CommRing k] {X : Space k} {K : CommAlgCat.{0} k}

private lemma patch {I : Type*} {U V : I → Space k}
    {f : ∀ i, U i ⟶ X} {g : ∀ i, V i ⟶ U i}
    (hK : IsField K) (x : X K) (y : ∀ i, V i K)
    (hf : ∀ i, OpenImm (f i)) (hg : ∀ i, IntegralMap (g i))
    (hy : ∀ i, (g i ≫ f i).app (y i) = x)
    (hs : ∀ i, Seeds (y i)) :
    ∃ p : Patching f g, ∀ i j,
      p.move (y i) ((g j).app (y j)) ((hy i).trans (hy j).symm) = y j := by
  let G i := g i ≫ f i
  let W i j := pb (G i) (f j)
  let w i j : W i j K := ⟨(y i, (g j).app (y j)), (hy i).trans (hy j).symm⟩
  have hw i j : Seeds (w i j) := (hs i).openImm hK ((hf j).pb_fst (G i)) (u := w i j)
  choose t fac eq using fun i j => (hw i j).lift hK (hg j) (y j) (pb.snd ..) rfl
  refine ⟨{
    move := fun {A i j} v u e => (t i j).app ⟨(v, u), e⟩
    map := fun _ _ _ _ => (Hom.naturality ..).symm
    over := fun {A i j} v u e => congrArg (·.app ⟨(v, u), e⟩) (fac i j)
    self := ?_
    trans := ?_ }, eq⟩
  · intro A i v
    let d : V i ⟶ W i i := pb.lift (𝟙 _) (g i) (Category.id_comp (G i))
    have : d ≫ t i i = 𝟙 _ := (hs i).unique hK (hg i)
      (by rw [Category.assoc, fac, Category.id_comp]; rfl) (eq i i)
    exact congrArg (·.app v) this
  · intro A i j l v u r e e'
    let a := pb.fst (G i) (f j)
    have key : t i j ≫ G j = a ≫ G i := by
      change _ ≫ _ ≫ _ = _
      rw [← Category.assoc, fac]
      exact (pb.condition ..).symm
    let T := pb (a ≫ G i) (f l)
    let b := pb.fst (a ≫ G i) (f l)
    let c := pb.snd (a ≫ G i) (f l)
    let d : T ⟶ W i l := pb.lift (b ≫ a) c (by rw [Category.assoc]; exact pb.condition ..)
    let d' : T ⟶ W j l := pb.lift (b ≫ t i j) c (by rw [Category.assoc, key]; exact pb.condition ..)
    let z : T K := ⟨(w i j, (g l).app (y l)), (hy i).trans (hy l).symm⟩
    have hz : Seeds z := (hw i j).openImm hK ((hf l).pb_fst _) (u := z)
    have et : d' ≫ t j l = d ≫ t i l := by
      refine hz.unique hK (hg l) (by rw [Category.assoc, fac, Category.assoc, fac]; rfl) ?_
      have : d'.app z = w j l := Subtype.ext (Prod.ext (eq i j) rfl)
      rw [comp_app, this, eq]
      exact (eq i l).symm
    exact congrArg (·.app ⟨(⟨(v, u), e⟩, r), e'⟩) et

private lemma of_dense [IsScheme X] (hK : IsField K) (x : X K)
    (hd : DenseRange (point x)) :
    ∃ (Y : Space k) (f : Y ⟶ X), IntegralMap f ∧ ∃ y, f.app y = x ∧ NormalIn y := by
  choose A u hu hp using IsScheme.exists_chart (X := X)
  let f i := ofPoint (u i)
  have hf i : OpenImm (f i) := hu i
  have hi i : i ∈ Set.range (ptMap (f i)) := (range_ptMap_ofPoint _).ge (hp i)
  have cov : FpqcJoint f := .of_flat_lfp (fun i => (hf i).etale.smooth.flat)
    (fun i => (hf i).etale.smooth.locallyFinitePresentation) (fun i => ⟨i, hi i⟩)
  choose φ e using fun i => Seeds.open_lift hK hd (hf i) (hi i).choose
  choose B v ψ hv hc hψ using fun i => Seeds.exists_affine (φ i)
  let g i := Spec.map (v i)
  have hy i : (g i ≫ f i).app (ψ i) = x := by
    change (f i).app (v i ≫ ψ i) = x
    rw [hψ, e]
  obtain ⟨p, hp⟩ := patch (g := g) hK x ψ hf hv hy (fun i => (hc i).seeds)
  obtain ⟨Y, a, b, _, sq, m⟩ := p.exists_space cov
  have ha : IntegralMap a := FpqcLocal.of_joint _ (relFpqc _) cov fun i =>
    BaseStable.factor IntegralMap (sq i) (hv i) (pb.isPullback ..) (𝟙 _) (Category.id_comp _)
  let := hK.toField
  let j := point x ⊥
  refine ⟨Y, a, ha, (b j).app (ψ j), by erw [← comp_app, (sq j).w, hy], Seeds.normalIn ?_ hK⟩
  intro q
  have : FpqcJoint b := cov.base (fun i => (sq i).flip)
  obtain ⟨i, hi⟩ := this.pt q
  exact ⟨_, b i, ψ i, (hf i).base (sq i).flip, hi, by erw [← hp j i, m], hc i⟩

theorem field (k : Type) [CommRing k] : FieldNormalizationAPI k where
  exists_normalIn {X} _ {K} hK x := by
    let S := closure (Set.range (point x))
    let i := (X.red S).ι
    have hi : ClosedImm i := closedImm_red isClosed_closure
    have := hi.representable.scheme
    let := hK.toField
    let x' : (X.red S).space K := ⟨x, (mem_red_iff _).mpr (fun _ => subset_closure ⟨_, rfl⟩)⟩
    have hd : DenseRange (point x') := by
      intro q
      rw [hi.pt.isInducing.closure_eq_preimage_closure_image, ← Set.range_comp,
        show ptMap i ∘ point x' = point x from funext (ptMap_point i x')]
      exact (range_red S).le ⟨_, rfl⟩
    obtain ⟨Y, f, hf, y, e, hy⟩ := of_dense hK x' hd
    exact ⟨Y, f ≫ i, hf.comp hi.finiteMap.integralMap, y, by rw [comp_app, e]; rfl, hy⟩

end Seed
end OAI.NumberTheory.Langlands.AG
