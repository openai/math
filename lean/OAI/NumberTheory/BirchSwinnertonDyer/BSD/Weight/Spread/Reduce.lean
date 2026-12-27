module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Line.Line
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension

/-!
# Local reduction on a smooth scheme

For a property of smooth schemes closed under open Mayer–Vietoris,
reduce positive relative dimension to a total space of a smooth
family of relative dimension one less over the affine line.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate

namespace BSD.Weight.Spread

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

variable {A C : Type} [CommRing A] [CommRing C]

section Restrict

variable {X : QP A} (a : A →+* C) (ha : a.Smooth)

private def sectionSpec : QP.trivial C ⟶ (QP.spec a ha).bc a :=
  ⟨⟨fun s _ => ⟨s,rfl⟩, fun _ h _ => Subtype.ext h.symm⟩⟩

private theorem asTotal {n : ℕ} (f : X ⟶ QP.spec a ha)
    (hf : SmoothOfRelativeDimension n f.hom.scheme.left) :
    ∃ Y : QP C, Y.Dim n ∧ Nonempty (Y.restrict a ha ≅ X) := by
  let b := sectionSpec a ha
  have hf' := f.prop_bc _ hf a
  have hs : QP.FiberSmooth (f.bc a) b := QP.fiberSmooth _ _ (SmoothOfRelativeDimension.smooth n _)
  let Y := QP.fiberProd _ _ hs
  have hsq := QP.fiberSquare hs
  let p := QP.fiberFst hs
  refine ⟨Y, ?_, ?_⟩
  · exact (QP.prop_toTrivial _ _).mp (hsq.prop _ hf')
  refine ⟨QP.isoMk (Sch.isoOfBijective (Y.restrictLift a ha p).hom ?_)⟩
  intro S _ s
  let k := (Y.restrictLift a ha p).hom
  change Function.Bijective (k.app s)
  have e (i : C →+* S) (y : Y.space.pt i) :
      k.app (i.comp a) ⟨⟨i,rfl⟩,y⟩ = p.hom.app _ y :=
    Y.space.restrictLift_app _ _ _ _
  have e' (z : (Y.restrict a ha).space.pt s) : f.hom.app s (k.app s z) = z.1 := by
    rcases z with ⟨⟨i,rfl⟩,y⟩
    rw [e]
    exact congr($(hsq.w).app i y)
  constructor
  · rintro ⟨i,y⟩ ⟨j,z⟩ h
    have hij : i = j :=
      (e' ⟨i,y⟩).symm.trans ((congrArg _ h).trans (e' ⟨j,z⟩))
    subst j
    rcases i with ⟨i,rfl⟩
    rw [e,e] at h
    exact congrArg _ (hsq.ext h rfl)
  · intro x
    obtain ⟨⟨i,rfl⟩,hi⟩ : ∃ p, p = f.hom.app s x := ⟨_,rfl⟩
    obtain ⟨y,hy,-⟩ := hsq.lift (f := i) x () hi.symm
    exact ⟨⟨⟨i,rfl⟩,y⟩,(e _ _).trans hy⟩

end Restrict

private def split (A : Type) [CommRing A] (n : ℕ) :
    QP.affine A (Fin (n+1)) ≅ (QP.affine A Unit).prod (QP.affine A (Fin n)) :=
  QP.isoMk (Sch.isoOfBijective
    ⟨fun _ x => (fun _ => x 0, fun i => x i.succ), fun _ _ _ => rfl⟩
    (by
      intro B _ b
      constructor
      · intro x y h
        refine funext (Fin.cases ?_ (fun i => ?_))
        · exact congrFun (congrArg Prod.fst h) ()
        · exact congrFun (congrArg Prod.snd h) i
      · rintro ⟨x,y⟩
        exact ⟨Fin.cons (x ()) y,Prod.ext (funext fun _ => by rfl)
          (funext fun i => Fin.cons_succ (α := fun _ => B) (x ()) y i)⟩))

private theorem total_of_etale {X : QP A} {n : ℕ} (e : X ⟶ QP.affine A (Fin (n+1)))
    (he : Etale e.hom.scheme.left) :
    ∃ Y : QP (Polynomial A), Y.Dim n ∧ Nonempty (Line.total Y ≅ X) := by
  let f : X ⟶ Line.base A :=
    e ≫ (split A n).hom ≫ QP.prodFst _ _ ≫ (Line.iso A).inv
  apply asTotal _ _ f
  have : SmoothOfRelativeDimension n
      (QP.prodFst (QP.affine A Unit) (QP.affine A (Fin n))).hom.scheme.left :=
    QP.prop_prodFst _ (by simpa using QP.affine_dim A (Fin n))
  simp only [f, QP.comp_hom, Sch.scheme_comp, Over.comp_left]
  nth_rw 1 [show n = 0 + (0 + (n+0)) by simp]
  infer_instance

/-- A property on smooth schemes with open Mayer–Vietoris. -/
@[expose] def Patchable (P : QP A → Prop) : Prop :=
  ∀ {X Y Z W : QP A} {i : Y ⟶ X} {j : Z ⟶ X} {a : W ⟶ Y} {b : W ⟶ Z},
    QP.PB a b i j → IsOpenImmersion i.hom.scheme.left → IsOpenImmersion j.hom.scheme.left →
    (∀ {F : Type} [Field F] (s : A →+* F) (x : X.space.pt s),
      x ∈ Set.range (i.hom.app s) ∨ x ∈ Set.range (j.hom.app s)) →
    P Y → P Z → P W → P X

private theorem opens {Y : QP A} [IsNoetherianRing A] (s : Set Y.space.scheme.left) (hs : IsOpen s) :
    ∃ (Z : QP A) (i : Z ⟶ Y), IsOpenImmersion i.hom.scheme.left ∧ Set.range i.hom.scheme.left = s := by
  let V := Sch.OpenSub.ofOpens ⟨s,hs⟩
  refine ⟨_,Y.incl V inferInstance,inferInstance,?_⟩
  rw [(QP.realizes_incl ..).range_scheme, Sch.OpenSub.opens_ofOpens]
  rfl

private theorem factors {X Y Z : QP A} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsOpenImmersion i.hom.scheme.left] [IsOpenImmersion j.hom.scheme.left]
    (h : Set.range i.hom.scheme.left ⊆ Set.range j.hom.scheme.left) :
    ∃ f : Y ⟶ Z, IsOpenImmersion f.hom.scheme.left := by
  have hi {S : Type} [CommRing S] {s : A →+* S} (y : Y.space.pt s) :
      j.openRange.contains (i.hom.app _ y) := by
    rw [← j.realizes.range, Sch.NatHom.range_app_of_open, Sch.probe_app]
    rintro _ ⟨x,rfl⟩
    exact h ⟨_,rfl⟩
  let f := j.realizes.lift i hi
  have : IsOpenImmersion (f.hom.scheme.left ≫ j.hom.scheme.left) := by
    rw [← Over.comp_left, ← Sch.scheme_comp, ← QP.comp_hom, j.realizes.lift_comp]
    infer_instance
  exact ⟨f,IsOpenImmersion.of_comp _ j.hom.scheme.left⟩

private def Good (P : QP A → Prop) (X : QP A) (s : Set X.space.scheme.left) : Prop :=
  ∀ {Y : QP A} (f : Y ⟶ X), IsOpenImmersion f.hom.scheme.left →
    Set.range f.hom.scheme.left ⊆ s → P Y

private theorem Good.union [IsNoetherianRing A] {P : QP A → Prop} (hp : Patchable P)
    {X : QP A} {s t} (hs : IsOpen s) (ht : IsOpen t)
    (gs : Good P X s) (gt : Good P X t) : Good P X (s ∪ t) := by
  intro Y f hf h
  obtain ⟨Z,i,hi,hri⟩ := opens (Y := Y) _ (hs.preimage f.hom.scheme.left.continuous)
  obtain ⟨W,j,hj,hrj⟩ := opens (Y := Y) _ (ht.preimage f.hom.scheme.left.continuous)
  have pb := QP.fiberSquare (QP.fiberSmooth i j inferInstance)
  have := pb.prop _ hi
  refine hp pb hi hj ?_ (gs (i ≫ f) ?_ ?_) (gt (j ≫ f) ?_ ?_)
    (gt (QP.fiberSnd _ ≫ j ≫ f) ?_ ?_)
  · intro F _ a x
    rw [Sch.NatHom.range_app_local, Sch.NatHom.range_app_local]
    change _ ∈ Set.range _ ∨ _ ∈ Set.range _
    rw [hri, hrj]
    exact h (Set.mem_range_self _)
  all_goals simp only [QP.comp_hom, Sch.scheme_comp, Over.comp_left]
  all_goals try infer_instance
  · rintro _ ⟨x,rfl⟩
    exact hri.le (Set.mem_range_self x)
  · rintro _ ⟨x,rfl⟩
    exact hrj.le (Set.mem_range_self x)
  · rintro _ ⟨x,rfl⟩
    exact hrj.le (Set.mem_range_self _)

theorem reduce [IsNoetherianRing A] {P : QP A → Prop} (hp : Patchable P)
    (he : ∀ {X Y : QP A}, (X ≅ Y) → P X → P Y)
    {n : ℕ} (ht : ∀ Y : QP (Polynomial A), Y.Dim n → P (Line.total Y))
    (X : QP A) (hx : X.Dim (n+1)) : P X := by
  have step {Y : QP A} (e : Y ⟶ QP.affine A (Fin (n+1))) (het : Etale e.hom.scheme.left) :
      P Y := by
    obtain ⟨Z,hz,⟨i⟩⟩ := total_of_etale e het
    exact he i (ht _ hz)
  suffices ∃ s, Set.univ ⊆ s ∧ IsOpen s ∧ Good P X s by
    obtain ⟨s,hu,_,h⟩ := this
    exact h (𝟙 X) (by infer_instance) (fun _ _ => hu trivial)
  apply isCompact_univ.induction_on (p := fun u => ∃ s, u ⊆ s ∧ IsOpen s ∧ Good P X s)
  · refine ⟨∅, le_rfl, isOpen_empty, fun {Y} f _ h => ?_⟩
    have : IsEmpty Y.space.scheme.left := ⟨fun y => h (Set.mem_range_self y)⟩
    let e : Y ⟶ QP.affine A (Fin (n+1)) :=
      ⟨⟨fun _ _ _ => 0, fun i _ _ => funext fun _ => (map_zero i).symm⟩⟩
    exact step e (by infer_instance)
  · rintro _ _ h ⟨s,hs,hg⟩
    exact ⟨s,h.trans hs,hg⟩
  · rintro _ _ ⟨s,hus,hs,gs⟩ ⟨t,hut,ht,gt⟩
    exact ⟨_,Set.union_subset_union hus hut,hs.union ht,Good.union hp hs ht gs gt⟩
  · intro p _
    obtain ⟨_,_,_,x,rfl⟩ := Sch.exists_support_field p
    obtain ⟨c,m,v,hc,het⟩ := X.space.exists_etale_chart x
    have hm : n+1 = m := by
      simpa using (hx.rank x).symm.trans (c.finrank_tangent hc v het)
    subst m
    rw [nhdsWithin_univ]
    refine ⟨_, c.opens.isOpen.mem_nhds ((c.contains_iff x).mp hc), _, le_rfl,
      c.opens.isOpen, ?_⟩
    intro Y f hf h
    obtain ⟨g,hg⟩ := factors f (X.chartι c) (h.trans c.range_hom.ge)
    let e : X.chart c ⟶ QP.affine A (Fin (n+1)) := ⟨c.toAffine v⟩
    have : Etale e.hom.scheme.left := het
    apply step (g ≫ e)
    rw [QP.comp_hom, Sch.scheme_comp, Over.comp_left]
    infer_instance

end BSD.Weight.Spread

end OAI.NumberTheory.BirchSwinnertonDyer
