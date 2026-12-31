module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import OAI.NumberTheory.Langlands.AG.WP.Pivot.Split
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Module-split extensions of affine rings. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {R A B C : CommAlgCat.{0} k}

@[expose] def Summand (φ : A ⟶ B) : Prop :=
  ∃ f : B →+ A, (∀ a, f (φ a) = a) ∧ ∀ a b, f (φ a * b) = a * f b

namespace Summand
variable {φ : A ⟶ B}

lemma injective (h : Summand φ) : Function.Injective φ :=
  let ⟨_,e,_⟩ := h; Function.LeftInverse.injective e

lemma linear (h : Summand φ) (g : R ⟶ A) :
    letI := g.hom.toRingHom.toAlgebra
    letI := (g ≫ φ).hom.toRingHom.toAlgebra
    ∃ (i : A →ₗ[R] B) (f : B →ₗ[R] A), f.comp i = LinearMap.id := by
  obtain ⟨f,hf,l⟩ := h
  let := g.hom.toRingHom.toAlgebra
  let := (g ≫ φ).hom.toRingHom.toAlgebra
  refine ⟨⟨φ.hom.toAddMonoidHom, fun r a => map_mul φ.hom (g r) a⟩,
    ⟨f, fun r b => l (g r) b⟩, LinearMap.ext hf⟩


lemma flat (h : Summand φ) (g : R ⟶ A)
    (hf : (g ≫ φ).hom.toRingHom.Flat) : g.hom.toRingHom.Flat := by
  let := g.hom.toRingHom.toAlgebra
  let := (g ≫ φ).hom.toRingHom.toAlgebra
  change Module.Flat R B at hf
  obtain ⟨i,f,e⟩ := h.linear g
  exact Module.Flat.of_retract i f e

lemma fp (h : Summand φ) (g : R ⟶ A)
    (hf : (g ≫ φ).hom.toRingHom.Finite)
    (hp : (g ≫ φ).hom.toRingHom.FinitePresentation) :
    g.hom.toRingHom.FinitePresentation := by
  let := g.hom.toRingHom.toAlgebra
  let := (g ≫ φ).hom.toRingHom.toAlgebra
  change Module.Finite R B at hf
  change Algebra.FinitePresentation R B at hp
  have : Module.FinitePresentation R B :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.FinitePresentation R A := by
    obtain ⟨i,f,e⟩ := h.linear g
    have ef a : f (i a) = a := DFunLike.congr_fun e a
    refine Module.finitePresentation_of_surjective f (fun a => ⟨_,ef a⟩) ?_
    have eq : (LinearMap.id - i.comp f).range = f.ker := by
      ext b
      constructor
      · rintro ⟨a,rfl⟩; simp [ef]
      · intro h
        exact ⟨b,by simp [show f b = 0 from h]⟩
    rw [← eq, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  change Algebra.FinitePresentation R A
  infer_instance


open scoped TensorProduct
lemma extend (h : Summand φ) (g : A ⟶ C) :
    ∃ (D : CommAlgCat.{0} k) (u : B ⟶ D) (v : C ⟶ D), Function.Injective v ∧
      φ ≫ u = g ≫ v := by
  let := φ.hom.toRingHom.toAlgebra
  let := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x =>
    (φ.hom.commutes x).symm)
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x =>
    (g.hom.commutes x).symm)
  let u := CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight :
    B →ₐ[A] C ⊗[A] B).restrictScalars k)
  let v := CommAlgCat.ofHom ((Algebra.TensorProduct.includeLeft :
    C →ₐ[A] C ⊗[A] B).restrictScalars k)
  refine ⟨_,u,v,?_,?_⟩
  · obtain ⟨f,e,l⟩ := h
    let f' : B →ₗ[A] A := ⟨f,l⟩
    refine Function.LeftInverse.injective (g := fun t : C ⊗[A] B =>
      TensorProduct.rid A C (f'.lTensor C t)) (fun c => ?_)
    change f 1 • c = c
    rw [show f 1 = 1 from by simpa using e 1, one_smul]
  · ext a
    change (1 : C) ⊗ₜ[A] φ a = g a ⊗ₜ[A] (1 : B)
    rw [← mul_one (φ a), ← mul_one (g a)]
    change (1 : C) ⊗ₜ[A] (a • (1 : B)) = (a • (1 : C)) ⊗ₜ[A] (1 : B)
    rw [TensorProduct.tmul_smul,TensorProduct.smul_tmul']


lemma factor {g : A ⟶ B}
    (h : ∃ f : B →+ B, (∀ b, f b ∈ g.hom.range) ∧
      (∀ a, f (g a) = g a) ∧ ∀ a b, f (g a * b) = g a * f b) :
    ∃ (C : CommAlgCat.{0} k) (q : A ⟶ C) (i : C ⟶ B), Function.Surjective q ∧
      Summand i ∧ g = q ≫ i := by
  obtain ⟨f,hf,e,l⟩ := h
  refine ⟨_, CommAlgCat.ofHom g.hom.rangeRestrict, CommAlgCat.ofHom g.hom.range.val,
    AlgHom.rangeRestrict_surjective _, ?_,rfl⟩
  refine ⟨⟨⟨fun b => ⟨f b,hf b⟩,Subtype.ext (map_zero f)⟩, fun _ _ => Subtype.ext (map_add f _ _)⟩,
    ?_,?_⟩
  · rintro ⟨_,a,rfl⟩; exact Subtype.ext (e a)
  · rintro ⟨_,a,rfl⟩ b; exact Subtype.ext (l a b)

end Summand
end OAI.NumberTheory.Langlands.AG


end

/-!
# Structure of WP charts

A chart over Spec R is precisely Spec of the image in its normalized
slice ring of the ambient row functions. Inclusion is module-split.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.WP.Pivot
open QC Space

variable {k : Type} [CommRing k] {X : Space k} {A B C : CommAlgCat.{0} k}
    {I : Type} [Finite I] (w : Weights I) {E : I → QC X}

variable (d : Pivot E)

abbrev W := Row.openOf (d.form w)

lemma mem_iff_W (p : space w E A) : (d.chart w).mem p ↔ (d.W w).mem p.val :=
  (Sec.away_mem_iff (d.sec w) (line w E).isLine.isBundle p).trans
    (Sec.away_mem_iff (Row.sectionOf (d.form w)) (ProjB.O1 _).isLine.isBundle p.val).symm

def inc : (d.chart w).space ⟶ (d.W w).space where
  app z := ⟨z.val.val,(d.mem_iff_W w z.val).mp z.property⟩
  naturality _ _ := rfl

lemma pb : IsPullback (d.chart w).ι (d.inc w) (embed w E) (d.W w).ι := by
  refine isPullback_of_app rfl (fun _ _ _ h _ => Subtype.ext h) ?_
  rintro A p ⟨q,hq⟩ h
  change p.val = q at h
  subst q
  exact ⟨⟨p,(d.mem_iff_W w p).mpr hq⟩,rfl,rfl⟩

lemma inj : Function.Injective ((d.inc w).app (A := A)) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : (d.W w).space A => z.val) h))

lemma comp_inc : d.cover w ≫ d.inc w = (d.cut w).map := rfl

/-- A row point lifting along a split inclusion is on the chart. -/
lemma of_split (y : (d.W w).space C) (i : C ⟶ B) (hi : Summand i)
    (z : d.slice.space B) (e : (d.W w).space.map i y = (d.cut w).map.app z) :
    ∃ t, (d.inc w).app t = y := by
  have hy : (locus w E).mem y.val := by
    intro U _ g
    obtain ⟨D,u,v,hv,hh⟩ := hi.extend g
    refine ⟨D,v,hv,?_⟩
    rw [← map_comp,← hh]
    have he : (d.W w).space.map (i ≫ u) y =
        (d.cut w).map.app (d.slice.space.map u z) := by
      rw [map_comp,e]
      exact ((d.cut w).map.naturality u z).symm
    let z' := d.slice.space.map u z
    have ht : (Ambient w E).map (i ≫ u) y.val =
        (z'.val.2.pt (d.slice_le w z'.property)).val :=
      congrArg Subtype.val he
    rw [ht]
    exact ⟨_, d.slice_le w z'.property,rfl⟩
  let p : space w E C := ⟨_,hy⟩
  exact ⟨⟨p,(d.mem_iff_W w p).mpr y.property⟩,rfl⟩


/-- The universal row surjects onto functions on the chart, and chart
points satisfy the equations imposed on the row by the slice. -/
lemma chart_uni (p : (d.W w).space A) (hp : Uni p)
    (z : d.slice.space B) (hz : Uni z)
    (q : A ⟶ C) (i : C ⟶ B) (hq : Function.Surjective q) (hi : Summand i)
    (e : (d.W w).space.map (q ≫ i) p = (d.cut w).map.app z) :
    ∃ t, Uni t ∧ (d.inc w).app t = (d.W w).space.map q p ∧
      (d.chart w).space.map i t = (d.cover w).app z := by
  obtain ⟨t,et⟩ := d.of_split w _ i hi z ((map_comp ..).symm.trans e)
  have he {D} (g : C ⟶ D) :
      (d.inc w).app ((d.chart w).space.map g t) = (d.W w).space.map (q ≫ g) p := by
    rw [Space.Hom.naturality,et,map_comp]
  refine ⟨t,(Space.isIso_iff_bijective _).mpr (fun D => ?_),et,d.inj w ((he i).trans e)⟩
  change Function.Bijective (fun g : C ⟶ D => (d.chart w).space.map g t)
  constructor
  · intro g g' h
    have eq : q ≫ g = q ≫ g' :=
      hp.bij.1 ((he g).symm.trans ((congrArg (d.inc w).app h).trans (he g')))
    ext a
    obtain ⟨b,rfl⟩ := hq a
    exact congrArg (fun f : A ⟶ D => f b) eq
  intro y
  obtain ⟨ψ,hψ⟩ := hp.bij.2 ((d.inc w).app y)
  dsimp only at hψ
  have hk : RingHom.ker q.hom ≤ RingHom.ker ψ.hom := by
    intro a ha
    refine d.test_eq w y (ψ a) 0 (fun F φ z' h => ?_)
    obtain ⟨u,hu⟩ := hz.bij.2 z'
    have eq : ψ ≫ φ = (q ≫ i) ≫ u := by
      apply hp.bij.1
      dsimp only
      erw [map_comp,hψ,← Space.Hom.naturality,h,map_comp,e,← Space.Hom.naturality]
      exact congrArg (d.cut w).map.app hu.symm
    change q a = 0 at ha
    rw [map_zero, show φ (ψ a) = u (i (q a)) from
      congrArg (fun f : A ⟶ F => f a) eq, ha,map_zero,map_zero]
  let g := CommAlgCat.ofHom (q.hom.liftOfSurjective hq ψ.hom hk)
  have eq : q ≫ g = ψ := CommAlgCat.hom_ext (AlgHom.liftOfSurjective_comp ..)
  exact ⟨g,d.inj w ((he g).trans (eq.symm ▸ hψ))⟩

structure Laws : Prop where
  closed : ClosedImm (d.inc w)
  lfp : LocallyFinitePresentation (d.inc w)
  flat : Flat ((d.chart w).ι ≫ π w E)
  finite : FiniteMap (d.cover w)
  split : ∃ (B C : CommAlgCat.{0} k) (z : d.slice.space B) (t : (d.chart w).space C) (i : C ⟶ B),
    Uni z ∧ Uni t ∧ Summand i ∧ (d.chart w).space.map i t = (d.cover w).app z

lemma laws [Grass.API] [AmpleAPI] {R : CommAlgCat.{0} k} {E : I → QC (Spec R)}
    (d : Pivot E) (h : ∀ i, (E i).IsBundle) : d.Laws w := by
  obtain ⟨B,z,hz⟩ := uni_exists ((d.slice_affine h).isAffine (.spec _))
  obtain ⟨A,p,hp⟩ := uni_exists ((Cut.row_affine (s := d.form w) h).isAffine (.spec _))
  obtain ⟨φ,e⟩ := hp.bij.2 ((d.cut w).map.app z)
  obtain ⟨C,q,i,hq,hi,rfl⟩ := Summand.factor (d.reynolds (w := w) e hp hz)
  obtain ⟨t,ht,et,eit⟩ := d.chart_uni w p hp z hz q i hq hi e
  unfold Uni at hp hz ht
  have einc : d.inc w = inv (ofPoint t) ≫ Spec.map q ≫ ofPoint p := by
    rw [IsIso.eq_inv_comp,ofPoint_comp,et,ofPoint_map]
  have cl : ClosedImm (d.inc w) := by
    rw [einc]
    exact (ClosedImm.of_isIso _).comp (((closedImm_spec q).mpr hq).comp (.of_isIso _))
  have emap : Spec.map (q ≫ i) = ofPoint z ≫ (d.cut w).map ≫ inv (ofPoint p) := by
    erw [← Category.assoc,IsIso.eq_comp_inv,← ofPoint_map,ofPoint_comp]
    exact congrArg ofPoint e
  have fi := (d.cut w).finite h
  refine ⟨cl, ?_, ?_, FiniteMap.of_comp fi cl.affine.separated, _, _, _, _, _, hz,ht,hi,eit⟩
  · have b : LocallyFinitePresentation (d.cut w).map :=
      LocallyFinitePresentation.of_comp
        (g := (d.W w).ι ≫ Grass.π _ _)
        (d.slice_smooth h).locallyFinitePresentation
        (Row.smooth _ (bundle_forms w h)).locallyFinitePresentation.locallyFiniteType
    have b' : LocallyFinitePresentation (Spec.map q) := by
      refine locally_spec.mpr (hi.fp q ((finiteMap_spec _).mp ?_) ?_)
      · rw [emap]
        exact (FiniteMap.of_isIso _).comp (fi.comp (.of_isIso _))
      · suffices h : LocallyFinitePresentation (Spec.map (q ≫ i)) from locally_spec.mp h
        rw [emap]
        exact ((OpenImm.of_isIso _).locally _).comp (b.comp ((OpenImm.of_isIso _).locally _))
    rw [einc]
    exact ((OpenImm.of_isIso _).locally _).comp (b'.comp ((OpenImm.of_isIso _).locally _))
  · let g : R ⟶ C := t.val.val.base
    have ebase : (d.chart w).ι ≫ π w E = inv (ofPoint t) ≫ Spec.map g := by
      rw [IsIso.eq_inv_comp,ofPoint_comp]; rfl
    have eg : g ≫ i = z.val.1 := congrArg (·.val.val.base) eit
    have b : Flat (Spec.map (g ≫ i)) := by
      rw [eg]
      have ez : Spec.map (show R ⟶ B from z.val.1) = ofPoint z ≫ d.slice.ι ≫ coneProj E := by
        rw [ofPoint_comp]; rfl
      erw [ez]
      exact ((OpenImm.of_isIso _).locally _).comp (d.slice_smooth h).flat
    have b' : Flat (Spec.map g) := locally_spec.mpr (hi.flat g (locally_spec.mp b))
    rw [ebase]
    exact ((OpenImm.of_isIso _).locally _).comp b'

end OAI.NumberTheory.Langlands.AG.WP.Pivot
