module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Relay
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.IntegralChart

/-!
# Finding a map of a cube to a proper model
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open Riemann CategoryTheory NumberTheory.Langlands.AG Space

variable {R Ω : Type} [CommRing R] [Field Ω] {x : R →+* Ω}

/-- To bundle over the integers. -/
abbrev ih {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) :=
  CommAlgCat.ofHom φ.toIntAlgHom


lemma fg_image {A : Type} [CommRing A] {u : R →+* A} (fin : u.FiniteType)
    (f : A →+* Ω) (e : f.comp u = x) :
    FG x.range f.range := by
  let := u.toAlgebra
  have fin : Algebra.FiniteType R A := fin
  obtain ⟨s,h⟩ := fin.out
  refine ⟨f '' s, s.finite_toSet.image _, le_antisymm (adj_le ?_ ?_) ?_⟩
  · rintro _ ⟨r,rfl⟩; exact ⟨u r,DFunLike.congr_fun e r⟩
  · rintro _ ⟨a,_,rfl⟩; exact ⟨_,rfl⟩
  · rintro _ ⟨a,rfl⟩
    have m : a ∈ Algebra.adjoin R (s : Set A) := h.symm ▸ trivial
    induction m using Algebra.adjoin_induction with
    | mem a ha => exact adj_gens ⟨a,ha,rfl⟩
    | algebraMap r => exact adj_base ⟨r,(DFunLike.congr_fun e r).symm⟩
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b

def algZ {A B : CommAlgCat.{0} ℤ} (f : A →+* B) : A ⟶ B :=
  CommAlgCat.ofHom ⟨f, DFunLike.congr_fun (show f.comp (algebraMap ℤ A) =
    algebraMap ℤ B from Subsingleton.elim _ _)⟩

lemma dominant {A B : CommAlgCat.{0} ℤ} (f : A ⟶ B)
    (h : Function.Injective f.hom) :
    DenseRange (ptMap (Spec.map f)) := by
  have p : DenseRange (primeMap f) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.injective_iff_ker_eq_bot f.hom.toRingHom).mp h]
    exact bot_le
  have eq : ptMap (Spec.map f) ∘ (ptSpec B).symm = (ptSpec A).symm ∘ primeMap f := by
    ext x
    apply (ptSpec A).injective
    simp [ptSpec_ptMap]
  apply DenseRange.of_comp (g := (ptSpec B).symm)
  rw [eq]
  exact (ptSpec A).symm.surjective.denseRange.comp p (ptSpec A).symm.continuous

variable [Concrete] (Y : Model x)

lemma model_scheme : IsScheme Y.U :=
  Relative.here (Concrete.proper Y.chart).finiteType.locallyFiniteType.representable

lemma unique (D : Patch x.range) (a b : Hit x Y D) :
    a.f = b.f :=
  (Concrete.proper Y.chart).separated.ext_dense (reduced_spec _)
    (a.over.trans b.over.symm) (pt D)
    (dominant _ Subtype.val_injective) (a.under.trans b.under.symm)

/-- Value the generic point in V, then descend it to a finitely generated patch. -/
lemma hear (V : ValuationSubring Ω) (m : x.range ≤ V.toSubring) :
    ∃ D : Patch x.range, D.val ≤ V.toSubring ∧ FG x.range D.val ∧
      Nonempty (Hit x Y D) := by
  have p := Concrete.proper Y.chart
  have ft := p.finiteType.locallyFiniteType
  have := model_scheme Y
  let d := ih (coeff x ⟨V.toSubring,m⟩)
  obtain ⟨z,hz,ez⟩ := ValuativeExistence.exists_lift (p.universallyClosed.valuativeExistence
    ft.representable) (V := CommAlgCat.of ℤ V)
    (Y.t.app (𝟙 _)) d (congrArg (·.app (𝟙 _)) Y.w)
  obtain ⟨c,g,eg⟩ := (Chart.joint z).localRing
  rw [Y.U.map_id] at eg
  change Y.U.map g c.x = z at eg
  let f := V.toSubring.subtype.comp g.hom.toRingHom
  let u : CommAlgCat.of ℤ R ⟶ _ := Y.u.app c.x
  have e : f.comp u.hom.toRingHom = x :=
    congrArg (fun v ↦ V.toSubring.subtype.comp (CommAlgCat.Hom.hom v).toRingHom)
      (((Y.u.naturality g c.x).symm.trans (congrArg Y.u.app eg)).trans ez)
  have fg := fg_image (Relative.here ft.charts c.x c.isChart) f e
  let D : Patch x.range := ⟨_,fg.base⟩
  let a : c.A ⟶ CommAlgCat.of ℤ D.val := algZ f.rangeRestrict
  refine ⟨D,?_,fg,⟨Spec.map a ≫ c.ι,?_,?_⟩⟩
  · rintro _ ⟨a,rfl⟩; exact (g.hom a).property
  · unfold Chart.ι
    rw [Category.assoc,ofPoint_comp]
    have e' : f.rangeRestrict.comp u.hom.toRingHom = coeff x D :=
      RingHom.ext fun r ↦ Subtype.ext (DFunLike.congr_fun e r)
    exact congrArg sp e'
  · erw [← ofPoint_app_id Y.t,← hz,← eg,ofPoint_map,ofPoint_map]
    rfl

lemma finds : ∃ s, Nonempty (Listens x Y s) := by
  let P (D : Subring Ω) := ∀ h, Nonempty (Hit x Y ⟨D,h⟩)
  have : ∀ᶠ s : Cut Ω in Filter.atTop, ∀ D ≥ x.range, Faces D s → P D :=
    orient_test x.range P fun V m ↦ by
      obtain ⟨D,d,g,⟨a⟩⟩ := hear Y V m
      exact ⟨_,d,g,fun _ e _ ↦ ⟨a.raise e⟩⟩
  classical
  obtain ⟨s,f⟩ := this.exists
  exact ⟨s, ⟨fun w ↦ (f _ (tile _ w).property (tile_faces _ w) _).some⟩⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

