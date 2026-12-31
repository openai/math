module

public import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic
public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Lifting through an integral birational morphism

Only integrality and an iso locus are needed.
-/

public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {f : X ⟶ Y} {g : Z ⟶ Y}

/-- Relative fpqc descent of a lift given as the only compatible possibility
for local rules. -/
lemma RelFpqc.exists_rule (h : RelFpqc f)
    (R : ∀ {A}, Z A → X A → Prop)
    (comm : ∀ ⦃A⦄ ⦃z : Z A⦄ ⦃x⦄, R z x → f.app x = g.app z)
    (nat : ∀ ⦃A B⦄ (φ : A ⟶ B) ⦃z x⦄, R z x → R (Z.map φ z) (X.map φ x))
    (uniq : ∀ ⦃A⦄ ⦃z : Z A⦄ ⦃x x'⦄, R z x → R z x' → x = x')
    (loc : ∀ ⦃A⦄ (z : Z A), FLocal A fun φ => ∃ x, R (Z.map φ z) x) :
    ∃ a, a ≫ f = g ∧ ∀ ⦃A⦄ ⦃z : Z A⦄ ⦃x⦄, R z x → a.app z = x := by
  have hex {A} (z : Z A) : ∃ x, f.app x = g.app z ∧
      ∀ ⦃B⦄ (φ : A ⟶ B) ⦃x'⦄, R (Z.map φ z) x' → X.map φ x = x' := by
    let P := pb f (ofPoint (g.app z))
    have : FpqcSheaf P := h.test _
    let make ⦃B⦄ (φ : A ⟶ B) (x : X B) (hx : R (Z.map φ z) x) : P B :=
      ⟨(x, φ), (comm hx).trans (g.naturality _ _)⟩
    obtain ⟨⟨⟨x, a⟩, e⟩, hw⟩ := FpqcSheaf.exists_point (X := P) (A := A)
      (fun φ t => t.val.2 = φ ∧ R (Z.map φ z) t.val.1)
      (by
        rintro B C ψ φ t ⟨rfl, ht⟩
        refine ⟨rfl, ?_⟩
        erw [Z.map_comp]
        exact nat ψ ht)
      (by
        rintro B φ t t' ⟨he, ht⟩ ⟨he', ht'⟩
        exact Subtype.ext (Prod.ext (uniq ht ht') (he.trans he'.symm)))
      ((loc z).mono (by rintro B φ ⟨x, hx⟩; exact ⟨make φ x hx, rfl, hx⟩))
    obtain rfl : a = 𝟙 A := FpqcSheaf.eq (X := Spec A) ((loc z).mono (by
      rintro B φ ⟨t, ht⟩
      exact congrArg (·.val.2) (hw φ (make φ t ht) ⟨rfl, ht⟩)))
    exact ⟨x, e.trans (Y.map_id _), fun _ φ t ht =>
      congrArg (·.val.1) (hw φ (make φ t ht) ⟨rfl, ht⟩)⟩
  choose a ae aw using @hex
  have anat {A B} (φ : A ⟶ B) (z : Z A) : a (Z.map φ z) = X.map φ (a z) := by
    refine h.eq (by rw [ae, f.naturality, g.naturality, ae]) ((loc (Z.map φ z)).mono ?_)
    rintro C ψ ⟨x, hx⟩
    rw [aw _ ψ hx, ← X.map_comp]
    exact (aw z _ (by rwa [Z.map_comp])).symm
  refine ⟨⟨a, anat⟩, hom_ext @ae, ?_⟩
  intro A z x hx
  exact (X.map_id _).symm.trans (aw z (𝟙 A) (by rwa [Z.map_id]))

lemma RelFpqc.exists_desc (h : RelFpqc f)
    {ι : Type*} {U : ι → Space k} {p : ∀ i, U i ⟶ Z} (hp : FpqcJoint p)
    (t : ∀ i, U i ⟶ X) (e : ∀ i, t i ≫ f = p i ≫ g)
    (hc : ∀ i j, pb.fst (p i) (p j) ≫ t i = pb.snd (p i) (p j) ≫ t j) :
    ∃ a, a ≫ f = g ∧ ∀ i, p i ≫ a = t i := by
  refine Exists.imp ?_ (h.exists_rule (g := g)
    (fun z x => ∃ i u, (p i).app u = z ∧ (t i).app u = x) ?_ ?_ ?_ ?_)
  · exact fun a ha => ⟨ha.1, fun i => hom_ext fun _ u => ha.2 ⟨i, u, rfl, rfl⟩⟩
  · rintro A _ _ ⟨i, u, rfl, rfl⟩
    exact congrArg (·.app u) (e i)
  · rintro A B φ _ _ ⟨i, u, rfl, rfl⟩
    exact ⟨i, _, (p i).naturality φ u, (t i).naturality φ u⟩
  · rintro A _ _ _ ⟨i, u, rfl, rfl⟩ ⟨j, v, hv, rfl⟩
    exact congrArg (·.app ⟨(u, v), hv.symm⟩) (hc i j)
  · intro A z
    exact (hp z).mono (by rintro _ _ ⟨i, u, hu⟩; exact ⟨_, i, u, hu, rfl⟩)


variable {s : Set Y.Pt}

/-- Uniqueness of lifts that agree over a dense set. -/
lemma IsoAbove.lift_unique (h : IsoAbove f s) (hf : Separated f)
    (hz : Reduced Z) (hd : Dense (ptMap g ⁻¹' s)) {i j}
    (hi : i ≫ f = g) (hj : j ≫ f = g) : i = j := by
  refine hf.ext_dense hz (hi.trans hj.symm) (Z.onSet (ptMap g ⁻¹' s)).ι ?_ ?_
  · rwa [DenseRange, range_ptMap_onSet]
  · apply Space.hom_ext
    rintro A ⟨z, hz⟩
    exact (h (g.app z) hz).unique (congrArg (·.app z) hi) (congrArg (·.app z) hj)

variable {A B : CommAlgCat.{0} k}

/-- Elementary affine case. -/
private lemma integral_retract [IsDomain A] [IsIntegrallyClosed A]
    {φ : A ⟶ B} (hφ : φ.hom.toRingHom.IsIntegral)
    {s : Set (Spec A).Pt} (h : IsoAbove (Spec.map φ) s)
    (hs : IsOpen s) (hd : Dense s) :
    ∃ ψ, φ ≫ ψ = 𝟙 A := by
  let K := FractionRing A
  let j : A ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom ..)
  have hi : Function.Injective j.hom := IsFractionRing.injective A K
  have hdj : DenseRange (point (X := Spec A) j) := by
    rw [show point (X := Spec A) j = (ptSpec A).symm ∘ primeMap j from
      funext fun p => (ptSpec A).injective ((ptSpec_point ..).trans
        ((ptSpec A).apply_symm_apply _).symm)]
    refine (ptSpec A).symm.surjective.denseRange.comp (f := primeMap j) ?_ (ptSpec A).symm.continuous
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    rw [(RingHom.ker_eq_bot_iff_eq_zero j.hom.toRingHom).mpr (fun _ hx => hi (hx.trans (map_zero _).symm))]
    exact bot_le
  have : Nonempty (Spec A).Pt := ⟨(ptSpec A).symm ⊥⟩
  obtain ⟨p, hp⟩ := hdj.exists_mem_open hs hd.nonempty
  have hall (q : PrimeSpectrum K) : point (X := Spec A) j q ∈ s := by
    rw [Subsingleton.elim q p]
    exact hp
  obtain ⟨t, ht, -⟩ := h j hall
  change B ⟶ _ at t
  change φ ≫ t = j at ht
  let := φ.hom.toRingHom.toAlgebra
  let g : B →ₐ[A] K := { t.hom with commutes' := fun a => congrArg (·.hom a) ht }
  have him (b : B) : t.hom b ∈ j.hom.range :=
    IsIntegrallyClosed.algebraMap_eq_of_integral
      ((show IsIntegral A b from hφ b).map g)
  let e := AlgEquiv.ofInjective _ hi
  let t' := t.hom.codRestrict _ him
  refine ⟨CommAlgCat.ofHom (e.symm.toAlgHom.comp t'), ?_⟩
  ext a
  change e.symm (t' (φ.hom a)) = a
  apply e.injective
  rw [e.apply_symm_apply]
  exact Subtype.ext (congrArg (·.hom a) ht)

lemma IntegralMap.exists_lift (hf : IntegralMap f)
    (h : IsoAbove f s) (hs : IsOpen s) (hz : NormalP Z) (hd : Dense (ptMap g ⁻¹' s)) :
    ∃! i, i ≫ f = g := by
  obtain ⟨D, p, _, _, he, hp⟩ := hz.cover
  have dense {U : Space k} {a : U ⟶ Z} (ha : Etale a) : Dense (ptMap (a ≫ g) ⁻¹' s) := by
    rw [show ptMap (a ≫ g) = ptMap g ∘ ptMap a from funext (ptMap_comp a g)]
    exact hd.preimage (ha.smooth.flat.isOpenMap ha.smooth.locallyFinitePresentation)
  have hex (i) : ∃ t, t ≫ f = p i ≫ g := by
    obtain ⟨B, φ, j, sq⟩ := hf.affine.exists_sq (p i ≫ g)
    obtain ⟨ψ, e⟩ := integral_retract (hf.ring sq) (h.base sq)
      (hs.preimage (continuous_ptMap _)) (dense (he i))
    exact ⟨Spec.map ψ ≫ j, by rw [Category.assoc, sq.w, ← Category.assoc, ← Spec.map_comp,
      e, Spec.map_id, Category.id_comp]⟩
  choose t ht using hex
  have hc (i j) : pb.fst (p i) (p j) ≫ t i = pb.snd (p i) (p j) ≫ t j := by
    have sq := pb.isPullback (p i) (p j)
    have he' := ((he j).base sq.flip).comp (he i)
    apply h.lift_unique hf.affine.separated (hz.etale he').reduced (dense he')
    · rw [Category.assoc, ht, Category.assoc]
    · rw [sq.w, Category.assoc, ht, Category.assoc]
  obtain ⟨a, ha, -⟩ := hf.affine.representable.relFpqc.exists_desc hp t ht hc
  exact ⟨a, ha, fun _ he => h.lift_unique hf.affine.separated hz.reduced hd he ha⟩

end OAI.NumberTheory.Langlands.AG
