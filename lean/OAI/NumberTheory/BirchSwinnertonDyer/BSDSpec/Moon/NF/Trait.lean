module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Local traits and completions

* Lift Frobenius to absolute Galois via a local field.
* Embed mathlib completion into `BSD` completion.
* Countable subfields of completion, for descent.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Moon.NF

open BSD AlgebraicGeometry CategoryTheory IsLocalRing
open scoped LocalNorm

variable {X : Scheme.{0}} {K F : Type} [Field K]
  [NontriviallyNormedField F] [LocalFld F] [Algebra K F]
  {η : Spec (.of K) ⟶ X}
  (y : Spec (.of (LocalInt F)) ⟶ X)
  (h : Spec.map (CommRingCat.ofHom (algebraMap (LocalInt F) F)) ≫ y =
    Spec.map (CommRingCat.ofHom (algebraMap K F)) ≫ η)
  (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

include h

lemma lift_geometric (σ : GalAbs F) (q : ℕ)
    (hσ : ∀ x : AlgebraicClosure F, ‖x‖ ≤ 1 → ‖σ x ^ q - x‖ < 1) :
    Lift η (y (closedPoint _)) q (GalAbs.restrict i σ) := by
  let j := LocalInt.map (algebraMap F (AlgebraicClosure F)) (norm_algebraMap' _)
  refine ⟨LocalInt (AlgebraicClosure F), AlgebraicClosure F,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom j) ≫ y, i.toRingHom,
    LocalInt.map σ.toAlgHom.toRingHom σ.norm_apply, σ.toAlgHom.toRingHom,
    ?_, ?_, fun x => (GalAbs.restrict_apply i σ x).symm, fun _ => rfl, ?_⟩
  · have ha : i.toRingHom.comp (algebraMap K _) =
        (algebraMap F (AlgebraicClosure F)).comp (algebraMap K F) :=
      RingHom.ext fun x => (i.commutes x).trans (IsScalarTower.algebraMap_apply _ F _ x)
    conv_rhs =>
      rw [ha, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ← h,
        ← Category.assoc, ← Spec.map_comp]
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  · exact congrArg y (comap_closedPoint j)
  · intro r
    rw [← map_pow, LocalInt.residue_eq]
    exact hσ r r.property

lemma lift_inertia {σ : GalAbs F} (hσ : σ ∈ localInertia F) :
    Lift η (y (closedPoint _)) 1 (GalAbs.restrict i σ) :=
  lift_geometric y h i σ _ (fun a ha => by rw [pow_one]; exact hσ a ha)

lemma lift_frob :
    Lift η (y (closedPoint _)) (Nat.card (LocalRes F))
      (GalAbs.restrict i (localFrob F)⁻¹) := by
  refine lift_geometric y h i _ _ ?_
  intro x hx
  have h' := localFrob_spec F ((localFrob F)⁻¹ x) ((GalAbs.norm_apply _ _).trans_le hx)
  rw [norm_sub_rev]
  simpa using h'

omit h

section Through

variable {k L E : Type} [Field k] [Field L] [Field E]
  [Algebra k L] [Algebra k E] [Algebra L E] [IsScalarTower k L E]

/-- Choose a prolongation to an intermediate field to give a commutative triangle
of Galois restrictions. -/
lemma through (i : AlgebraicClosure k →ₐ[k] AlgebraicClosure E)
    (j : AlgebraicClosure L →ₐ[L] AlgebraicClosure E) :
    ∃ b : AlgebraicClosure k →ₐ[k] AlgebraicClosure L,
      ∀ σ, GalAbs.restrict b (GalAbs.restrict j σ) = GalAbs.restrict i σ := by
  have : IsScalarTower k L (AlgebraicClosure E) :=
    IsScalarTower.to₁₂₄ k L E _
  obtain ⟨τ,e⟩ := exists_gal_precomp ((j.restrictScalars k).comp (GalAbs.lift _ L)) i
  let b := (GalAbs.lift k L).comp τ.toAlgHom
  have hb (x) : j (b x) = i x := e x
  refine ⟨b, fun σ => AlgEquiv.ext fun x => embedding_injective i ?_⟩
  rw [← hb, GalAbs.restrict_apply, GalAbs.restrict_apply, hb, GalAbs.restrict_apply]

end Through

end BSDSpec.Moon.NF

namespace BSDSpec.Moon.NF

open BSD NumberField IsDedekindDomain HeightOneSpectrum Filter Topology UniformSpace WithZero

variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)

private lemma continuous_of_ball {F E : Type} [Field F] [Valued F ℤᵐ⁰]
    [NontriviallyNormedField E] (i : F →+* E) (hi : DenseRange i)
    (h : ∀ x, Valued.v x ≤ 1 → ‖i x‖ ≤ 1) : Continuous i := by
  apply continuous_of_continuousAt_zero
  intro s
  rw [map_zero]
  intro hs
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨_,⟨ha,ha'⟩,a,rfl⟩ := hi.inter_open_nonempty {x | ‖x‖ ∈ Set.Ioo 0 r}
    (isOpen_Ioo.preimage continuous_norm)
    (NormedField.exists_norm_lt E hr)
  rw [mem_map]
  refine mem_of_superset (((Valued.isOpen_valuationSubring F).preimage
    (continuous_id'.mul_const a⁻¹)).mem_nhds ?_) ?_
  · change Valued.v (0 * a⁻¹) ≤ 1
    simp
  intro x hx
  have := h (x * a⁻¹) hx
  rw [← div_eq_mul_inv, map_div₀, norm_div, div_le_one ha] at this
  exact hs (mem_ball_zero_iff.mpr (this.trans_lt ha'))

set_option backward.isDefEq.respectTransparency true in
lemma pass_completion :
    ∃ (j : v.toPrime.adicCompletion K →+* v.Completion)
      (i : v.toPrime.adicCompletionIntegers K →+* LocalInt v.Completion),
      j.comp (algebraMap K _) = algebraMap K _ ∧
      j.comp (algebraMap (v.toPrime.adicCompletionIntegers K) _) =
        (algebraMap (LocalInt v.Completion) _).comp i := by
  let f : WithVal (v.toPrime.valuation K) →+* v.Completion :=
    (algebraMap K _).comp (WithVal.equiv _).toRingHom
  have cf : Continuous f := by
    refine continuous_of_ball f ?_ (fun _ => (v.norm_le_one_iff _).mpr)
    intro x
    refine closure_mono ?_ (v.dense x)
    rintro _ ⟨a, rfl⟩
    exact ⟨(WithVal.equiv _).symm a, rfl⟩
  let j : v.toPrime.adicCompletion K →+* v.Completion :=
    (Completion.extensionHom f cf).comp (adicCompletion.equiv K v.toPrime).toRingHom
  have cj : Continuous j :=
    Completion.continuous_extension.comp (adicCompletion.continuous_toCompletion K _)
  have ja (x : K) : j (algebraMap K _ x) = algebraMap K _ x :=
    Completion.extensionHom_coe f cf ((WithVal.equiv _).symm x)
  have ball (x) : Valued.v x ≤ 1 → ‖j x‖ ≤ 1 := by
    induction x using (denseRange_algebraMap K v.toPrime).induction_on with
    | hp =>
      simp_rw [imp_iff_not_or]
      exact (Valued.isOpen_valuationSubring _).isClosed_compl.union
        (isClosed_le cj.norm continuous_const)
    | ih x =>
      rw [ja, v.norm_le_one_iff]
      exact fun hx => (v.toPrime.valuedAdicCompletion_eq_valuation' x).symm.trans_le hx
  exact ⟨j,
    (j.comp (algebraMap _ _)).codRestrict (localSubring _) (fun x => ball x x.property),
    RingHom.ext ja, rfl⟩

lemma cofinally_unit {d : 𝓞 K} (hd : d ≠ 0) :
    ∀ᶠ v : FPlace K in cofinite,
      IsUnit (algebraMap _ (v.toPrime.adicCompletionIntegers K) d) := by
  have hn : algebraMap (𝓞 K) K d ≠ 0 := fun h => hd (Subtype.ext h)
  filter_upwards [FPlace.eventually_norm_eq_one hn] with v hv
  apply adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr
  rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    ← v.val_algebraMap]
  exact (LocalFld.val_eq_one _).mpr hv

variable (M : IntermediateField K v.Completion)

/-- Inclusion on integer rings for a subfield of a completion. -/
def inc : LocalInt M →+* LocalInt v.Completion :=
  ((algebraMap _ _).comp (algebraMap (LocalInt M) M)).codRestrict
    (localSubring v.Completion) (fun x => x.property)

lemma inc_inj : Function.Injective (inc v M) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun a : LocalInt v.Completion => a.val) h))

private lemma norm_pid {F E : Type} [NormedField F] [IsUltrametricDist F]
    [NontriviallyNormedField E] [LocalFld E]
    (i : LocalInt F → LocalInt E) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    IsPrincipalIdealRing (LocalInt F) := by
  constructor
  intro I
  have wf : WellFounded ((· > ·) : Ideal (LocalInt E) → _ → _) :=
    IsNoetherian.wf inferInstance
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := wf.has_min
    ((fun x => Ideal.span {i x}) '' (I : Set (LocalInt F))) ⟨_,0,I.zero_mem,rfl⟩
  refine ⟨x, le_antisymm (fun y hy => Ideal.mem_span_singleton.mpr (LocalInt.dvd_iff.mpr ?_))
    ((Ideal.span_singleton_le_iff_mem I).mpr hx)⟩
  by_contra! e
  apply h (Ideal.span {i y}) ⟨y,hy,rfl⟩
  rw [gt_iff_lt, lt_iff_le_not_ge]
  simp only [Ideal.span_singleton_le_span_singleton, LocalInt.dvd_iff, hi]
  exact ⟨e.le, e.not_ge⟩

lemma noeth : IsNoetherianRing (LocalInt M) := by
  have := norm_pid (inc v M) (fun _ => rfl)
  infer_instance

lemma thin {s : Set (LocalInt v.Completion)} {t : Set v.Completion}
    (hs : s.Finite) (ht : t.Finite) :
    ∃ M : IntermediateField K v.Completion, Countable M ∧
      s ⊆ Set.range (inc v M) ∧ t ⊆ Set.range (algebraMap M v.Completion) := by
  let u := Subtype.val '' s ∪ t
  let N := IntermediateField.adjoin K u
  have : Finite u := ((hs.image _).union ht).to_subtype
  have : Countable K := countable_numberField K
  have hn : u ⊆ N := IntermediateField.subset_adjoin K u
  refine ⟨N, Cardinal.mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le _ _).trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)),
    fun x hx => ?_, fun x hx => ⟨⟨x,hn (.inr hx)⟩, rfl⟩⟩
  exact ⟨⟨⟨x, hn (.inl ⟨x,hx,rfl⟩)⟩, x.property⟩, rfl⟩

end BSDSpec.Moon.NF

end OAI.NumberTheory.BirchSwinnertonDyer
