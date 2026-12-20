module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import OAI.RingTheory.CommonField.Domination

/-!
# Constructing a ring atlas

Coordinate rings and stalks realized in the function field.
The atlas format asks for a condition relating affine opens to the supremum of
their coordinate rings. To see this, use uniqueness of centers of local rings on a
separated scheme. Any local ring T in the function field containing an affine
coordinate ring has a center in that affine open and dominates the local ring
there. If T contains two such coordinate rings, the center lies in the overlap, so its local ring
also contains their supremum. If T is a localization of that supremum, T coincides
with that local ring and so is a localization of both coordinate rings, as desired.
-/

open OAI.RingTheory.CommonField

universe u

open _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.Resolution.Atlas

@[expose] public section

/-- Realize affine section rings and stalks inside a common field. The embeddings
intertwine the germ maps with subalgebra inclusions. Each local ring obtained by
localizing an affine coordinate ring occurs as the image of a stalk. -/
structure Realization (X : Scheme.{u}) (k K ι : Type u) [Field k] [Field K] [Algebra k K] where
  chart : ι → X.affineOpens
  nonempty : ∀ i, Nonempty (chart i).1
  cover : ∀ x : X, ∃ i, x ∈ (chart i).1
  coordRing : ι → Subalgebra k K
  finiteType : ∀ i, Algebra.FiniteType k (coordRing i)
  fractionRing : ∀ i, IsFractionRing (coordRing i) K
  overlap : ∀ i j, PreservesLocalizations (coordRing i) (coordRing i ⊔ coordRing j)
  coordEquiv : ∀ i, Γ(X, (chart i).1) ≃+* coordRing i
  localRing : X → Subalgebra k K
  stalkEquiv : ∀ x : X, X.presheaf.stalk x ≃+* localRing x
  map_germ : ∀ {x : X} {i} (h : x ∈ (chart i).1) (f : Γ(X, (chart i).1)),
    (stalkEquiv x (X.presheaf.germ _ _ h f) : K) = coordEquiv i f
  localization : ∀ {x : X} {i}, x ∈ (chart i).1 → LocalizationOf (coordRing i) (localRing x)
  exists_point : ∀ {i} {T : Subalgebra k K} [IsLocalRing T], LocalizationOf (coordRing i) T →
    ∃ x : X, x ∈ (chart i).1 ∧ localRing x = T
  mem_of_le : ∀ {x : X} {i}, coordRing i ≤ localRing x → x ∈ (chart i).1

variable {X : Scheme.{u}} {k K ι : Type u} [Field k] [Field K] [Algebra k K]
  (D : Realization X k K ι)

instance Realization.instIsLocalRing (x : X) : IsLocalRing (D.localRing x) :=
  IsLocalRing.of_surjective' (D.stalkEquiv x).toRingHom (D.stalkEquiv x).surjective

lemma Realization.iSup_eq_top : ⨆ i, (D.chart i).1 = ⊤ := by
  apply top_unique
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr (D.cover x)

lemma Realization.map_germ_eq_inclusion {x : X} {i} (h : x ∈ (D.chart i).1) (f : Γ(X, (D.chart i).1)) :
    D.stalkEquiv x (X.presheaf.germ _ _ h f) = Subalgebra.inclusion (D.localization h).le (D.coordEquiv i f) :=
  Subtype.ext (D.map_germ h f)

end

open CategoryTheory TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] {k : Type u} [Field k]

namespace InFunctionField

variable (π : X ⟶ Spec (.of k))

noncomputable def const (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso _).inv ≫ π.appLE ⊤ U (by exact le_top)).hom

omit [IsIntegral X] in
lemma const_finiteType [LocallyOfFiniteType π] (U : X.Opens) (hU : IsAffineOpen U) :
    (const π U).FiniteType :=
  (π.finiteType_appLE (isAffineOpen_top _) hU (by exact le_top)).comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).2)

omit [IsIntegral X] in
lemma const_eq (U : X.Opens) (b : k) :
    const π U b = X.presheaf.map (homOfLE le_top).op (const π ⊤ b) := by
  have H := π.appLE_map (U := ⊤) (V := ⊤) (by exact le_top) (V' := U) (homOfLE le_top).op
  exact ConcreteCategory.congr_hom H.symm ((Scheme.ΓSpecIso _).inv b)

local instance : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩

variable [Algebra k X.functionField]

/-- The scalar map to the function field sends `b` to the generic germ
of the constant section obtained from the structural morphism. -/
class CompatibleScalars (π : X ⟶ Spec (.of k)) : Prop where
  germ_const_top (b : k) :
    X.germToFunctionField ⊤ (const π ⊤ b) = algebraMap k X.functionField b

variable [CompatibleScalars π]

lemma germ_const (U : X.Opens) [Nonempty U] (b : k) :
    X.germToFunctionField U (const π U b) = algebraMap k X.functionField b := by
  rw [const_eq, ← CompatibleScalars.germ_const_top (π := π)]
  exact X.presheaf.germ_res_apply _ _ _ _

/-- Coordinate rings as subrings of the function field. -/
noncomputable def coordRing (U : X.Opens) [Nonempty U] : Subalgebra k X.functionField where
  __ := (X.germToFunctionField U).hom.range
  algebraMap_mem' b := ⟨_, germ_const π U b⟩

noncomputable def rangeEquiv {S T : Type u} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Injective f) : S ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

noncomputable def coordEquiv (U : X.Opens) [Nonempty U] : Γ(X, U) ≃+* coordRing π U :=
  rangeEquiv _ (X.germToFunctionField_injective U)

lemma coordRing_finiteType [LocallyOfFiniteType π] {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    Algebra.FiniteType k (coordRing π U) := by
  have c : algebraMap k (coordRing π U) = (coordEquiv π U).toRingHom.comp (const π U) :=
    RingHom.ext fun b ↦ Subtype.ext (germ_const π U b).symm
  rw [← RingHom.finiteType_algebraMap, c]
  exact .comp (.of_surjective _ (coordEquiv π U).surjective) (const_finiteType π U hU)

lemma fractionRing {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    IsFractionRing (coordRing π U) X.functionField := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  refine IsFractionRing.of_ringEquiv_left (coordEquiv π U).symm (fun x ↦ ?_)
  obtain ⟨f, rfl⟩ := (coordEquiv π U).surjective x
  rw [RingEquiv.symm_apply_apply]
  rfl

/-- Stalks as subrings of the function field. -/
noncomputable def localRing (x : X) : Subalgebra k X.functionField where
  __ := (algebraMap (X.presheaf.stalk x) X.functionField).range
  algebraMap_mem' b := ⟨_, (X.algebraMap_germ_eq_germToFunctionField (x := x)
    (U := ⊤) trivial _).trans (germ_const π ⊤ b)⟩

noncomputable def stalkEquiv (x : X) : X.presheaf.stalk x ≃+* localRing π x :=
  rangeEquiv _ (IsFractionRing.injective _ _)

local instance (x : X) : IsLocalRing (localRing π x) :=
  IsLocalRing.of_surjective' (stalkEquiv π x).toRingHom (stalkEquiv π x).surjective

lemma map_germ {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) (f : Γ(X, U)) :
    (stalkEquiv π x (X.presheaf.germ _ _ hx f) : X.functionField) = coordEquiv π U f :=
  X.algebraMap_germ_eq_germToFunctionField hx f

lemma coordRing_le_localRing {U : X.Opens} [Nonempty U] {x : X} (hx : x ∈ U) : coordRing π U ≤ localRing π x := by
  rintro _ ⟨f, rfl⟩
  exact ⟨_, map_germ π hx f⟩

lemma localization {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    LocalizationOf (coordRing π U) (localRing π x) := by
  refine ⟨coordRing_le_localRing π hx, ?_⟩
  rintro _ ⟨z, rfl⟩
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨f, d⟩, hz⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl z
  refine ⟨coordEquiv π U d, (coordEquiv π U d).property, ?_, ?_⟩
  · rw [← map_germ π hx, UnitIn.coe_iff]
    exact (IsLocalization.map_units _ d).map _
  change (coordEquiv π U d : X.functionField) * (stalkEquiv π x z : X.functionField) ∈ _
  change z * X.presheaf.germ U x hx d = X.presheaf.germ U x hx f at hz
  rw [← map_germ π hx, mul_comm, ← Subalgebra.coe_mul, ← map_mul, hz, map_germ]
  exact (coordEquiv π U f).property

open IsLocalRing

noncomputable def inc (T : Subalgebra k X.functionField) :
    CommRingCat.of T ⟶ X.functionField :=
  CommRingCat.ofHom T.val.toRingHom

/-- The local ring T has center x on X, expressed via scheme morphisms. -/
def Center (T : Subalgebra k X.functionField) [IsLocalRing T] (x : X) : Prop :=
  ∃ f : Spec (.of T) ⟶ X,
    Spec.map (inc T) ≫ f = X.fromSpecStalk (genericPoint X) ∧ f (closedPoint T) = x

omit [CompatibleScalars π] in
lemma Center.unique [X.IsSeparated] {T : Subalgebra k X.functionField} [IsLocalRing T]
    {x y : X} (hx : Center T x) (hy : Center T y) : x = y := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  have : IsDominant (Spec.map (inc T)) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (inc T).hom).mpr ?_⟩
    intro x hx
    have : x = 0 := Subtype.ext hx
    exact this.symm ▸ Ideal.zero_mem _
  rw [ext_of_isDominant _ (hf.trans hg.symm)]

lemma center_localRing (x : X) : Center (localRing π x) x := by
  let g : X.presheaf.stalk x ⟶ CommRingCat.of (localRing π x) :=
    CommRingCat.ofHom (stalkEquiv π x).toRingHom
  have : IsLocalHom g.hom := ⟨fun _ hu ↦ (isUnit_map_iff (stalkEquiv π x) _).mp hu⟩
  refine ⟨Spec.map g ≫ X.fromSpecStalk x, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec X).specializes trivial)
  · erw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

lemma exists_center {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {T : Subalgebra k X.functionField} [IsLocalRing T] (h : coordRing π U ≤ T) :
    ∃ x : X, x ∈ U ∧ Center T x := by
  let g : Γ(X, U) ⟶ CommRingCat.of T :=
    CommRingCat.ofHom ((Subalgebra.inclusion h).toRingHom.comp (coordEquiv π U).toRingHom)
  let f := Spec.map g ≫ hU.fromSpec
  refine ⟨f (closedPoint T), ?_, f, ?_, rfl⟩
  · exact hU.range_fromSpec.le (Set.mem_range_self _)
  · dsimp only [f]
    rw [← Spec.map_comp_assoc]
    exact hU.fromSpecStalk_eq_fromSpecStalk
      (((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›))

lemma Center.dominatedBy {T : Subalgebra k X.functionField} [IsLocalRing T]
    {x : X} (hx : Center T x) : DominatedBy (localRing π x) T := by
  obtain ⟨f, hf, rfl⟩ := hx
  have hs : genericPoint X ⤳ f (closedPoint T) := (genericPoint_spec X).specializes trivial
  have hh : Scheme.stalkClosedPointTo f ≫ inc T = X.presheaf.stalkSpecializes hs := by
    apply Spec.map_injective
    apply (cancel_mono (X.fromSpecStalk _)).mp
    rw [Spec.map_comp_assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, hf]
  have a (z : X.presheaf.stalk (f (closedPoint T))) :
      (Scheme.stalkClosedPointTo f z : X.functionField) = stalkEquiv π _ z :=
    ConcreteCategory.congr_hom hh z
  constructor
  · rintro _ ⟨z, rfl⟩
    change (stalkEquiv π _ z : X.functionField) ∈ T
    exact (a z) ▸ (Scheme.stalkClosedPointTo f z).property
  · rintro _ ⟨z, rfl⟩ u
    apply (UnitIn.coe_iff (x := stalkEquiv π _ z)).mpr
    apply IsUnit.map
    apply (isUnit_map_iff (Scheme.stalkClosedPointTo f).hom z).mp
    apply UnitIn.coe_iff.mp
    rwa [a]

lemma exists_point {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {T : Subalgebra k X.functionField} [IsLocalRing T] (h : LocalizationOf (coordRing π U) T) :
    ∃ x : X, x ∈ U ∧ localRing π x = T := by
  obtain ⟨x, hx, c⟩ := exists_center π hU h.le
  exact ⟨x, hx, (c.dominatedBy π).le.antisymm (h.minimal (coordRing_le_localRing π hx) (c.dominatedBy π))⟩

variable [X.IsSeparated]

lemma mem_of_le {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    {x : X} (h : coordRing π U ≤ localRing π x) : x ∈ U := by
  obtain ⟨y, hy, c⟩ := exists_center π hU h
  exact c.unique (center_localRing π x) ▸ hy

lemma overlap {U V : X.Opens} [Nonempty U] [Nonempty V]
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    PreservesLocalizations (coordRing π U) (coordRing π U ⊔ coordRing π V) := by
  refine ⟨le_sup_left, ?_⟩
  intro T _ h
  obtain ⟨x, hx, c⟩ := exists_center π hU (sup_le_iff.mp h.le).1
  obtain ⟨y, hy, d⟩ := exists_center π hV (sup_le_iff.mp h.le).2
  obtain rfl := c.unique d
  rw [← (c.dominatedBy π).le.antisymm
    (h.minimal (sup_le (coordRing_le_localRing π hx) (coordRing_le_localRing π hy)) (c.dominatedBy π))]
  exact localization π hU hx

lemma of_cover [LocallyOfFiniteType π] {ι : Type u} (U : ι → X.affineOpens)
    (hne : ∀ i, Nonempty (U i).1) (cover : ∀ x : X, ∃ i, x ∈ (U i).1) :
    Nonempty (Realization X k X.functionField ι) :=
  ⟨{ chart := U
     nonempty := hne
     cover := cover
     coordRing := fun i ↦ coordRing π (U i).1
     finiteType := fun i ↦ coordRing_finiteType π (U i).2
     fractionRing := fun i ↦ fractionRing π (U i).2
     overlap := fun i j ↦ overlap π (U i).2 (U j).2
     coordEquiv := fun i ↦ coordEquiv π (U i).1
     localRing := localRing π
     stalkEquiv := stalkEquiv π
     map_germ := map_germ π
     localization := fun {_ i} ↦ localization π (U i).2
     exists_point := fun {i} ↦ exists_point π (U i).2
     mem_of_le := fun {_ i} ↦ mem_of_le π (U i).2 }⟩

end InFunctionField

open InFunctionField in
/-- A separated finite-type integral scheme admits a finite nonempty affine
cover whose rings and stalks embed compatibly in the function field. -/
public theorem Realization.exists_of_separated (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π]
    [IsSeparated π] :
    ∃ (K ι : Type u) (_ : Field K) (_ : Algebra k K) (_ : Finite ι) (_ : Nonempty ι),
      Nonempty (Realization X k K ι) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have : X.IsSeparated := by
    constructor
    rw [← Limits.terminal.comp_from π]
    infer_instance
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let := ((X.germToFunctionField ⊤).hom.comp (const π ⊤)).toAlgebra
  have : CompatibleScalars π := ⟨fun _ ↦ rfl⟩
  have haff (x : X) : ∃ U : X.affineOpens, x ∈ U.1 :=
    Opens.mem_iSup.mp (by rw [iSup_affineOpens_eq_top]; trivial)
  choose U hU using haff
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x).1)
    (fun x ↦ (U x).1.isOpen.mem_nhds (hU x))
  have hc (x : X) : ∃ i : t, x ∈ (U i).1 := by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht.ge (show x ∈ ⊤ from trivial))
    exact ⟨⟨y, hy⟩, hxy⟩
  exact ⟨_, t, _, _, inferInstance, ⟨(hc (genericPoint X)).choose⟩,
    of_cover π _ (fun i ↦ ⟨⟨_, hU i⟩⟩) hc⟩

end OAI.AlgebraicGeometry.Resolution.Atlas
