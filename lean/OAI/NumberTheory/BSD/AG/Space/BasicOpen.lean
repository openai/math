module
public import OAI.NumberTheory.BSD.AG.Space.Affine

/-!
# Basic opens and localization

On affine spaces, basic opens form a basis, and are affine with the
expected coordinate rings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

open Function Filter Topology
variable {A B : Type} [CommRing A] [CommRing B]
variable {T X Y Z : Space} {R : LR}


instance (U : Open X) : Algebra (O X) (O U.space) := U.incl.reg.toAlgebra

theorem Open.algebraMap_eq (U : Open X) :
    algebraMap (O X) (O U.space) = U.incl.reg := rfl

instance [Over A X] (U : Open X) : IsScalarTower A (O X) (O U.space) :=
  .of_algebraMap_eq (fun _ => rfl)

theorem small_of_isLocalization {C D : Type*} [CommRing C] [CommRing D]
    [Small.{0} C] [Algebra C D] (S : Submonoid C) [IsLocalization S D] :
    Small.{0} D :=
  small_of_surjective (IsLocalization.mk'_surjective S)

theorem unit_basicOpen (s : O X) :
    IsUnit ((basicOpen s).incl.reg s) :=
  (O.isUnit_iff _).mpr (fun p => p.x.property)

private theorem basicOpen_repr [Affine X] (s : O X)
    (r : Localization.Away s →+* O (basicOpen s).space)
    (hr : r.comp (algebraMap (O X) _) = (basicOpen s).incl.reg) :
    Affine (basicOpen s).space ∧ Bijective r := by
  have : Small.{0} (Localization.Away s) := small_of_isLocalization (Submonoid.powers s)
  apply Affine.of_repr
  intro T i
  let U := basicOpen s
  let a := algebraMap (O X) (Localization.Away s)
  obtain ⟨f,hf⟩ := Affine.reg_surjective (i.comp a)
  have hu : IsUnit (f.reg s) := by
    rw [hf]
    exact (IsLocalization.Away.algebraMap_isUnit s).map i

  let g := U.lift f ((O.isUnit_iff _).mp hu)
  refine ⟨g,?_,?_⟩
  · apply IsLocalization.ringHom_ext (Submonoid.powers s)
    rw [RingHom.comp_assoc,hr]
    exact hf
  · intro k hk
    apply U.isOpenImmersion_incl.cancel
    apply Affine.reg_injective
    change k.reg.comp (basicOpen s).incl.reg = f.reg
    change k.reg.comp r = _ at hk
    rw [← hr,← RingHom.comp_assoc,hk,hf]

instance [Affine X] (s : O X) : Affine (basicOpen s).space :=
  (basicOpen_repr s _ (IsLocalization.Away.lift_comp s (unit_basicOpen s))).1

instance [Affine X] (s : O X) :
    IsLocalization.Away s (O (basicOpen s).space) := by
  have h := IsLocalization.Away.lift_comp (S := Localization.Away s) s (unit_basicOpen s)
  exact IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv
    (f := RingEquiv.ofBijective _ (basicOpen_repr s _ h).2)
    (fun x => DFunLike.congr_fun h x))


namespace Affine

variable [hx : Affine X]

theorem mem_nhds_iff {p : Point X} {U : Set (Point X)} :
    U ∈ 𝓝 p ↔ ∃ s : O X, p ∈ basicOpen s ∧ (basicOpen s : Set (Point X)) ⊆ U := by
  constructor
  · intro h
    obtain ⟨A,_,e,he⟩ := hx.witness
    obtain ⟨p,rfl⟩ := he.surjective_point p
    obtain ⟨a,ha,k⟩ := point_spec_mem_nhds.mp ((e.continuous_point.tendsto p) h)
    obtain ⟨s,hs⟩ := he.bijective_reg.2 (Spec.scalar A a)
    refine ⟨s,?_,?_⟩
    · change IsUnit ((e.reg s).val p.x)
      rw [hs]
      exact ha
    · intro q hq
      obtain ⟨q,rfl⟩ := he.surjective_point q
      change IsUnit ((e.reg s).val q.x) at hq
      rw [hs] at hq
      exact k q hq
  · rintro ⟨s,h,k⟩
    exact mem_of_superset ((basicOpen s).2.mem_nhds h) k

theorem exists_basicOpen {p : Point X} {U : Open X} (h : p ∈ U) :
    ∃ s : O X, p ∈ basicOpen s ∧ basicOpen s ≤ U :=
  mem_nhds_iff.mp (U.2.mem_nhds h)

end Affine


theorem isAff_basicOpen (s : O X) : (basicOpen s).incl.IsAff := by
  intro A _ f
  obtain ⟨_,he,_⟩ := (FP.cart f (basicOpen s).incl).unique_iso (f.cart_restrict _)
  apply he.affine_iff.mpr
  rw [f.pre_basicOpen]
  infer_instance

/-- A localization map gives an embedding with image the tests inverting S.
The image need not be open. -/
theorem isEmbedding_spec_localization [Algebra A B] (S : Submonoid A)
    [IsLocalization S B] : (Spec.map (algebraMap A B)).IsEmbedding where
  injective e := IsLocalization.ringHom_ext S e
  reflects {C} _ {p} hp := by
    obtain ⟨f,hf⟩ := hp
    change ∀ R i, (p R i).comp (algebraMap A B) = i.comp f at hf
    have hu (s : S) : IsUnit (f s) := isUnit_of_lr fun R i => by
      change IsUnit ((i.comp f) _)
      rw [← hf]
      exact (IsLocalization.map_units B s).map (p R i)
    exact ⟨IsLocalization.lift hu,fun R i =>
      IsLocalization.ringHom_ext S (by rw [hf,RingHom.comp_assoc,IsLocalization.lift_comp])⟩

theorem range_away (s : A) :
    Set.range (Spec.map (away s)).point = basicOpen (Spec.scalar A s) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact (unit_away s).map q.x
  · intro h
    exact ((Spec.map (away s)).point_mem_range p).mpr (factor_away h)


theorem isOpenImmersion_away (s : A) : (Spec.map (away s)).IsOpenImmersion where
  toIsEmbedding := isEmbedding_spec_localization (Submonoid.powers s)
  isOpen_range := by rw [range_away]; exact (basicOpen _).2

end OAI.NumberTheory.BSD.AG
