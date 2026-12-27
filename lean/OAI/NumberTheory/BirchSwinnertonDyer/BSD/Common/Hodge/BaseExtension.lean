module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam

/-!
# Extensions of base fields

Construct `Embedded` given a subfield or an embedding of a local field;
extend to a `Base` (optionally specifying the identification of closures).
Any prolongation to an extension presents it as a base extension, with
restriction morphisms the same. Base extensions also realize all open
subgroups. Results on the unramified part of a base field.

When specializing to e.g. `Base.ofField F` or `K.extend i`, take care
about instances. An algebra map from a Type given by a member of `Base p`
to, e.g., `BDR p` depends on the chosen embedding; e.g., the one from
`K.extend i` is not an instance on the underlying Type in general.
One may use `letI` to fix the instance in a construction, or simply
state results abstractly parametrized by `K : Base p`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open scoped LocalNorm

variable {p : Nat.Primes}

namespace Embedded

section
variable (p) (F : Type) [NontriviallyNormedField F] [LocalFld F]
  [NormedAlgebra ℚ_[p] F]

abbrev of [NormedAlgebra F (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] F (PadicAlgCl p)] : Embedded p where
  carrier := F
  fin := LocalFld.finiteDimensional ℚ_[p] F
  algCp := NormedAlgebra.restrictScalars F (PadicAlgCl p) (Cp p)
  towerCp :=
    letI := NormedAlgebra.restrictScalars F (PadicAlgCl p) (Cp p)
    IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {p F}

abbrev via {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L]
    (f : F →ₐ[ℚ_[p]] L) : NormedAlgebra F L where
  toAlgebra := f.toRingHom.toAlgebra
  norm_smul_le x y := by
    have := LocalFld.finiteDimensional ℚ_[p] F
    change ‖f x * y‖ ≤ _
    rw [norm_mul, norm_algHom_of_finite]

abbrev ofEmbedding (f : F →ₐ[ℚ_[p]] PadicAlgCl p) : Embedded p :=
  letI := via f
  letI : IsScalarTower ℚ_[p] F (PadicAlgCl p) :=
    .of_algebraMap_eq fun x => (f.commutes x).symm
  of p F
end

variable (K L : Embedded p)

def equivRange : K ≃ₐ[ℚ_[p]] K.range :=
  (IsScalarTower.toAlgHom _ _ _).equivFieldRange

instance finiteRange : FiniteDimensional ℚ_[p] K.range :=
  .of_surjective K.equivRange.toLinearMap K.equivRange.surjective

instance : IsAlgClosure K (PadicAlgCl p) :=
  ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _⟩

def inclusion (h : K ≤ L) : K →ₐ[ℚ_[p]] L :=
  L.equivRange.symm.toAlgHom.comp ((IntermediateField.inclusion h).comp K.equivRange.toAlgHom)

lemma algebraMap_inclusion (h : K ≤ L) (x : K) :
    algebraMap _ (PadicAlgCl p) (K.inclusion L h x) = algebraMap _ _ x :=
  congrArg Subtype.val (L.equivRange.apply_symm_apply _)

@[instance_reducible]
def algebra (h : K ≤ L) : NormedAlgebra K L := via (K.inclusion L h)

lemma towerAlgebra (h : K ≤ L) :
    letI := K.algebra L h
    IsScalarTower K L (PadicAlgCl p) :=
  letI := K.algebra L h
  .of_algebraMap_eq fun x => (K.algebraMap_inclusion L h x).symm

section
variable (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]

abbrev ofField : Embedded p := of p F

lemma range_ofField : (ofField F).range = F := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x,hx⟩,rfl⟩

end

lemma exists_unr : ∃ M : Embedded p, M.range = K.range ⊓ maxUnr p :=
  let i := IntermediateField.inclusion (inf_le_left (a := K.range) (b := maxUnr p))
  have := Module.Finite.of_injective i.toLinearMap i.injective
  ⟨ofField _, range_ofField _⟩

/-- Make a base, optionally specifying the identification of closures. -/
abbrev toBase (e : AlgebraicClosure K ≃ₐ[K] PadicAlgCl p :=
    IsAlgClosure.equiv K _ _) : Base p :=
  let M := K.exists_unr.choose
  have he : M.range = _ := K.exists_unr.choose_spec
  have h : M ≤ K := show M.range ≤ K.range from he ▸ inf_le_left
  let i := (e.symm.restrictScalars ℚ_[p]).toAlgHom
  { toEmbedded := K
    clos := e
    iota := GalAbs.restrict i
    iota_apply g x := i.injective (by
      refine (GalAbs.restrict_apply i g _).trans ?_
      change g (e.symm (e x)) = e.symm (e (g x))
      rw [e.symm_apply_apply, e.symm_apply_apply])
    unr := M
    unr_range := he
    unrAlg := M.algebra K h
    unrTower := M.towerAlgebra K h }

end Embedded

namespace Base

section
variable (F : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] F]

abbrev ofField : Base p := (Embedded.ofField F).toBase

lemma range_ofField : (ofField F).range = F := Embedded.range_ofField F
end

variable (K L : Base p)

lemma le_iff : K ≤ L ↔ K.range ≤ L.range := Iff.rfl

instance : IsDirectedOrder (Base p) :=
  ⟨fun K L => ⟨ofField (K.range ⊔ L.range),
    by rw [le_iff, range_ofField]; exact le_sup_left,
    by rw [le_iff, range_ofField]; exact le_sup_right⟩⟩

lemma res_eq_restrict [Algebra K L] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (hi : ∀ x, L.clos (i x) = K.clos x) (h : K ≤ L) :
    K.res L h = GalAbs.restrict i := by
  apply DFunLike.ext _ _ fun g => K.iota_injective ?_
  rw [iota_res]
  ext y
  obtain ⟨x,rfl⟩ := K.clos.surjective y
  rw [iota_apply, ← hi, iota_apply, ← hi, GalAbs.restrict_apply]

section
variable [Algebra K L] [IsScalarTower K L (PadicAlgCl p)]

/-- Prolongation for a base extension. -/
def prolong : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
  (K.clos.trans (L.clos.symm.restrictScalars K)).toAlgHom

lemma clos_prolong (x : AlgebraicClosure K) :
    L.clos (K.prolong L x) = K.clos x :=
  L.clos.apply_symm_apply _

lemma restrict_prolong :
    GalAbs.restrict (K.prolong L) = K.res L (K.le L) :=
  (K.res_eq_restrict L _ (K.clos_prolong L) _).symm
end

section
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
    [NormedAlgebra ℚ_[p] F] [NormedAlgebra K F] [IsScalarTower ℚ_[p] K F]

omit [NormedAlgebra ℚ_[p] F] [IsScalarTower ℚ_[p] K F] in
lemma exists_extend (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :
    ∃ e : AlgebraicClosure F ≃ₐ[K] PadicAlgCl p, ∀ x, e (i x) = K.clos x := by
  have := LocalFld.finiteDimensional K F
  exact ⟨(GalAbs.liftEquiv i).symm.trans K.clos, fun x =>
    congrArg K.clos ((GalAbs.liftEquiv i).symm_apply_apply x)⟩

/-- Extend base by any local field and prolongation. -/
abbrev extend (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) : Base p :=
  let e := (K.exists_extend i).choose
  let j := (e.toAlgHom.comp (IsScalarTower.toAlgHom K F _)).restrictScalars ℚ_[p]
  let M := Embedded.ofEmbedding j
  letI : NormedAlgebra F (PadicAlgCl p) := M.algCl
  M.toBase { e with commutes' := fun _ => rfl }

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)

lemma tower_extend :
    letI : NormedAlgebra F (PadicAlgCl p) := (K.extend i).algCl
    IsScalarTower K F (PadicAlgCl p) :=
  letI : NormedAlgebra F (PadicAlgCl p) := (K.extend i).algCl
  .of_algebraMap_eq fun x =>
    (((K.exists_extend i).choose.toAlgHom.comp (IsScalarTower.toAlgHom K F _)).commutes x).symm

lemma le_extend : K ≤ K.extend i :=
  letI : NormedAlgebra F (PadicAlgCl p) := (K.extend i).algCl
  have : IsScalarTower K F (PadicAlgCl p) := K.tower_extend i
  K.le _

lemma extend_clos (x : AlgebraicClosure K) :
    (K.extend i).clos (i x) = K.clos x :=
  (K.exists_extend i).choose_spec x

lemma res_extend :
    K.res (K.extend i) (K.le_extend i) = GalAbs.restrict i :=
  K.res_eq_restrict _ _ (K.extend_clos i) _
end

lemma restrict_prolong_base :
    GalAbs.restrict ((base p).prolong K) = K.iota := by
  rw [restrict_prolong, res_base]

lemma iota_mem_inertia (g : GalAbs K) :
    K.iota g ∈ localInertia ℚ_[p] ↔ g ∈ localInertia K := by
  rw [← restrict_prolong_base]
  exact restrict_mem_localInertia _ _

lemma localDegreeMap_iota (g : GalAbs K) :
    localDegreeMap ℚ_[p] (K.iota g) =
      localDegreeMap K g ^ localDeg ℚ_[p] K := by
  rw [← restrict_prolong_base]
  exact localDegreeMap_restrict _ _

lemma openEmbedding_iota : Topology.IsOpenEmbedding K.iota := by
  rw [← restrict_prolong_base]
  exact GalAbs.restrict_isOpenEmbedding _

lemma mem_range_res (h : K ≤ L) (g : GalAbs K) :
    g ∈ (K.res L h).toMonoidHom.range ↔ K.iota g ∈ L.range.fixingSubgroup := by
  rw [← iota_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x, (K.iota_res L h x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, K.iota_injective ((K.iota_res L h x).trans hx)⟩

lemma isOpen_range_res (h : K ≤ L) :
    IsOpen ((K.res L h).toMonoidHom.range : Set (GalAbs K)) := by
  convert L.range.fixingSubgroup_isOpen.preimage K.iota.continuous using 1
  ext g
  exact K.mem_range_res L h g

lemma exists_range_res (H : Subgroup (GalAbs K)) (ho : IsOpen (H : Set (GalAbs K))) :
    ∃ (M : Base p) (h : K ≤ M), (K.res M h).toMonoidHom.range = H := by
  let H' := H.map K.iota.toMonoidHom
  have ho' : IsOpen (H' : Set (Gp p)) := K.openEmbedding_iota.isOpenMap _ ho
  let F := IntermediateField.fixedField H'
  have hF : F.fixingSubgroup = H' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H', H'.isClosed_of_isOpen ho'⟩
  have : FiniteDimensional ℚ_[p] F := by
    rw [← InfiniteGalois.isOpen_iff_finite, hF]
    exact ho'
  have hl : K ≤ ofField F := by
    rw [le_iff, range_ofField]
    apply (IntermediateField.le_iff_le H' _).mpr
    rintro _ ⟨g, -, rfl⟩
    exact K.iota_mem g
  refine ⟨_,hl,?_⟩
  ext g
  rw [mem_range_res, range_ofField, hF]
  change g ∈ H'.comap K.iota.toMonoidHom ↔ _
  rw [show H'.comap _ = H from Subgroup.comap_map_eq_self_of_injective K.iota_injective H]

/-- Residue degree over ℚ_p. -/
abbrev residueDegree : ℕ+ := ⟨localDeg ℚ_[p] K, localDeg_pos _ _⟩

lemma ur_fixing :
    (LocalFld.ur ℚ_[p] K.residueDegree).fixingSubgroup =
      K.range.fixingSubgroup ⊔ localInertia ℚ_[p] := by
  have h := range_restrict_sup_localInertia ((base p).prolong K)
  rw [restrict_prolong_base] at h
  rw [LocalFld.fixing_ur, ← iota_range]
  exact h.symm

lemma unr_range_eq_ur :
    K.unr.range = LocalFld.ur ℚ_[p] K.residueDegree := by
  rw [unr_range]
  apply eq_of_forall_le_iff
  intro F
  rw [le_inf_iff, maxUnr,
    ← InfiniteGalois.fixedField_fixingSubgroup K.range,
    IntermediateField.le_iff_le, IntermediateField.le_iff_le,
    ← InfiniteGalois.fixedField_fixingSubgroup (LocalFld.ur ..),
    IntermediateField.le_iff_le, ur_fixing, sup_le_iff]

lemma unr_fixing :
    K.unr.range.fixingSubgroup = K.range.fixingSubgroup ⊔ localInertia ℚ_[p] := by
  rw [unr_range_eq_ur, ur_fixing]

lemma unr_degree : Module.finrank ℚ_[p] K.unr = localDeg ℚ_[p] K := by
  rw [K.unr.equivRange.toLinearEquiv.finrank_eq, K.unr_range_eq_ur, LocalFld.finrank_ur]
  rfl

lemma ram_one_iff :
    localRam ℚ_[p] K = 1 ↔ K.range ≤ maxUnr p := by
  rw [maxUnr, IntermediateField.le_iff_le, ← iota_range, ← restrict_prolong_base]
  exact (localInertia_le_iff ((base p).prolong K)).symm

lemma unr_le_maxUnr : K.unr.range ≤ maxUnr p := by
  rw [unr_range]
  exact inf_le_right

lemma unr_unramified : localRam ℚ_[p] K.unr = 1 :=
  K.unr.toBase.ram_one_iff.mpr K.unr_le_maxUnr

lemma unr_localDeg : localDeg ℚ_[p] K.unr = localDeg ℚ_[p] K := by
  rw [← unr_degree, ← localRam_mul_localDeg, unr_unramified, one_mul]

lemma localDeg_unr : localDeg K.unr K = 1 := by
  apply mul_left_cancel₀ (localDeg_pos ℚ_[p] K.unr).ne'
  rw [mul_one, ← localDeg_mul, unr_localDeg]

open scoped LocalIntAlgebra

lemma unr_residue_bijective :
    Function.Bijective (algebraMap (LocalRes K.unr) (LocalRes K)) :=
  ⟨(algebraMap (LocalRes K.unr) (LocalRes K)).injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Algebra.linearMap (LocalRes K.unr) (LocalRes K))
      (by rw [Module.finrank_self]; exact K.localDeg_unr.symm)).mp
        (algebraMap (LocalRes K.unr) (LocalRes K)).injective⟩

open IsLocalRing

lemma maximalIdeal_unramified (h : localRam ℚ_[p] K = 1) :
    maximalIdeal (LocalInt K) = Ideal.span {(p : LocalInt K)} := by
  have hp : maximalIdeal (LocalInt ℚ_[p]) = Ideal.span {(p : LocalInt ℚ_[p])} :=
    PadicInt.maximalIdeal_eq_span_p
  rw [← LocalFld.map_maximalIdeal_of_unramified _ _ h, hp,
    Ideal.map_span, Set.image_singleton, map_natCast]

lemma unr_maximalIdeal :
    maximalIdeal (LocalInt K.unr) = Ideal.span {(p : LocalInt K.unr)} :=
  K.unr.toBase.maximalIdeal_unramified K.unr_unramified

instance : Normal ℚ_[p] K.unr :=
  have : Normal ℚ_[p] K.unr.range := by rw [unr_range_eq_ur]; infer_instance
  Normal.of_algEquiv K.unr.equivRange.symm

lemma mem_range_res_unramified (h : K ≤ L)
    (hu : localInertia K ≤ (K.res L h).toMonoidHom.range) (g : GalAbs K) :
    g ∈ (K.res L h).toMonoidHom.range ↔ K.iota g ∈ L.unr.range.fixingSubgroup := by
  rw [unr_fixing]
  constructor
  · intro hg
    have hg' := (K.mem_range_res L h g).mp hg
    exact (le_sup_left : L.range.fixingSubgroup ≤ _ ⊔ localInertia ℚ_[p]) hg'
  · intro hg
    obtain ⟨y,hy,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    rw [← L.iota_range] at hy
    obtain ⟨x,rfl⟩ := hy
    have hm : (K.res L h x)⁻¹ * g ∈ localInertia K := by
      rw [← K.iota_mem_inertia, map_mul, map_inv, K.iota_res, ← e]
      simpa using hz
    simpa using (K.res L h).toMonoidHom.range.mul_mem
      (show K.res L h x ∈ _ from ⟨x,rfl⟩) (hu hm)

lemma inertia_le_range_res_iff [NormedAlgebra K L] [IsScalarTower K L (PadicAlgCl p)] :
    localInertia K ≤ (K.res L (K.le L)).toMonoidHom.range ↔ localRam K L = 1 := by
  rw [← restrict_prolong]
  exact localInertia_le_iff _

end Base
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
