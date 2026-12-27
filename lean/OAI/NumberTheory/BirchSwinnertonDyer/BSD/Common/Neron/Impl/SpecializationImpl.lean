module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpecializationDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DefinitionField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase

/-!
# Specialization

We specialize inertia-fixed points by lifting over the valuation ring. Points
are defined over finite unramified extensions; there the Néron mapping property
gives existence, and smoothness gives both surjectivity of reduction and
unique divisibility of the reduction kernel by integers prime to the residue
characteristic.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl

open CategoryTheory Function IsLocalRing
open scoped LocalIntAlgebra LocalNorm

section
attribute [-instance] ResidueField.algebraOfIsIntegral
attribute [local instance] LocalInt.scalarTower_trans

variable {F : Type} [NontriviallyNormedField F] [LocalFld F] (A B : AV F)

section

variable (E : Type) [NormedField E] [IsUltrametricDist E] [NormedAlgebra F E]

@[expose] public def generic : A.localNeron.scheme.pts (LocalInt E) →+ A.pts E :=
  (A.localNeron.generic.onPts E).comp
    (A.localNeron.scheme.map (algebraMap (LocalInt E) E) rfl)

def reduce : A.localNeron.scheme.pts (LocalInt E) →+ A.special.pts (LocalRes E) :=
  A.localNeron.scheme.map (residue (LocalInt E)) rfl

public lemma generic_injective : Injective (generic A E) :=
  (GS.isoPt (asIso A.localNeron.generic) (algebraMap F E)).injective.comp
    (A.localNeron.scheme.map_injective_sep Subtype.val_injective _)

public lemma generic_surjective [Algebra.Smooth (LocalInt F) (LocalInt E)] :
    Surjective (generic A E) := by
  let a := algebraMap (LocalInt F) (LocalInt E)
  let b := algebraMap (LocalInt F) F
  let c := algebraMap (LocalInt E) E
  let d := algebraMap F E
  let X := Sch.spec a
  have lift {T : Type} [CommRing T] (f : F →+* T) (x : (X.bc b).pt f) :
      ∃ g : E →+* T, g.comp d = f ∧ g.comp c = x.val := by
    have hi (z : nonZeroDivisors (LocalInt E)) : IsUnit (x.val z.val) := by
      obtain ⟨s,h0,h1⟩ := NormedField.exists_norm_lt F
        (norm_pos_iff.mpr (nonZeroDivisors.ne_zero z.property))
      let y : LocalInt F := ⟨s,h1.le.trans (LocalInt.norm_le_one _)⟩
      have hz : z.val ∣ a y := LocalInt.dvd_iff.mpr
        ((norm_algebraMap' E s).trans_le h1.le)
      rw [isUnit_iff_dvd_one]
      apply (map_dvd x.val hz).trans
      have hu : IsUnit (x.val (a y)) := (DFunLike.congr_fun x.prop y).symm ▸
        (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp h0)).map f
      exact hu.dvd
    let g : E →+* T := IsLocalization.lift hi
    have hg : g.comp c = x.val := IsLocalization.lift_comp hi
    refine ⟨g,IsLocalization.ringHom_ext (nonZeroDivisors (LocalInt F)) ?_,hg⟩
    change (g.comp c).comp a = _
    rw [hg,x.prop]
  choose g hd hc using @lift
  intro y
  let u : X.bc b ⟶ A.toGS.space := {
    app := fun f x => A.toGS.space.map _ (hd f x) y
    naturality := by
      intro T U _ _ f f' i hi x
      rw [Sch.map_map]
      apply Sch.map_congr
      apply IsLocalization.ringHom_ext (nonZeroDivisors (LocalInt E))
      change (g _ _).comp c = i.comp ((g f x).comp c)
      rw [hc,hc]; rfl
  }
  have hs : AlgebraicGeometry.Smooth (Sch.specModel a).obj.hom := by
    change AlgebraicGeometry.Smooth (spMap a)
    exact AlgebraicGeometry.HasRingHomProperty.Spec_iff.mpr
      (show a.Smooth from RingHom.smooth_algebraMap.mpr inferInstance)
  obtain ⟨v,hv⟩ := (A.localNeron_spec.ump_scheme X ⟨_,hs⟩).surjective u
  let z := Sch.specId a
  let w : (X.bc b).pt d := X.map c rfl z
  have he : u.app d w = y := by
    have h : g d w = RingHom.id _ :=
      IsLocalization.ringHom_ext (nonZeroDivisors (LocalInt E)) (hc d w)
    exact (A.toGS.space.map_congr (hi:=hd d w) (hj:=rfl) h y).trans (Sch.map_id ..)
  refine ⟨v.app a z, ?_⟩
  change A.localNeron.generic.space.app d (A.localNeron.scheme.space.map c rfl _) = _
  rw [← v.naturality, ← he, ← hv]
  rfl

variable (D : Type) [NormedField D] [IsUltrametricDist D] [NormedAlgebra F D]

lemma square {R S T U V : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing V]
    (X : GS R) {s : R →+* S} {t : R →+* T} {u : R →+* U} {v : R →+* V}
    {i : S →+* T} {j : T →+* V} {k : S →+* U} {l : U →+* V}
    (hi : i.comp s = t) (hj : j.comp t = v) (hk : k.comp s = u) (hl : l.comp u = v)
    (he : j.comp i = l.comp k) (x) :
    X.map j hj (X.map i hi x) = X.map l hl (X.map k hk x) := by
  rw [GS.map_map,GS.map_map]; exact X.map_congr he x

public lemma generic_map (f : E →+* D) (hf : f.comp (algebraMap F E) = algebraMap F D)
    (i : LocalInt E →+* LocalInt D)
    (hi : i.comp (algebraMap _ _) = algebraMap (LocalInt F) (LocalInt D))
    (he : (algebraMap _ D).comp i = f.comp (algebraMap _ E)) (x) :
    generic A D (A.localNeron.scheme.map i hi x) = A.toGS.map f hf (generic A E x) := by
  refine Eq.trans ?_ (A.localNeron.generic.naturality f hf
    (A.localNeron.scheme.map (algebraMap (LocalInt E) E) rfl x))
  let X := A.localNeron.scheme
  have hh : f.comp ((algebraMap F E).comp (algebraMap (LocalInt F) F)) =
      (algebraMap F D).comp (algebraMap (LocalInt F) F) := by rw [← RingHom.comp_assoc,hf]
  exact congrArg (A.localNeron.generic.onPts D) (square X hi
    (j:=algebraMap (LocalInt D) D) rfl (k:=algebraMap (LocalInt E) E) rfl hh he x)

lemma reduce_map (f : LocalRes E →+* LocalRes D)
    (hf : f.comp (algebraMap _ _) = algebraMap (LocalRes F) (LocalRes D))
    (i : LocalInt E →+* LocalInt D)
    (hi : i.comp (algebraMap _ _) = algebraMap (LocalInt F) (LocalInt D))
    (he : (residue _).comp i = f.comp (residue _)) (x) :
    reduce A D (A.localNeron.scheme.map i hi x) = A.special.map f hf (reduce A E x) := by
  have hh : f.comp ((algebraMap (LocalRes F) _).comp (residue _)) =
      (algebraMap (LocalRes F) _).comp (residue _) := by rw [← RingHom.comp_assoc,hf]
  change _ = A.localNeron.scheme.map f hh (reduce A E x)
  exact square _ hi (j:=residue (LocalInt D)) rfl (k:=residue (LocalInt E)) rfl hh he x

end

local notation "Ω" => AlgebraicClosure F

def inert (E : IntermediateField F Ω) (hE : localInertia F ≤ E.fixingSubgroup) :
    A.localNeron.scheme.pts (LocalInt E) →+ A.inertiaPts :=
  ((A.toGS.extend E Ω).comp (generic A E)).codRestrict _ (fun _ _ hσ =>
    A.toGS.space.fixingSubgroup_le_stabilizer_extend E _ (hE hσ))

lemma inert_injective (E : IntermediateField F Ω) (hE : localInertia F ≤ E.fixingSubgroup) :
    Injective (inert A E hE) :=
  fun _ _ h => generic_injective A E (A.toGS.extend_injective E Ω (congrArg Subtype.val h))

lemma from_finite (x : A.inertiaPts) :
    ∃ (E : IntermediateField F Ω), FiniteDimensional F E ∧
      ∃ (hE : localInertia F ≤ E.fixingSubgroup), ∃ y, inert A E hE y = x := by
  let E := A.toGS.definitionField x.val
  have hE : localInertia F ≤ E.fixingSubgroup := by
    rw [GS.fixingSubgroup_definitionField]; exact fun _ h => x.prop _ h
  have := LocalFld.etale_of_fixed F E hE
  obtain ⟨y,hy⟩ := A.toGS.exists_definitionField x.val
  obtain ⟨z,rfl⟩ := generic_surjective A E y
  exact ⟨E,inferInstance,hE,z,Subtype.ext hy⟩

lemma generic_extend (D : Type) [NormedField D] [IsUltrametricDist D] [NormedAlgebra F D]
    [NormedAlgebra D Ω] [IsScalarTower F D Ω] (x) :
    generic A Ω (A.localNeron.scheme.extend (LocalInt D) (LocalInt Ω) x) =
      A.toGS.extend D Ω (generic A D x) :=
  generic_map A D Ω _ _ _ _ rfl _

lemma exists_lift (x : A.inertiaPts) : ∃ y, generic A Ω y = x.val := by
  obtain ⟨E,_,_,y,rfl⟩ := from_finite A x
  exact ⟨_,generic_extend A E y⟩

def lift : A.inertiaPts →+ A.localNeron.scheme.pts (LocalInt Ω) :=
  AddMonoidHom.mk' (fun x => (exists_lift A x).choose) (by
    intro x y
    apply generic_injective
    rw [map_add,(exists_lift ..).choose_spec,(exists_lift ..).choose_spec,(exists_lift ..).choose_spec]
    rfl)

lemma generic_lift (x) : generic A Ω (lift A x) = x.val :=
  (exists_lift A x).choose_spec

def sp : A.inertiaPts →+ A.special.pts (LocalRes Ω) :=
  (reduce A Ω).comp (lift A)

lemma sp_extend (D : Type) [NormedField D] [IsUltrametricDist D] [NormedAlgebra F D]
    [NormedAlgebra D Ω] [IsScalarTower F D Ω]
    (x : A.inertiaPts) (y) (hy : x.val = A.toGS.extend D Ω (generic A D y)) :
    sp A x = A.special.extend (LocalRes D) (LocalRes Ω) (reduce A D y) := by
  have : lift A x = A.localNeron.scheme.extend _ _ y :=
    generic_injective A Ω (by rw [generic_lift,hy,generic_extend])
  rw [sp, AddMonoidHom.comp_apply,this]
  exact reduce_map A D Ω _ _ _ _ rfl _

lemma sp_inert (E : IntermediateField F Ω) (hE : localInertia F ≤ E.fixingSubgroup) (y) :
    sp A (inert A E hE y) = A.special.extend (LocalRes E) (LocalRes Ω) (reduce A E y) :=
  sp_extend A E _ _ rfl

lemma sp_compat (x : A.pts F) :
    sp A (A.toInertiaPts x) = A.special.extend _ _ (A.reducePts x) := by
  obtain ⟨y,rfl⟩ := A.localNeron_spec.bijective_points.surjective x
  rw [A.reducePts_points]
  exact sp_extend A F _ y rfl

lemma sp_natural (u : A.toGS ⟶ B.toGS) (x : A.inertiaPts) :
    sp B (u.onInertiaPts x) = (A.specialMap B u).onPts _ (sp A x) := by
  let v := GS.neronMap (LocalInt F) u
  have eq (y) : generic B Ω (v.onPts (LocalInt Ω) y) = u.onPts _ (generic A Ω y) :=
    (congrArg (B.localNeron.generic.onPts Ω)
      (v.naturality (f:=algebraMap (LocalInt F) (LocalInt Ω))
        (g:=(algebraMap F Ω).comp (algebraMap _ _))
        (algebraMap (LocalInt Ω) Ω) rfl y).symm).trans
      (congr($(GS.extends_neronMap (LocalInt F) u).onPts Ω _))
  have h : lift B (u.onInertiaPts x) = v.onPts _ (lift A x) := by
    apply generic_injective
    rw [generic_lift,eq,generic_lift]
    rfl
  rw [sp,AddMonoidHom.comp_apply,h]
  exact (v.naturality (residue (LocalInt Ω)) rfl (lift A x)).symm

lemma sp_gal (σ : GalAbs F) (x : A.inertiaPts) :
    sp A (σ • x) = residueGal F σ • sp A x := by
  let i := MulSemiringAction.toAlgHom (LocalInt F) (LocalInt Ω) σ
  have eq (y) : generic A Ω (A.localNeron.scheme.mapPts i y) = σ • generic A Ω y :=
    generic_map A Ω Ω _ _ _ _ rfl _
  have h : lift A (σ • x) = A.localNeron.scheme.mapPts i (lift A x) := by
    apply generic_injective
    rw [generic_lift,eq,generic_lift]
    rfl
  rw [sp,AddMonoidHom.comp_apply,h, AddMonoidHom.comp_apply]
  exact reduce_map A Ω Ω _ _ _ _ (RingHom.ext (LocalInt.residue_smul σ)) _

set_option backward.isDefEq.respectTransparency true in
lemma reduce_lift (E : IntermediateField F Ω) [FiniteDimensional F E] :
    Surjective (reduce A E) ∧ ∀ n : ℕ, (n : LocalRes F) ≠ 0 →
      ∀ x, reduce A E x = 0 → ∃! z, n • z = x ∧ reduce A E z = 0 := by
  let X := A.localNeron.scheme.bc (algebraMap (LocalInt F) (LocalInt E))
  obtain ⟨π,hπ⟩ := LocalFld.exists_uniformizer E
  have h := (LocalFld.span_eq_maximalIdeal E).mpr hπ
  have := isAdicComplete_principal_localInt π (by intro e; rw [e,map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm)
    ((LocalInt.mem_maximalIdeal_iff (x:=π)).mp (by rw [← h]; exact Ideal.mem_span_singleton_self _))
  refine ⟨Congruence.residue_surjective X π h, fun n hn x hx => ?_⟩
  have hu : IsUnit (n : LocalInt F) := (residue_ne_zero_iff_isUnit _).mp (by simpa)
  have hv : IsUnit (n : LocalInt E) := by simpa using hu.map (algebraMap _ (LocalInt E))
  exact Congruence.residue_nsmul_lift X π h hv x 0 (hx.trans (smul_zero n).symm)

lemma sp_surj : Surjective (sp A) := by
  intro x
  let K := A.special.definitionField x
  obtain ⟨y,hy⟩ := A.special.exists_definitionField x
  have : Finite K := Module.finite_of_finite (LocalRes F)
  obtain ⟨d,hd⟩ := LocalFld.exists_ur_res F (K : Set (LocalRes Ω))
  let E := LocalFld.ur F d
  let g := IsScalarTower.toAlgHom (LocalRes F) (LocalRes E) (LocalRes Ω)
  let e := AlgEquiv.ofInjective g g.injective
  let v := K.val.codRestrict g.range (fun z => hd z.prop)
  let i := e.symm.toAlgHom.comp v
  have he : g.comp i = K.val := AlgHom.ext fun z =>
    congrArg Subtype.val (e.apply_symm_apply (v z))
  obtain ⟨z,hz⟩ := (reduce_lift A E).1 (A.special.mapPts i y)
  refine ⟨inert A E (LocalFld.inertia_le_fixing_ur F d) z, ?_⟩
  rw [sp_inert,hz]
  change A.special.mapPts g _ = _
  rw [GS.mapPts_mapPts,he]
  exact hy

lemma sp_lift (n : ℕ) (hn : (n : LocalRes F) ≠ 0)
    (x y) (h : sp A x = n • y) : ∃! z, n • z = x ∧ sp A z = y := by
  have refl (E : IntermediateField F Ω) hE z :
      sp A (inert A E hE z) = 0 → reduce A E z = 0 := by
    rw [sp_inert]
    intro h
    exact A.special.extend_injective _ _ (h.trans (map_zero _).symm)
  have zero (z) (hz : sp A z = 0) (hz' : n • z = 0) : z = 0 := by
    obtain ⟨E,_,hE,y,rfl⟩ := from_finite A z
    have : y = 0 := ((reduce_lift A E).2 n hn 0 (map_zero _)).unique
      ⟨inert_injective A E hE (by rw [map_nsmul,hz',map_zero]), refl _ _ _ hz⟩
      ⟨smul_zero _,map_zero _⟩
    rw [this,map_zero]
  apply existsUnique_of_exists_of_unique
  · obtain ⟨w,rfl⟩ := sp_surj A y
    obtain ⟨E,_,hE,a,ha⟩ := from_finite A (x - n • w)
    obtain ⟨b,hb,hb'⟩ := ((reduce_lift A E).2 n hn a (refl _ hE _ (by
      rw [ha,map_sub,h,map_nsmul,sub_self]))).exists
    exact ⟨inert A E hE b + w,
      by rw [smul_add,← map_nsmul,hb,ha,sub_add_cancel],
      by rw [map_add,sp_inert,hb',map_zero,zero_add]⟩
  · rintro z z' ⟨hz,he⟩ ⟨hz',he'⟩
    exact sub_eq_zero.mp (zero _ (by rw [map_sub,he,he',sub_self]) (by rw [smul_sub,hz,hz',sub_self]))

variable (F)

lemma specialization_aux : Nonempty (Specialization F) := by
  let K := LocalRes F
  let e := IsAlgClosure.equiv (LocalRes F) (LocalRes Ω) (AlgebraicClosure K)
  let f (A : AV F) := A.special.mapPts e.toAlgHom
  have hf (A : AV F) : Bijective (f A) := by
    refine bijective_iff_has_inverse.mpr ⟨A.special.mapPts e.symm.toAlgHom, fun x => ?_, fun x => ?_⟩ <;>
      simp [f,GS.mapPts_mapPts,GS.mapPts_id]
  refine ⟨⟨fun A => (f A).comp (sp A), fun A B u x => ?_, fun A x => ?_, ?_,
    fun A => (hf A).surjective.comp (sp_surj A), ?_⟩⟩
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,sp_natural]
    exact ((A.specialMap B u).onPts_mapPts _ _).symm
  · rw [AddMonoidHom.comp_apply, sp_compat]
    exact GS.mapPts_extend ..
  · intro _ A x
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (LocalRes F) (AlgebraicClosure K)
    let τ := residueGal F (localFrob F)
    have he : e.toAlgHom.comp τ.toAlgHom = σ.toAlgHom.comp e.toAlgHom := by
      exact AlgHom.ext fun z => by
        change e (localFrob F • z) = σ (e z)
        rw [(isLocalArithFrob_iff_residue F _).mp (localFrob_spec F),map_pow,
          FiniteField.frobeniusAlgEquivOfAlgebraic_apply, Nat.card_eq_fintype_card]
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,sp_gal]
    change A.special.mapPts _ (A.special.mapPts τ.toAlgHom _) =
      A.special.mapPts σ.toAlgHom (A.special.mapPts e.toAlgHom _)
    rw [GS.mapPts_mapPts,GS.mapPts_mapPts,he]
  · intro A n hn x y h
    obtain ⟨y,rfl⟩ := (hf A).surjective y
    rw [AddMonoidHom.comp_apply,← map_nsmul] at h
    change ∃! z, n • z = x ∧ f A (sp A z) = f A y
    simp_rw [(hf A).injective.eq_iff]
    exact sp_lift A n hn _ _ ((hf A).injective h)

end

public theorem exists_specialization (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    Nonempty (Specialization F) := specialization_aux F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl
