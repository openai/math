module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Component
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.KrullDimension.PID
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Translate
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Identity open subgroup over a DVR

We also prove that a smooth geometrically connected group over a field has finite type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace GS

section Field

variable {K L : Type} [Field K] [Field L]
    (G : GS K) [G.IsSmooth] [G.GeomConnected]

private lemma overlap (c : G.space.AffChart) (hc : c.contains (0 : G.pt (RingHom.id K)))
    (a : K →+* L) (x : G.pt a) :
    ∃ (E : Type) (_ : Field E) (b : L →+* E) (y : G.pt (b.comp a)),
      c.contains y ∧ c.contains (y + G.map b rfl x) := by
  let t := (G.bc a).translate x
  have := (G.bc a).integral_of_smooth_conn
  have : IsIso t.scheme.left := (Sch.isIso_scheme_iff _).mpr inferInstance
  let U : Set (G.bc a).scheme.left := (G.space.bcProj a) ⁻¹' c.opens
  have ho : IsOpen U := c.opens.isOpen.preimage (G.space.bcProj a).continuous
  have hne : U.Nonempty := by
    refine ⟨(G.bc a).origin, ?_⟩
    have : G.space.bcProj a (G.bc a).origin = G.origin :=
      (Sch.support_bc a _ _).trans (G.support_zero _)
    change G.space.bcProj a _ ∈ c.opens
    exact this.symm ▸ (c.contains_iff _).mp hc
  obtain ⟨p,hp,hq⟩ := nonempty_preirreducible_inter ho
    (ho.preimage t.scheme.left.continuous) hne
    (hne.preimage t.scheme.left.homeomorph.surjective)
  obtain ⟨E,_,b,y,rfl⟩ := Sch.exists_support_field p
  have aux (z : (G.bc a).space.pt b) (hz : (G.bc a).space.support z ∈ U) :
      c.contains (f := b.comp a) z := by
    rw [c.contains_iff, ← Sch.support_bc a b]
    exact hz
  refine ⟨E, inferInstance, b, y, aux y hp, aux (t.app b y) ?_⟩
  rw [Sch.support_app]
  exact hq

theorem finiteType_of_smooth_geom : G.FiniteType := by
  obtain ⟨c,hc⟩ := G.space.exists_affChart_contains (0 : G.pt (RingHom.id K))
  let f := CommRingCat.ofHom c.a
  let A := Limits.pushout f f
  let l := Limits.pushout.inl f f
  let r := Limits.pushout.inr f f
  let α : K →+* A := (f ≫ l).hom
  have hr : r.hom.comp c.a = α := by
    change (f ≫ Limits.pushout.inr f f).hom = _
    rw [← Limits.pushout.condition]
  let z : G.pt α := G.map r.hom hr c.pt - G.map l.hom rfl c.pt
  suffices Function.Surjective (G.space.probe z) by
    refine ⟨G.model, inferInstance, (quasiCompact_iff_compactSpace _).mpr ?_⟩
    exact this.compactSpace (G.space.probe z).continuous
  intro p
  obtain ⟨L,_,a,x,rfl⟩ := Sch.exists_support_field p
  obtain ⟨E,_,b,y,hy,hy'⟩ := G.overlap c hc a x
  obtain ⟨i,hi,he⟩ := c.exists_lift hy
  obtain ⟨j,hj,hf⟩ := c.exists_lift hy'
  let k : A ⟶ CommRingCat.of E := Limits.pushout.desc (CommRingCat.ofHom i)
      (CommRingCat.ofHom j) (CommRingCat.hom_ext (hi.trans hj.symm))
  have kl : k.hom.comp l.hom = i := by
    change (Limits.pushout.inl f f ≫ k).hom = _
    rw [Limits.pushout.inl_desc]; rfl
  have kr : k.hom.comp r.hom = j := by
    change (Limits.pushout.inr f f ≫ k).hom = _
    rw [Limits.pushout.inr_desc]; rfl
  have hk : k.hom.comp α = b.comp a := (congrArg (·.comp c.a) kl).trans hi
  have hz : G.map k.hom hk z = G.map b rfl x := by
    unfold z
    erw [map_sub, G.map_map_eq (hij := hj) kr, G.map_map_eq (hij := hi) kl]
    exact (congrArg₂ _ hf he).trans (add_sub_cancel_left ..)
  refine ⟨spMap k.hom (IsLocalRing.closedPoint E), ?_⟩
  have : G.space.support (G.space.map k.hom hk z) = G.space.support x :=
    (congrArg G.space.support hz).trans (Sch.support_map ..)
  rw [Sch.support, Sch.probe_map] at this
  exact this

end Field

instance {K : Type} [Field K] (G : GS K) [G.IsSmooth] :
    G.component.obj.FiniteType := finiteType_of_smooth_geom _

/-! ## Open subgroups under base change -/

namespace OpenSubgroup

variable {R S : Type} [CommRing R] [CommRing S] {G : GS R}

@[ext] lemma ext {P Q : G.OpenSubgroup} (h : P.sub = Q.sub) : P = Q := by
  cases P; cases Q; congr

@[instance_reducible]
def bc (P : G.OpenSubgroup) (f : R →+* S) : (G.bc f).OpenSubgroup where
  sub := P.sub.bc f
  zero _ := P.zero _
  sub_closed := fun hxy hx => P.sub_closed hxy hx

lemma obj_bc (P : G.OpenSubgroup) (f : R →+* S) :
    (P.bc f).obj = P.obj.bc f := rfl

end OpenSubgroup

open IsLocalRing

section Local

variable {R K : Type} [CommRing R] [IsLocalRing R] [Field K]
    (G : GS R) [G.LocallyFiniteType]

omit [G.LocallyFiniteType] in
lemma identityOpen.closedEmbedding :
    Topology.IsClosedEmbedding (G.space.bcProj (residue R)) := by
  have h : IsClosedImmersion (spMap (residue R)) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (G.space.isPullback_bc _).flip h
  exact Scheme.Hom.isClosedEmbedding _

/-- Open subscheme restricting the special fiber to the identity component. -/
def identityOpen : G.space.OpenSub :=
  .ofOpens ⟨(G.space.bcProj (residue R) ''
    ((G.bc (residue R)).originComp.opens : Set (G.bc (residue R)).scheme.left)ᶜ)ᶜ,
    ((identityOpen.closedEmbedding G).isClosedMap _
      (G.bc (residue R)).originComp.opens.isOpen.isClosed_compl).isOpen_compl⟩

lemma identityOpen_bc :
    G.identityOpen.bc (residue R) = (G.bc (residue R)).originComp := by
  apply Sch.OpenSub.opens_injective
  rw [Sch.OpenSub.opens_bc, identityOpen, Sch.OpenSub.opens_ofOpens]
  apply SetLike.coe_injective
  change (G.space.bcProj (residue R)) ⁻¹' (_ '' _ᶜ)ᶜ = _
  rw [Set.preimage_compl, Set.preimage_image_eq _ (identityOpen.closedEmbedding G).injective,
    compl_compl]

lemma identityOpen_nonlocal {f : R →+* K} (hf : ¬ IsLocalHom f) (x : G.pt f) :
    G.identityOpen.contains x := by
  rw [Sch.OpenSub.contains_local, identityOpen, Sch.OpenSub.opens_ofOpens]
  rintro ⟨z,-,e⟩
  apply hf
  rw [isLocalHom_iff_comap_closedPoint]
  change spMap f (closedPoint K) = _
  rw [← Sch.probe_over (X := G.space) x, Scheme.Hom.comp_apply]
  change G.scheme.hom (G.space.support x) = _
  rw [← e, ← Scheme.Hom.comp_apply, (G.space.isPullback_bc _).w,
    Scheme.Hom.comp_apply]
  exact (congrArg (spMap _) (Subsingleton.elim _ (closedPoint _))).trans (comap_closedPoint (residue R))

private lemma factor_special {f : R →+* K} [IsLocalHom f] :
    ∃ b : ResidueField R →+* K, f = b.comp (residue R) :=
  ⟨_, (ResidueField.lift_comp_residue f).symm⟩

/-- Open subgroup restricting the special fiber to the identity component. -/
@[instance_reducible]
def identitySub : G.OpenSubgroup where
  sub := G.identityOpen
  zero f := by
    by_cases h : IsLocalHom f
    · obtain ⟨b,rfl⟩ := factor_special (f := f)
      change (G.identityOpen.bc _).contains (a := b) _
      rw [identityOpen_bc]
      exact originComp_zero _ _
    · exact identityOpen_nonlocal G h _
  sub_closed {L} _ {f x y} := by
    by_cases h : IsLocalHom f
    · obtain ⟨b,rfl⟩ := factor_special (f := f)
      change (G.identityOpen.bc _).contains (a := b) x →
        (G.identityOpen.bc _).contains (a := b) y →
        (G.identityOpen.bc _).contains (a := b) _
      rw [identityOpen_bc]
      exact (G.bc _).component.sub_closed
    · exact fun _ _ => identityOpen_nonlocal G h _

lemma identitySub_bc :
    G.identitySub.bc (residue R) = (G.bc (residue R)).component :=
  OpenSubgroup.ext (identityOpen_bc G)

lemma identityObj_bc :
    G.identitySub.obj.bc (residue R) = (G.bc (residue R)).component.obj :=
  congrArg OpenSubgroup.obj (identitySub_bc G)

lemma identitySub_iso (f : R →+* K) (hf : ¬ IsLocalHom f) :
    IsIso (G.identitySub.ι.bc f) := by
  rw [isIso_iff_app]
  intro S _ g
  refine ⟨G.identitySub.ι_injective (g.comp f), fun y => ?_⟩
  suffices G.identitySub.sub.contains (a := g.comp f) y from ⟨⟨y, this⟩,rfl⟩
  refine (G.identitySub.sub.testedByFields _).mpr (fun i => identityOpen_nonlocal G ?_ _)
  intro h
  exact hf ⟨fun x hx => h.1 x (hx.map (i.comp g))⟩

end Local

variable (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma generic_prime :
    (PrimeSpectrum.comap (algebraMap R K) (closedPoint K)).asIdeal = ⊥ := by
  change (maximalIdeal K).comap _ = _
  rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective ..)

lemma nonlocal_fraction : ¬ IsLocalHom (algebraMap R K) := by
  intro _
  have h := generic_prime R K
  rw [comap_closedPoint] at h
  exact IsDiscreteValuationRing.not_isField R (isField_iff_maximalIdeal_eq.mpr h)

lemma dvr_cover (x : PrimeSpectrum R) :
    x = spMap (algebraMap R K) (closedPoint K) ∨
    x = spMap (residue R) (closedPoint (ResidueField R)) := by
  by_cases h : x.asIdeal = ⊥
  · exact .inl (PrimeSpectrum.ext (h.trans (generic_prime R K).symm))
  · have hm := x.isPrime.isMaximal_of_ne_bot h
    have e : x = closedPoint R :=
      PrimeSpectrum.ext (hm.eq_of_le ((maximalIdeal.isMaximal R).ne_top)
        (le_maximalIdeal hm.ne_top))
    exact .inr (e.trans (comap_closedPoint (residue R)).symm)

lemma finiteType_dvr (G : GS R) [G.LocallyFiniteType]
    [(G.bc (algebraMap R K)).FiniteType] [(G.bc (residue R)).FiniteType] : G.FiniteType := by
  refine ⟨G.model, inferInstance, (quasiCompact_iff_compactSpace _).mpr ⟨?_⟩⟩
  change IsCompact (Set.univ : Set G.scheme.left)
  have := QuasiCompact.compactSpace_of_compactSpace (G.bc (algebraMap R K)).scheme.hom
  have := QuasiCompact.compactSpace_of_compactSpace (G.bc (residue R)).scheme.hom
  refine ((isCompact_range (G.space.bcProj (algebraMap R K)).continuous).union
    (isCompact_range (G.space.bcProj (residue R)).continuous)).of_isClosed_subset
      isClosed_univ ?_
  intro x _
  rcases dvr_cover R K (G.scheme.hom x) with h | h
  · obtain ⟨p,e,-⟩ := Scheme.exists_preimage_of_isPullback (G.space.isPullback_bc _) _ _ h
    exact .inl ⟨p,e⟩
  · obtain ⟨p,e,-⟩ := Scheme.exists_preimage_of_isPullback (G.space.isPullback_bc _) _ _ h
    exact .inr ⟨p,e⟩

lemma identitySub_ft (G : GS R) [G.IsSmooth] [(G.bc (algebraMap R K)).FiniteType] :
    G.identitySub.obj.FiniteType := by
  have := G.identitySub_iso _ (nonlocal_fraction R K)
  have : (G.identitySub.obj.bc (algebraMap R K)).FiniteType := by
    obtain ⟨m,hm⟩ := FiniteType.exists_model (G := G.bc (algebraMap R K))
    exact ⟨modelOfIso (asIso (G.identitySub.ι.bc (algebraMap R K))) m, hm⟩
  have : (G.identitySub.obj.bc (residue R)).FiniteType := by
    rw [identityObj_bc]
    infer_instance
  exact finiteType_dvr R K _

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
