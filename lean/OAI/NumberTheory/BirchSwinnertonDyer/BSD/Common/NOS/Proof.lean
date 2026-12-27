module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NOS.Valuative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeight.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MapTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalOpenUnits
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalExtension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt.AdicLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteCalculation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chevalley
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AffineGroupsDecomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.IdentityOpen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NeutralImpl

/-!
# The criterion

Combine the inertia invariants calculation for a Néron model with the observation:
on the neutral fiber Vℓ can have the full rank 2g only for an abelian variety.
Then both fibers of the identity model are abelian, so it is proper (`group_proper`),
whence it was the whole model. Conversely use again the invariants calculation.
-/

noncomputable section

set_option autoImplicit false


/-!
# Properness of abelian schemes

Over a local field's integers, let G be a separated smooth group scheme of finite type
with both fibers abelian varieties of the same dimension. It is proper.

By `NOS.Valuative` we only need every point over the algebraic closure to be integral.
Most of the hard inputs are in other parts of this development.

* For every positive n, n-torsion of the fibers has the same order.
  Thus in the finite-part decomposition of the n-torsion subgroup, the
  finite part already captures the whole generic fiber. In particular all
  torsion points are integral.
* And the integral subgroup is divisible. So the quotient is torsion-free.
* But each point is a point of a finite extension, hence lies in a compact
  subgroup. And the integral subgroup is open. So the quotient is torsion.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace BSD.Common.NOS

/-! The integral subgroup is saturated. -/

section Algebra

open FiniteHeight

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R]
variable (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
variable (G : GS R) [G.IsSmooth] [G.Separated]
  [(G.bc (algebraMap R F)).IsAV] [(G.bc (residue R)).IsAV]
  (hdim : (G.bc (algebraMap R F)).dim = (G.bc (residue R)).dim)
include hdim

variable {V Ω : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  [Field Ω] [IsAlgClosed Ω] [Algebra V Ω] [IsFractionRing V Ω]
variable (a : R →+* V) (b : F →+* Ω) [IsLocalHom a]
  (w : (algebraMap V Ω).comp a = b.comp (algebraMap R F))

lemma saturated (x : G.pt (b.comp (algebraMap R F))) (n : ℕ) (hn : 0 < n)
    (hx : n • x ∈ (G.map _ w).range) : x ∈ (G.map _ w).range := by
  obtain ⟨S⟩ := shelf_tors F G (GS.IsAV.finiteHeight _) (GS.IsAV.finiteHeight _) hn
  -- The finite part exhausts the generic fiber by comparing orders.
  let i := algebraMap R F
  have : ((G.tors n).bc i).FiniteFree := (G.bc i).tors_finiteFree hn
  have iso : IsIso (S.incl.bc i) := by
    have : Mono (S.incl.bc i) := (GS.mono_iff_app _).mpr fun q ↦ S.injective (q.comp i)
    apply GS.isIso_of_finOrder_le
    rw [S.obj.finOrder_bc, ← S.finOrder,G.bc_tors,G.bc_tors,
      GS.finOrder_tors _ hn,GS.finOrder_tors _ hn,hdim]
  -- Divide over V, reducing to a torsion point.
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,rfl⟩ := nsmul_surjective F G (GS.IsAV.finiteHeight _) (GS.IsAV.finiteHeight _) hn
    Ω a b w.symm z
  let t : (G.tors n).pt (b.comp i) := ⟨x - G.map _ w y, by
    change n • (x - _) = 0
    rw [smul_sub, ← map_nsmul, hz,sub_self]⟩
  -- Lift that torsion point via the properness of the finite part.
  obtain ⟨u,hu⟩ : ∃ u, S.incl.app _ u = t := ((GS.isIso_iff_app _).mp iso b).2 t
  have : IsFinite S.obj.scheme.hom := Sch.FiniteFree.isFinite _
  obtain ⟨v,rfl⟩ := (S.obj.map_bijective_valuation w).2 u
  refine ⟨(S.incl.app _ v).val + y, ?_⟩
  rw [map_add, ← eq_sub_iff_add_eq]
  rw [S.incl.naturality] at hu
  exact congrArg Subtype.val hu

end Algebra

/-! Open subgroups have torsion quotient. -/

open scoped Analytic LocalNorm

lemma open_torsion {F Ω : Type} [NontriviallyNormedField F] [ProperSpace F]
    [NormedField Ω] [NormedAlgebra F Ω] [Algebra.IsAlgebraic F Ω]
    (A : GS F) [A.IsAV] (H : AddSubgroup (A.pts Ω)) (h : IsOpen (H : Set (A.pts Ω)))
    (x : A.pts Ω) : ∃ n : ℕ, 0 < n ∧ n • x ∈ H := by
  obtain ⟨E,he,y,rfl⟩ : ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧
      ∃ y, A.extend E Ω y = x := by
    have := A.space_fp_of_finiteType.lfp
    obtain ⟨i,y,hy⟩ := (RingNet.finFieldBase F Ω).exists_pt (X := A.space) x
    exact ⟨i.field,i.finite,y,hy⟩
  have := FiniteDimensional.proper F E
  have hc : Continuous (A.extend E Ω) := A.continuous_map _ _ continuous_subtype_val
  let J := H.comap (A.extend E Ω)
  have := J.quotient_finite_of_isOpen (h.preimage hc)
  refine ⟨J.index,show 0 < Nat.card (_ ⧸ J) from Nat.card_pos, ?_⟩
  rw [← map_nsmul]
  exact J.nsmul_index_mem y

open scoped LocalIntAlgebra

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]
variable (G : GS (LocalInt F)) [G.IsSmooth] [G.Separated] [G.FiniteType]
  [(G.bc (algebraMap (LocalInt F) F)).IsAV] [(G.bc (residue (LocalInt F))).IsAV]
  (hdim : (G.bc (algebraMap (LocalInt F) F)).dim = (G.bc (residue (LocalInt F))).dim)
include hdim

lemma group_aux (Ω : Type) [NormedField Ω] [NormedAlgebra F Ω] [IsAlgClosure F Ω]
    [IsUltrametricDist Ω] : IsProper G.scheme.hom := by
  let R := LocalInt F
  let V := LocalInt Ω
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : IsAdicComplete (maximalIdeal R) R := by
    obtain ⟨x,h⟩ := IsDiscreteValuationRing.exists_irreducible R
    rw [h.maximalIdeal_eq]
    exact LocalInt.isAdicComplete x (LocalInt.mem_maximalIdeal_iff.mp h.not_isUnit)
  have : Module.IsTorsionFree R V :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (LocalInt.isometry_algebraMap F Ω).injective
  have := LocalInt.scalarTower F Ω
  have hs : IsSeparated G.space.scheme.hom := inferInstanceAs (IsSeparated G.scheme.hom)
  obtain ⟨_,_⟩ := G.space_fp_of_finiteType
  refine proper V Ω F G.space
    (inferInstanceAs (IsProper (G.bc (algebraMap R F)).scheme.hom))
    (inferInstanceAs (IsProper (G.bc (residue R)).scheme.hom)) ?_
  have hop : IsOpenMap (G.extend V Ω) :=
    G.isOpenMap_map _ _ (isOpenEmbedding_localInt Ω)
  intro x
  obtain ⟨n,hn,hx⟩ := open_torsion (G.bc (algebraMap R F))
    (G.extend V Ω).range hop.isOpen_range x
  exact saturated F G hdim (algebraMap R V) (algebraMap F Ω) rfl x n hn hx

theorem group_proper : IsProper G.scheme.hom :=
  group_aux G hdim (AlgebraicClosure F)

end BSD.Common.NOS

/-!
# Assembly
-/

namespace BSD.Common.NOS

section Rank

open GS

variable {k : Type} [Field k] [Finite k] (ℓ : Nat.Primes) [NeZero (ℓ.val : k)]
variable (G : GS k) [G.IsSmooth] [G.FiniteType] [G.GeomConnected]

lemma affine_rank (h : IsAffine G.scheme.left) :
    Module.finrank ℚ_[ℓ] (G.Vp ℓ) ≤ G.dim := by
  have pos : 0 < ringChar k := (CharP.char_is_prime k _).pos
  obtain ⟨T,U,_,_,_,_,_,⟨m,hk⟩,⟨e⟩⟩ := exists_torus_prod pos G h
  have : Subsingleton (U.Vp ℓ) := by
    have zero := congrArg (fun x ↦ x.onVp ℓ) hk
    rw [onVp_nsmul,onVp_id,onVp_zero, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]] at zero
    refine subsingleton_of_forall_eq 0 (fun x ↦ ?_)
    exact (smul_eq_zero.mp (show ((ringChar k ^ m : ℕ) : ℚ_[ℓ]) • x = 0 from
      DFunLike.congr_fun zero x)).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ pos.ne'))
  obtain ⟨n,⟨b⟩⟩ := TorusBasis.nonempty_some T
  rw [dim_iso e, dim_prod, b.dim, (isoVp ℓ e).toLinearEquiv.finrank_eq,
    (prodVp ℓ T U).toLinearEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_zero_of_subsingleton (M := U.Vp ℓ), add_zero,
    (b.coordinates ℓ).finrank_eq, Module.finrank_fintype_fun_eq_card]
  exact Nat.le_add_right ..

lemma isAV_of_full_rank (hr : Module.finrank ℚ_[ℓ] (G.Vp ℓ) = 2 * G.dim) : G.IsAV := by
  obtain ⟨L,A,i,p,_,_,ha,h,-⟩ := G.exists_chevalley
  have := h.isSmooth
  have hl := affine_rank ℓ L ha
  rw [h.dim, ← (p.onVp ℓ).finrank_range_add_finrank_ker,
    (h.exact_onVp ℓ).linearMap_ker_eq, LinearMap.finrank_range_of_inj (h.injective_onVp ℓ),
    LinearMap.range_eq_top.mpr (h.surjective_onVp ℓ), finrank_top, finrank_Vp] at hr
  have hd : L.dim = 0 := by omega
  have hf : IsFinite L.scheme.hom := (Sch.dim_zero_iff L.space).mp hd
  have : IsProper p.scheme.left := h.fpqc.prop (@IsProper) (inferInstanceAs (IsProper L.scheme.hom))
  have : IsProper G.scheme.hom := by rw [← Over.w p.scheme]; infer_instance
  exact G.isAV_of_proper

end Rank

open GS IsLocalRing

lemma iso_generic {R S : Type} [CommRing R] [CommRing S]
    (a : R →+* S) (ha : Function.Injective a)
    {M G : GS R} [G.IsSmooth] [G.Separated] (i : M ⟶ G)
    [IsOpenImmersion i.scheme.left] [h : IsProper M.scheme.hom] [IsIso (i.bc a)] :
    IsIso i := by
  rw [← isIso_scheme_iff, isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨?_⟩⟩
  have : IsProper (i.scheme.left ≫ G.scheme.hom) := by rw [Over.w]; exact h
  have := IsProper.of_comp i.scheme.left G.scheme.hom
  have hbase : Dense (Set.range (spMap a)) := by
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp ha]
    exact bot_le
  intro y
  have hy := hbase.preimage G.scheme.hom.isOpenMap y
  refine closure_minimal ?_ i.scheme.left.isClosedMap.isClosed_range hy
  rintro z ⟨p,hp⟩
  obtain ⟨x,rfl,_⟩ := Scheme.exists_preimage_of_isPullback (G.space.isPullback_bc a) z p hp.symm
  have := (isIso_scheme_iff (i.bc a)).mpr inferInstance
  obtain ⟨w,rfl⟩ := (i.bc a).scheme.left.surjective x
  refine ⟨M.space.bcProj a w, ?_⟩
  simpa only [Scheme.Hom.comp_apply] using!
    congrArg (fun f : (M.bc a).scheme.left ⟶ G.scheme.left ↦ f w)
      (Sch.isPullback_bcProj i.space a).w.symm

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

lemma criterion (G : GS (LocalInt F)) [G.IsSmooth] [G.Separated] [G.FiniteType]
    [(G.bc (algebraMap (LocalInt F) F)).IsAV]
    [(G.bc (residue (LocalInt F))).neutral.IsAV] :
    (G.bc (residue (LocalInt F))).IsAV ∧ IsProper G.scheme.hom := by
  let a := algebraMap (LocalInt F) F
  let s := residue (LocalInt F)
  let M := G.identitySub.obj
  let i : M ⟶ G := G.identitySub.ι
  have : M.FiniteType := identitySub_ft _ F G
  have : IsIso (i.bc a) := G.identitySub_iso _ (nonlocal_fraction _ F)
  have : (M.bc a).IsAV := .of_iso (asIso (i.bc a))
  have : (M.bc s).IsAV := by
    rw [G.identityObj_bc]
    obtain ⟨e,_⟩ := (G.bc s).isNeutral.isoComponent
    exact .of_iso e.symm
  have : IsProper M.scheme.hom := group_proper M (by
    have : Module.Free (LocalInt F) M.Lie := Module.free_of_flat_of_isLocalRing
    rw [← finrank_lie, ← finrank_lie, finrank_lie_bc, finrank_lie_bc])
  have := iso_generic a (IsFractionRing.injective _ _) i
  have : IsIso (i.bc s) := (isIso_iff_app _).mpr fun q ↦
    (isIso_iff_app i).mp inferInstance (q.comp s)
  refine ⟨.of_iso (asIso (i.bc s)).symm, ?_⟩
  rw [← Over.w (inv i).scheme]
  have := (isIso_scheme_iff (inv i)).mpr inferInstance
  infer_instance

public lemma good_iff (A : AV F) (ℓ : Nat.Primes) (hℓ : (ℓ.val : LocalRes F) ≠ 0) :
    A.Good ↔ localInertia F ≤ (A.ρV ℓ).ker := by
  have : NeZero (ℓ.val : LocalRes F) := ⟨hℓ⟩
  constructor
  · intro h
    have := h.isAV
    have ht : inertiaSpace (A.ρV ℓ) (localInertia F) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [(A.specialRealization ℓ).finrank, finrank_Vp,finrank_Vp,A.dim_special]
    intro σ hσ
    rw [MonoidHom.mem_ker]
    refine LinearMap.ext fun x ↦ (mem_inertiaSpace (x := x) _ (localInertia F)).mp ?_ σ hσ
    rw [ht]
    exact Submodule.mem_top
  · intro h
    have ht : inertiaSpace (A.ρV ℓ) (localInertia F) = ⊤ := by
      refine top_unique fun x _ ↦ (mem_inertiaSpace ..).mpr fun σ hσ ↦ ?_
      rw [MonoidHom.mem_ker.mp (h hσ)]
      rfl
    have ha : A.special.neutral.IsAV := by
      apply isAV_of_full_rank ℓ
      rw [← (A.neutralRealization ℓ).finrank, ht, finrank_top, finrank_Vp, A.dim_special_neutral]
    let G := A.localNeron.scheme
    have : (G.bc (residue _)).neutral.IsAV := ha
    have : (G.bc (algebraMap _ F)).IsAV := IsAV.of_iso (asIso A.localNeron.generic)
    obtain ⟨hs,hp⟩ := criterion G
    exact ⟨hs,hp⟩

end BSD.Common.NOS

end OAI.NumberTheory.BirchSwinnertonDyer
