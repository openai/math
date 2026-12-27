module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.LowDegree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Present
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AdeleLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SUnits

/-!
Evaluate the low-degree Kummer invariant by commensurability of lattices
and orbit decomposition. Global version uses the canonical reference.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler

open GAb Function

private lemma factor_lc {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Q] (q : G →* Q) (hq : Surjective q)
    (N : CRep ℤ G) (tn : q.ker ≤ N.ρ.ker) :
    lc (factor q hq N tn).fixed = lc (N.H 0) := by
  rw [lc,lc,Nat.card_congr N.h0Equiv.toEquiv]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquiv (.refl _) fun x ↦ ?_)
  change (∀ g, (factor q hq N tn).act g x = x) ↔ ∀ g, N.ρ g x = x
  rw [hq.forall]
  exact forall_congr' fun g ↦ iff_of_eq (congrArg (· = x) (factor_act q hq N tn g x))

variable {p : ℕ} [Fact p.Prime]

section Local

variable {F L : Type} [NontriviallyNormedField F] [NontriviallyNormedField L]
    [LocalFld F] [LocalFld L] [NormedAlgebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (q : ℕ) [Fact q.Prime] [NormedAlgebra ℚ_[q] F]


private lemma reduced_units (hc : p.Coprime (Nat.card Gal(L/F)))
    {X : GAb Gal(L/F)} (hx : Good p X) (hu : RedFinite p (units F L)) :
    reduced p (homLog X) (units F L) =
      (if p = q then Module.finrank ℚ_[q] F * lc X else 0) + lc X.fixed := by
  have := LocalFld.finiteDimensional ℚ_[q] F
  obtain ⟨f,hf,hi,ht⟩ := exists_local_units_lattice q F L
  let d := Module.finrank ℚ_[q] F
  let U := perm Gal(L/F) Gal(L/F) (Fin d → ℤ_[q])
  let g : U.prod (trivial _ ℤ) →ₐ₊ units F L :=
    ⟨f,fun σ x ↦ Additive.toMul.injective (ht σ x.1 x.2)⟩
  have h := homLog_additive hc hx
  obtain ⟨hu',he⟩ := reduced_regular q d hc hx
  have hz := (redModel_int (G := Gal(L/F)) (p := p)).finite
  rw [← h.reduced_commensurable g hf (Nat.finite_of_card_ne_zero hi) (hu'.prod hz) hu,
      h.reduced_prod hu' hz, he,reduced_int hc hx]

lemma low_local (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (hc : p.Coprime (Module.finrank F L))
    (M : CRep ℤ (GalAbs F)) [Finite M] [DiscreteTopology M] (k : KilledBy p M)
    (tm : (GalAbs.restrict i).range ≤ M.ρ.ker)
    (ty : (GalAbs.restrict i).range ≤ (muRep F p).ρ.ker) :
    lc (M.H 1) - lc (M.H 0) =
      (if p = q then Module.finrank ℚ_[q] F * lc M else 0) +
        lc ((M.cartier (muRep F p)).H 0) := by
  have e := extension_abs i
  rw [e.range] at tm ty
  rw [← IsGalois.card_aut_eq_finrank] at hc
  have hy := muRep.isCyclicOf p F
  have h := abs_isKummer i ty (muRep.finite_localH1 L p)
  let X := factor _ e.surj _ (Extension.ker_cartier tm ty)
  have hx : Good p X := ⟨inferInstance,M.killed_cartier _ k⟩
  have he : lc X = lc M := congrArg (fun n : ℕ ↦ Real.log n) (M.card_cartier _ hy k)
  rw [h.low e ty hc hy k tm,reduced_units q hc hx (h.model e ty).finite,he,factor_lc]

end Local

section Global

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Places K] [Places L] [Algebra K L]
    {S : Finset Nat.Primes}

private lemma actS (σ : Gal(L/K)) (v) (hv : v ∈ Splaces L S) : σ • v ∈ Splaces L S := by
  rw [← SPlace.below_mem K,Place.below_smul,SPlace.below_mem]; exact hv

private abbrev sAction : MulAction Gal(L/K) (SPlace L S) where
  smul g v := ⟨g • v.val, actS _ _ v.prop⟩
  one_smul _ := Subtype.ext (one_smul ..)
  mul_smul _ _ _ := Subtype.ext (mul_smul ..)

attribute [local instance] sAction

variable [IsGalois K L]

private lemma reduced_sUnits (hc : p.Coprime (Nat.card Gal(L/K)))
    {X : GAb Gal(L/K)} (hx : Good p X) (hu : RedFinite p (sUnitsRep K L S))
    (r : SPlace K S → SPlace L S) (hr : ∀ v, (r v).val.below K = v.val) :
    reduced p (homLog X) (sUnitsRep K L S) =
      lc (∀ v, (atStab X (r v)).fixed) - lc X.fixed := by
  obtain ⟨f,hf,hi,ht⟩ := exists_global_units_lattice K (Splaces L S)
    (show Finite (SPlace L S) from inferInstance) infinite_mem_Splaces actS
    (sUnits L S) (fun _ ↦ mem_sUnits)

  let g : perm Gal(L/K) (SPlace L S) ℤ →ₐ₊ (sUnitsRep K L S).prod (trivial _ ℤ) :=
    ⟨f,fun σ x ↦ Prod.ext (Subtype.ext (Additive.toMul.injective (ht σ x).1)) (ht σ x).2⟩
  have h := homLog_additive hc hx
  have hz := (redModel_int (G := Gal(L/K)) (p := p)).finite
  rw [← reduced_int hc hx,eq_sub_iff_add_eq, ← h.reduced_prod hu hz,
    ← h.reduced_commensurable g hf (Nat.finite_of_card_ne_zero hi)
      redModel_perm.finite (hu.prod hz)]
  refine reduced_perm r ?_ ?_ hc hx
  · intro w
    let v := SPlace.below K w
    obtain ⟨σ,hσ⟩ := Place.exists_smul_eq (show (r v).val.below K = w.val.below K from hr v)
    exact ⟨v,σ,Subtype.ext hσ⟩
  · intro v w σ he
    refine Subtype.ext ?_
    rw [← hr,← hr,← he]
    exact (Place.below_smul _ σ).symm

variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (u : FieldUnram K L S)

private def over (v : SPlace K S) : SPlace L S :=
  ⟨v.val.over (GalAbs.embedding i), by rw [← SPlace.below_mem K, Place.below_over]; exact v.prop⟩

private lemma stab (v : SPlace K S) (σ : Gal(L/K)) :
    σ ∈ MulAction.stabilizer Gal(L/K) (over i v) ↔
      ∃ g, ramQ i u ((GalS.loc S (Ref.canon K) v.val) g) = σ := by
  rw [MulAction.mem_stabilizer_iff,← Subtype.val_inj]
  change σ ∈ Place.decompOver K (v.val.over (GalAbs.embedding i)) ↔ _
  rw [← Place.map_decomp]
  constructor
  · rintro ⟨_,⟨g,rfl⟩,hg⟩; exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩; exact ⟨_,⟨g,rfl⟩,hg⟩

private lemma local_lc (N : CRep ℤ (GalS K S)) (tn : (ramQ i u).ker ≤ N.ρ.ker) :
    lc (∀ v : SPlace K S, (atStab (factor _ (extension_ram i u).surj N tn) (over i v)).fixed) =
      lc (N.localH (Ref.canon K) 0) := by
  rw [lc,lc,Nat.card_congr (N.localHEquiv ..).toEquiv]
  congr 2
  refine Nat.card_congr (Equiv.piCongrRight fun v ↦ ?_)
  refine Equiv.trans ?_ ((N.loc (Ref.canon K) v.val).h0Equiv.symm.toEquiv)
  refine Equiv.subtypeEquiv (.refl _) fun x ↦ ⟨fun hx g ↦ ?_,fun hx ⟨σ,hσ⟩ ↦ ?_⟩
  · have h := hx ⟨_,(stab i u v _).mpr ⟨g,rfl⟩⟩
    exact (factor_act _ (extension_ram i u).surj N tn _ _).symm.trans h
  · obtain ⟨g,rfl⟩ := (stab i u v _).mp hσ
    exact (factor_act _ (extension_ram i u).surj N tn _ _).trans (hx g)

include u in
lemma low_global (hp : SupportedOn S p) (hc : p.Coprime (Module.finrank K L))
    (h : PrincipalOut L S)
    (M : CRep ℤ (GalS K S)) [Finite M] [DiscreteTopology M] (k : KilledBy p M)
    (tm : (GalS.restrict S i).range ≤ M.ρ.ker)
    (ty : (GalS.restrict S i).range ≤ (muS K p hp).ρ.ker) :
    lc (M.H 1) - lc (M.H 0) =
      lc ((M.cartier (muS K p hp)).localH (Ref.canon K) 0) -
        lc ((M.cartier (muS K p hp)).H 0) := by
  have e := extension_ram i u
  rw [e.range] at tm ty
  rw [← IsGalois.card_aut_eq_finrank] at hc
  have hh := ram_isKummer i u hp h ty
  let X := factor _ e.surj _ (Extension.ker_cartier tm ty)
  have hx : Good p X := ⟨inferInstance,M.killed_cartier _ k⟩
  rw [hh.low e ty hc (muS.isCyclicOf hp K) k tm,
    reduced_sUnits hc hx (hh.model e ty).finite (over i) (fun _ ↦ Place.below_over ..),
    local_lc,factor_lc]

end Global
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler
