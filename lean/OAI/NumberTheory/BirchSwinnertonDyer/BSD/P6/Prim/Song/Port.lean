module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.RodImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOS
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Monodromy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

/-!
# Potential good reduction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open Nat (Primes)

namespace Song
open Filter Topology
open scoped LocalNorm

variable [Palette] (p : Primes)

section
variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
local notation "Ka" => AlgebraicClosure K

structure Covered (e : Qa →+* Ka) (S : Set (refE.pts Qa)) : Prop where
  good : (refE.toAV.bc (algebraMap ℚ K)).Good
  sits : ∃ i, Sits e i
  desc (x : refE.pts Qa) (hx : x ∈ S) :
    ∃ y : refE.pts K, refE.extend K Ka y = refE.mapPts e.toRatAlgHom x

variable (e : Qa →+* AlgebraicClosure K)
local notation "res" => GalAbs.ratRest e

private lemma sits (h : ∀ g, res g ∈ gSub) : ∃ i, Sits e i := by
  let u := IsScalarTower.toAlgHom ℚ K Ka
  let j := e.toRatAlgHom.comp gField.val
  have hi (x) : j x ∈ u.range := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr
    intro g
    change g (e x.val) = e x.val
    have : res g ∈ gField.fixingSubgroup := gField_fixingSubgroup.symm ▸ h g
    rw [IntermediateField.mem_fixingSubgroup_iff] at this
    rw [gal_e, this x.val x.prop]
  let w := j.codRestrict u.range hi
  let b := AlgEquiv.ofInjective u u.injective
  exact ⟨b.symm.toAlgHom.comp w, AlgHom.ext fun x => congrArg Subtype.val (b.apply_symm_apply (w x))⟩

variable [NormedAlgebra ℚ_[p] K]

omit [Palette] in
private lemma ne {l : Primes} (hl : l ≠ p) : IsUnit (l.val : LocalInt K) :=
  BowModel.prime_unit K p _ (fun h =>
    hl (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop l.prop).mp h).symm))

omit [Palette] in
private lemma nn {l : Primes} (hl : l ≠ p) : (l.val : LocalRes K) ≠ 0 := by
  simpa using ((ne p (K:=K) hl).map (IsLocalRing.residue _)).ne_zero

private lemma covered (S : Set (refE.pts Qa)) {l : Primes} (hl : l ≠ p)
    (r : GalAbs K → GalAbs ℚ) (hr : ∀ g x, e (r g x) = g (e x))
    (h : ∀ g, r g ∈ gSub ∧ ∀ x ∈ S, r g • x = x)
    (hn : ∀ g ∈ localInertia K, IsNilpotent (refE.ρV l (r g) - 1)) :
    Covered e S := by
  have eq : r = res := funext fun g => AlgEquiv.ext fun x =>
    e.injective ((hr g x).trans (gal_e ..))
  subst r
  exact {
    good := by
      rw [AV.good_iff _ l (nn p hl)]
      intro g hg
      apply (refE.resVp l e.toRatAlgHom).ker_eq.le
      change refE.ρV l (res g) = 1
      refine acts_one_of_unipotent (h g).1 ?_ (hn _ hg)
      refine (cyc_rest ..).trans (cyc_localInertia ?_ hg)
      have : ‖algebraMap (LocalInt K) K l.val‖ = 1 := LocalInt.isUnit_iff.mp (ne p hl)
      rwa [map_natCast] at this
    sits := sits e (fun g => (h g).1)
    desc x hx := refE.gal_descend_of_tower _ (fun g =>
      (refE.mapPts_galRestrict _ g x).symm.trans (congrArg _ ((h g).2 x hx))) }
end

private lemma nil {l : Primes} (hl : l ≠ p) :
    ∃ U : Subgroup (GalAbs ℚ_[p]), IsOpen (U : Set (GalAbs ℚ_[p])) ∧
      ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K]
        [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
        (i : AlgebraicClosure ℚ_[p] →+* AlgebraicClosure K)
        (r : GalAbs K → GalAbs ℚ_[p]),
        (∀ x, i (algebraMap ℚ_[p] _ x) = algebraMap K _ (algebraMap ℚ_[p] K x)) →
        (∀ g x, i (r g x) = g (i x)) → (∀ g, r g ∈ U) →
        ∀ g ∈ localInertia K, IsNilpotent (refE.ρV l ((ratPlace p).loc (r g)) - 1) := by
  let V : CRep ℚ_[l] (GalAbs ℚ_[p]) := (refE.VpRep l).res (ratPlace p).loc
  obtain ⟨U,hS,_,hs⟩ := potential_monodromy (ℓ := l) V (nn p hl)
  refine ⟨U,hS, ?_⟩
  intro K _ _ _ _ i r hi hr hu g hg
  let j : AlgebraicClosure ℚ_[p] →ₐ[ℚ_[p]] AlgebraicClosure K := { i with commutes' := hi }
  have eq : r = GalAbs.restrict j := funext fun g => AlgEquiv.ext fun x =>
    i.injective ((hr g x).trans (GalAbs.restrict_apply j g x).symm)
  subst r
  exact (hs K j (by rintro _ ⟨g,rfl⟩; exact hu g)).1 g hg

lemma eventually_covered (S : Set (refE.pts Qa)) (fin : S.Finite) :
    ∀ᶠ K : Port p in atTop, @Covered _ K inferInstance inferInstance K.emb S := by
  have hx : ∀ᶠ g : GalAbs ℚ in 𝓝 1, g ∈ gSub ∧ ∀ x ∈ S, g • x = x :=
    Eventually.and (gSub.isOpen.mem_nhds gSub.one_mem)
      ((eventually_all_finite fin).mpr (fun x _ => refE.gal_eventually_smul x))
  obtain ⟨l,hl⟩ := exists_ne p
  obtain ⟨U,hS,hs⟩ := nil p hl
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_subset (hS.mem_nhds U.one_mem)
  filter_upwards [Port.eventually_res p hx, eventually_ge_atTop (L : Port p)] with K hK hk
  apply @covered _ p K inferInstance inferInstance K.emb inferInstance _ _ hl K.res K.res_apply hK
  intro g hg
  rw [K.res_eq]
  exact @hs K inferInstance inferInstance inferInstance inferInstance K.enter.toRingHom _
    (fun x => K.enter_val (algebraMap ℚ_[p] K x)) (GalAbs.restrict_apply K.enter)
    (fun g => hL ((GalAbs.mem_quotient_ker _ _).mpr fun x => K.fix g ⟨x,hk x.prop⟩)) g hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
