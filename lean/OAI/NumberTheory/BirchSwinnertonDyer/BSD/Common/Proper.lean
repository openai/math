module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModelChart
import Mathlib.RingTheory.Valuation.LocalSubring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap

/-!
# Smooth proper group models are Néron

We combine properness with the diagonal criterion to show all charts are sticky.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory AlgebraicGeometry

variable {R K A B : Type} [CommRing R] [Field K] [Algebra R K] {G : GS K}
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

namespace Neron

variable (R A) in
lemma exists_valuation [IsLocalRing A] [IsDomain A] [Module.IsTorsionFree R A] :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (_ : Algebra R V) (_ : Module.IsTorsionFree R V)
      (i : A →ₐ[R] V), IsLocalHom i := by
  let F := FractionRing A
  have : Module.IsTorsionFree R F := tf_localization _
  obtain ⟨V,h,h'⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap A F)
  let f : A →+* V := (algebraMap A F).codRestrict V.toSubring h
  let := (f.comp (algebraMap R A)).toAlgebra
  let j : V →ₐ[R] F := {
    V.toSubring.subtype with
    commutes' := fun r => (alg R A F).commutes r }
  have hj : Joint (fun _ : Unit => j) := fun _ _ e => Subtype.ext (e ())
  let i : A →ₐ[R] V := { f with commutes' := fun _ => rfl }
  exact ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,
    hj.isTorsionFree,i,⟨h'.map_nonunit⟩⟩

variable [IsDomain R] [IsDiscreteValuationRing R]

variable (K) [IsFractionRing R K] in
lemma base_of_unit (h : IsUnit (varpi R A)) :
    ∃ k : K →+* A, k.comp (algebraMap R K) = algebraMap R A := by
  have : IsLocalization (den R A) A :=
    (loc_varpi_iff R A A).mp (IsLocalization.of_le_isUnit (by
      rintro _ ⟨n,rfl⟩
      exact h.pow n))
  obtain ⟨k,e⟩ := exists_base (R := R) (K := K) (A := A) (T := A)
  exact ⟨k,e.symm⟩

lemma tf_unit (h : IsUnit (varpi R A)) : Module.IsTorsionFree R A :=
  let ⟨k,e⟩ := base_of_unit (FractionRing R) h
  tf_generic k e

variable [IsFractionRing R K] {M : Sch R} (g : gen M K ⟶ G.space) [IsIso g]

lemma exists_generic (h : IsUnit (varpi R A)) :
    Function.Surjective (J.ofPt G g (A := A)) := by
  intro y
  obtain ⟨k,e⟩ := base_of_unit K h
  obtain ⟨x,hx⟩ := ((Sch.isIso_iff_app g).mp inferInstance k).surjective (J.eval k (.id A) e.symm y)
  refine ⟨M.map (.id A) e x,(J.eval_self k e).injective ?_⟩
  rw [J.eval_ofPt, Sch.map_map]
  exact (congrArg (g.app k) (M.map_id x)).trans hx

lemma valuation [G.Separated] [UniversallyClosed M.scheme.hom]
    [IsDomain A] [ValuationRing A] [Module.IsTorsionFree R A] :
    Function.Surjective (J.ofPt G g (A := A)) := by
  intro y
  let F := FractionRing A
  have : Module.IsTorsionFree R F := tf_localization _
  obtain ⟨x,hx⟩ := exists_generic g (isUnit_iff_ne_zero.mpr (regular_varpi R F).ne_zero)
    (J.map (alg R A F) y)
  obtain ⟨z,rfl⟩ := M.map_surjective_valuation (IsScalarTower.algebraMap_eq R A F).symm x
  refine ⟨z,J.map_inj (alg R A F) (IsFractionRing.injective A F) ?_⟩
  rw [J.map_ofPt]
  exact hx

lemma centered [G.Separated] [UniversallyClosed M.scheme.hom]
    [Algebra.Smooth R A] [IsLocalRing B]
    (x : J R G A) {i : A →ₐ[R] B} (h : Centered i) :
    J.map i x ∈ Set.range (J.ofPt G g) := by
  let p := center i
  have := domain_at R p
  have := tf_at (R := R) p
  have := IsCenter.dvr_at h
  obtain ⟨a,ha⟩ := valuation g (J.map (alg R A (Localization.AtPrime p)) x)
  let t := atLift p i rfl
  have ht : t.comp (alg R A _) = i := atLift_comp ..
  rw [← ht, J.map_comp, ← ha, J.map_ofPt]
  exact ⟨_,rfl⟩

end Neron

namespace GroupModel

open Neron

variable (M : GroupModel R G)

/-- Generic-fibre point associated to an integral point. -/
def toGeneric : M.scheme.pt (algebraMap R A) →+ J R G A where
  toFun := J.ofPt G M.genHom
  map_zero' := J.ext fun f i =>
    map_zero ((M.generic.app f).comp (M.scheme.map i.1 i.2))
  map_add' a b := J.ext fun f i =>
    map_add ((M.generic.app f).comp (M.scheme.map i.1 i.2)) a b

lemma toGeneric_map (x : M.scheme.pt (algebraMap R A)) (f : A →ₐ[R] B) :
    M.toGeneric (M.scheme.map _ (RingHom.ext f.commutes) x) = J.map f (M.toGeneric x) :=
  (J.map_ofPt (g := M.genHom) x f).symm

namespace Proper

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]
    [IsProper M.scheme.space.scheme.hom] [IsIso M.genHom]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma good : Good G M.genHom := good_of_iso

variable (c : Chart M.scheme.space)

lemma generic : (M.probe c).GenericSticky := by
  intro C _ _ _ h D _ _ _ δ _ y
  have : IsUnit (varpi R D) := by
    rw [← map_varpi δ]
    exact h.map _
  have := tf_unit this
  obtain ⟨x,rfl⟩ := exists_generic M.genHom h y
  exact fits_of_map c (good M) δ

variable [G.Separated] [Smooth M.scheme.space.scheme.hom]

lemma diagonal : (M.probe c).Diagonal := by
  have := c.smooth
  refine ⟨thin c (good M), generic M c, ?_⟩
  intro B _ _ _ x C D _ _ _ _ _ _ _ _ δ _ i j t hij hit
  have hi := hit.fst
  have hj : Centered j := by
    rwa [← Centered.comp_iff _ δ, ← hij, Centered.comp_iff]
  let y := J.map i x - J.map j x + J.map t (M.probe c)
  have hy : y ∈ M.toGeneric.range :=
    M.toGeneric.range.add_mem
      (M.toGeneric.range.sub_mem (centered M.genHom x hi) (centered M.genHom x hj))
      ⟨_,(probe_map c t).symm⟩
  have h : (J.map δ y).Fits (M.probe c) := by
    rw [map_add, map_sub, ← J.map_comp, ← J.map_comp, hij, sub_self, zero_add]
    exact ⟨δ.comp t,rfl⟩
  obtain ⟨z,hz⟩ := hy
  change y.Fits _
  rw [← hz] at h ⊢
  exact fits_of_map c (good M) δ h

def patch : Patch R G where
  A := c.A
  smooth := c.smooth
  pt := M.probe c
  thin := thin c (good M)
  sticky :=
    letI := c.smooth
    (diagonal M c).sticky

lemma covering {ι : Type} {U : ι → Chart M.scheme.space}
    (hU : Sch.IsCover (fun i => (U i).hom)) :
    Covering (fun i => patch M (U i)) := by
  intro A _ _ _ x p _
  have := tf_at (R := R) p
  have := domain_at R p
  obtain ⟨V,_,_,_,_,_,g,_⟩ := exists_valuation R (Localization.AtPrime p)
  obtain ⟨y,e⟩ := valuation M.genHom (J.map g (x.extend _))
  obtain ⟨i,hi⟩ := hU.exists_lift y
  refine ⟨i,(patch M (U i)).sticky x p g ?_⟩
  rw [← e]
  exact fits_of_mem (U i) hi

end Proper

theorem isNeron_of_proper
    [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [G.Separated]
    [M.scheme.IsSmooth] [IsProper M.scheme.scheme.hom] [IsIso M.generic] :
    M.IsNeron := by
  have : M.scheme.Separated := ⟨M.scheme.model,inferInstanceAs (IsSeparated M.scheme.scheme.hom)⟩
  have : Smooth M.scheme.space.scheme.hom :=
    inferInstanceAs (Smooth M.scheme.scheme.hom)
  have : IsProper M.scheme.space.scheme.hom :=
    inferInstanceAs (IsProper M.scheme.scheme.hom)
  have : IsIso M.genHom := (iso_space_iff M.generic).mpr inferInstance
  obtain ⟨ι,U,hU,_⟩ := Chart.exists_cover_of_away (X := M.scheme.space) (fun _ => True)
    (fun c q hq => ⟨1,hq.one_notMem,trivial⟩)
  exact Covering.isNeron (Proper.covering M hU) M (fun i => (U i).hom) (fun _ => rfl)

end GroupModel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
