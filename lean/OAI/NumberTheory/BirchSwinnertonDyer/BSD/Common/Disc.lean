module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep

/-!
# Unramified local group in global quotients

At finite places in the complement of S, localization factors through
the unramified local group. We present the latter as the profinite integers
(arithmetic Frobenius = generator).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory Function

section Local
variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

def localFrobSection : Multiplicative ZHat →ₜ* GalAbs F :=
  ZHat.lift (localFrob F)

@[simp]
lemma localFrobSection_gen :
    localFrobSection F ZHat.gen = localFrob F :=
  ZHat.lift_gen _

lemma degree_frobSection (z) :
    localDegreeMap F (localFrobSection F z) = z :=
  have : (localDegreeMap F).comp (localFrobSection F) = ContinuousMonoidHom.id _ :=
    ZHat.hom_ext (by simp)
  DFunLike.congr_fun this z

lemma div_frobSection_mem_inertia (σ) :
    σ / localFrobSection F (localDegreeMap F σ) ∈ localInertia F := by
  rw [← localDegreeMap_eq_one_iff, map_div, degree_frobSection, div_self']

end Local

variable {K : Type} [Field K] [NumberField K] [Places K]
    {s t : Set Nat.Primes}

namespace GalRam

variable (s) in
/-- Sending the generator to our chosen arithmetic Frobenius. -/
def unramLoc (r : Ref K) (v : FPlace K) : Multiplicative ZHat →ₜ* GalRam K s :=
  (loc s r (.finite v)).comp (localFrobSection v.Completion)

variable (r : Ref K) (v : FPlace K)

lemma unramLoc_degree (hv : v.p ∉ s) (σ) :
    unramLoc s r v (localDegreeMap v.Completion σ) = loc s r (.finite v) σ := by
  have h := inertia_le_ker_loc r v hv (div_frobSection_mem_inertia _ σ)
  rw [MonoidHom.mem_ker, map_div, div_eq_one] at h
  exact h.symm

variable (s) in
lemma unramLoc_gen :
    unramLoc s r v ZHat.gen = loc s r (.finite v) (localFrob v.Completion) :=
  congrArg (loc s r (.finite v)) (localFrobSection_gen _)

lemma transition_unramLoc (h : s ⊆ t) (z) :
    transition K h (unramLoc t r v z) = unramLoc s r v z := rfl

end GalRam

abbrev discSet (p : Nat.Primes) : Set Nat.Primes := {p}ᶜ

lemma notMem_discSet (p : Nat.Primes) : p ∉ discSet p := fun h => h rfl

lemma subset_discSet {p : Nat.Primes} (hp : p ∉ s) : s ⊆ discSet p :=
  fun _ hx he => hp ((Set.mem_singleton_iff.mp he) ▸ hx)

abbrev discEmb (r : Ref K) (v : FPlace K) : Multiplicative ZHat →ₜ* GalRam K (discSet v.p) :=
  GalRam.unramLoc _ r v

lemma discEmb_degree (r : Ref K) (v : FPlace K) (σ) :
    discEmb r v (localDegreeMap v.Completion σ) =
      GalRam.loc (discSet v.p) r (.finite v) σ :=
  GalRam.unramLoc_degree r v (notMem_discSet _) σ

namespace CRep

variable {R : Type} [CommRing R]

section Local
variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

abbrev frobRes (M : CRep R (GalAbs F)) :=
  M.res (localFrobSection F)

abbrev UnramifiedLocal (M : CRep R (GalAbs F)) :=
  localInertia F ≤ M.ρ.ker

lemma UnramifiedLocal.frobRes_degree {M : CRep R (GalAbs F)} (h : M.UnramifiedLocal) (σ) :
    M.frobRes.ρ (localDegreeMap F σ) = M.ρ σ := by
  change M.ρ (localFrobSection F (localDegreeMap F σ)) = M.ρ σ
  rw [← one_mul (M.ρ (localFrobSection F (localDegreeMap F σ))),
    ← MonoidHom.mem_ker.mp (h (div_frobSection_mem_inertia F σ)), ← map_mul, div_mul_cancel]

abbrev frobResIso (M : CRep R (GalAbs F)) (h : M.UnramifiedLocal) :
    M.frobRes.res (localDegreeMap F) ≅ M where
  hom := ⟨LinearMap.id, fun σ x => LinearMap.congr_fun (h.frobRes_degree σ) x, continuous_id⟩
  inv := ⟨LinearMap.id, fun σ x => LinearMap.congr_fun (h.frobRes_degree σ).symm x, continuous_id⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma unramifiedLocal_res (M : CRep R (Multiplicative ZHat)) :
    (M.res (localDegreeMap F)).UnramifiedLocal := by
  intro σ hσ
  change M.ρ (localDegreeMap F σ) = 1
  rw [localDegreeMap_eq_one_iff.mpr hσ, map_one]

end Local

variable {M N : CRep R (GalRam K s)}

abbrev unram (M : CRep R (GalRam K s)) (r : Ref K) (v : FPlace K) :=
  M.res (GalRam.unramLoc s r v)

abbrev Hom.unram (f : M ⟶ N) (r : Ref K) (v : FPlace K) :
    M.unram r v ⟶ N.unram r v :=
  f.res _

lemma unram_enlarge (h : s ⊆ t) (r : Ref K) (v : FPlace K) :
    (M.enlarge h).unram r v = M.unram r v := rfl

lemma unramified_loc (M : CRep R (GalRam K s)) (r : Ref K) (v : FPlace K)
    (hv : v.p ∉ s) : (M.loc r (.finite v)).UnramifiedLocal := by
  intro σ hσ
  change M.ρ (GalRam.loc s r (.finite v) σ) = 1
  have : GalRam.loc s r (.finite v) σ = 1 := GalRam.inertia_le_ker_loc r v hv hσ
  rw [this, map_one]

abbrev unramIso (M : CRep R (GalRam K s)) (r : Ref K) (v : FPlace K)
    (hv : v.p ∉ s) :
    (M.unram r v).res (localDegreeMap v.Completion) ≅ M.loc r (.finite v) :=
  frobResIso _ (M.unramified_loc r v hv)

abbrev unramHom (M : CRep R (GalRam K s)) (r : Ref K) (v : FPlace K)
    (hv : v.p ∉ s) :=
  (M.unramIso r v hv).hom

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
