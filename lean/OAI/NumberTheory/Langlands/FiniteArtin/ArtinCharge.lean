module

public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
import OAI.NumberTheory.Langlands.LowerArtin.ArtinContact
import OAI.NumberTheory.Langlands.PlacesContactSum
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FiniteArtin.ArtinInflation

set_option autoImplicit false

open NumberField

namespace OAI.NumberTheory.Langlands.FiniteArtin

open LowerArtin LocalWeil

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (P : Param Gal(K/ℚ)) (i : K →ₐ[ℚ] AlgClosure ℚ)
  (w : FinPlace K) (v : FinPlace ℚ)

open scoped Place.CompAlgebra in
lemma charge [Fact (w.restrict (algebraMap ℚ K) = v)] :
    artinCharge P.char w = (artinExponent (P.comp (AbsGal.res i)) 1 v * v.logNorm : ℝ) := by
  classical
  have := LocalFld.finiteDimensional v.Comp w.Comp
  let j : w.Comp →ₐ[v.Comp] AlgClosure v.Comp := IsAlgClosed.lift
  let e : w.decomp ℚ ≃* Gal(w.Comp/v.Comp) := Place.decompEquiv v.toPlace w.toPlace
  let q : Gal(w.Comp/v.Comp) →ₜ* Gal(K/ℚ) :=
    ⟨(w.decomp ℚ).subtype.comp e.symm.toMonoidHom,continuous_of_discreteTopology⟩
  let r := q.comp (AbsGal.res j)
  let k := j.toRingHom.comp (algebraMap K w.Comp)
  have hr (g : AbsGal v.Comp) (x) : g (k x) = k (r g x) := by
    change g (j _) = j _
    rw [← AbsGal.map_res]
    exact congrArg j (Place.algebraMap_decompEquiv_symm v.toPlace w.toPlace _ x).symm
  have ht : Tracks j (artinLocal (P.comp (AbsGal.res i)) 1 v.toPlace) (P.comp q) :=
    fun g _ ↦ reflects P i v.toPlace k r.toMonoidHom hr g
  have hp : v.logNorm = logPrime w.p := by
    have : v.p = w.p := by rw [← (Fact.out : w.restrict (algebraMap ℚ K) = v), FinPlace.p_restrict]
    simp [FinPlace.logNorm,logPrime,this]
  rw [artinExponent_lower _ _ _ ht, hp, Complex.ofReal_mul, lowerSum_contact,
    finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.toEquiv, Finset.sum_mul,
    artinCharge, ← Fintype.sum_subtype_add_sum_subtype (· ∈ w.decomp ℚ)]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := {g // g ∉ w.decomp ℚ})),add_zero]
  · refine Finset.sum_congr rfl fun g _ ↦ ?_
    have he : q (e g) = g := congrArg Subtype.val (e.symm_apply_apply g)
    have hi : w.inertiaNum g = Ram.contactR (e g) := by
      change _ = Ram.contactR (Place.decompEquiv _ _ _)
      rw [Place.decompEquiv_apply]
      simpa using! w.inertiaNum_decompLift v g
    change _ = (Ram.contactR (e g) * ((P.comp q).char 1 - (P.comp q).char (e g))) * _
    rw [Param.char_comp,Param.char_comp,map_one,he,w.contact_eq,hi]
    push_cast
    ring
  · intro g _
    rw [w.contact_eq, w.inertiaNum_eq_zero (fun h ↦ g.property (w.inertia_le_decomp ℚ h))]
    simp

public lemma logQ [ArtinTheory] (ws : Nat.Primes → FinPlace K) (hw : ∀ p, (ws p).p = p) :
    HasSum (fun p ↦ artinCharge P.char (ws p))
      ((artinEuler (P.comp (AbsGal.res i)) 1).explicit.logQ : ℂ) := by
  let A := P.comp (AbsGal.res i)
  have h : HasSum (fun v ↦ artinExponent A 1 v * v.logNorm)
      (Real.log (artinEuler A 1).conductor) := by
    rw [artinEuler,ParamFamily.log_euler_conductor,ParamFamily.logConductor,discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one,mul_zero,zero_add,(artinLaws _ _).artin]
    have hf : (Function.support (fun v ↦ artinExponent A 1 v * v.logNorm)).Finite :=
      show ∀ᶠ v in Filter.cofinite, artinExponent A 1 v * v.logNorm = 0 from
        (artinLaws A 1).eventually_exponent.mono fun _ hv ↦ by rw [hv,zero_mul]
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
    refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
    exact not_not.mp (fun h ↦ hi (hf.mem_toFinset.mpr h))
  rw [← FinPlace.ratEquiv.hasSum_iff]
  refine (Complex.hasSum_ofReal.mpr h).congr_fun fun v ↦ ?_
  have hv : (ws v.p).restrict (algebraMap ℚ K) = v :=
    FinPlace.p_injective (by rw [FinPlace.p_restrict,hw])
  have := Fact.mk hv
  exact charge P i (ws v.p) v

end OAI.NumberTheory.Langlands.FiniteArtin
