module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base
public import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime

/-!
# Local fields

Maximal ideal adic completions.
-/

@[expose] public section
noncomputable section
open IsLocalRing Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

private lemma dvr_aux {R : Type*} [CommRing R] [IsLocalRing R]
    [IsHausdorff (maximalIdeal R) R] (t : R)
    (ht : maximalIdeal R = Ideal.span {t}) (ht' : ¬ IsNilpotent t) :
    ∃ _ : IsDomain R, IsDiscreteValuationRing R := by
  have eq_bot (P : Ideal R) (hp : P.IsPrime) (htp : t ∉ P) : P = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← (inferInstance : IsHausdorff (maximalIdeal R) R).iInf_pow_smul]
    apply le_iInf
    intro n
    simp only [smul_eq_mul, Ideal.mul_top]
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      have : x ∈ maximalIdeal R := (le_maximalIdeal hp.ne_top) hx
      rw [ht, Ideal.mem_span_singleton] at this
      obtain ⟨y,rfl⟩ := this
      rw [pow_succ']
      exact Ideal.mul_mem_mul (ht.symm ▸ Ideal.mem_span_singleton_self t)
        (ih ((hp.mem_or_mem hx).resolve_left htp))
  rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf] at ht'
  push Not at ht'
  obtain ⟨P,hp,htp⟩ := ht'
  change Ideal.IsPrime P at hp
  have eq := eq_bot P hp htp
  subst P
  have : IsDomain R := IsDomain.of_bot_isPrime _
  have : IsPrincipalIdealRing R := by
    apply IsPrincipalIdealRing.of_prime_ne_bot
    intro Q hq hn
    have h : t ∈ Q := by_contra fun h => hn (eq_bot Q hq h)
    have e : Q = maximalIdeal R :=
      le_antisymm (le_maximalIdeal hq.ne_top) (ht.symm ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
    exact ⟨⟨t,e.trans ht⟩⟩
  refine ⟨‹IsDomain R›, { not_a_field' := fun h => htp ?_ }⟩
  rw [← h, ht]
  exact Ideal.mem_span_singleton_self _

namespace Base.V
variable {B : Base} (v : B.V)

/-- Completed valuation ring. -/
def Ô : Type := AdicCompletion (maximalIdeal v.O) v.O
instance : CommRing v.Ô :=
  inferInstanceAs (CommRing (AdicCompletion (maximalIdeal v.O) v.O))
instance : IsLocalRing v.Ô :=
  inferInstanceAs (IsLocalRing (AdicCompletion (maximalIdeal v.O) v.O))
instance : IsAdicComplete (maximalIdeal v.Ô) v.Ô :=
  inferInstanceAs (IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal v.O) v.O))
    (AdicCompletion (maximalIdeal v.O) v.O))

def completion : v.O →+* v.Ô := algebraMap v.O (AdicCompletion (maximalIdeal v.O) v.O)

instance : IsLocalHom v.completion :=
  inferInstanceAs (IsLocalHom (algebraMap _ (AdicCompletion (maximalIdeal v.O) v.O)))

lemma completion_injective : Injective v.completion :=
  AdicCompletion.of_injective (maximalIdeal v.O) _

lemma completion_maximal : maximalIdeal v.Ô = Ideal.map v.completion (maximalIdeal v.O) :=
  AdicCompletion.maximalIdeal_eq_map

private lemma dvr : ∃ _ : IsDomain v.Ô, IsDiscreteValuationRing v.Ô := by
  obtain ⟨t,ht⟩ := IsDiscreteValuationRing.exists_irreducible v.O
  apply dvr_aux (v.completion t)
  · rw [completion_maximal, ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  · rintro ⟨n,hn⟩
    rw [← map_pow, map_eq_zero_iff _ v.completion_injective] at hn
    exact pow_ne_zero n ht.ne_zero hn

instance : IsDomain v.Ô := v.dvr.choose
instance : IsDiscreteValuationRing v.Ô := v.dvr.choose_spec

/-- Local field at the place v -/
def K : Type := FractionRing v.Ô
instance : Field v.K := inferInstanceAs (Field (FractionRing v.Ô))
instance : Algebra v.Ô v.K := inferInstanceAs (Algebra v.Ô (FractionRing v.Ô))
instance : IsFractionRing v.Ô v.K := inferInstanceAs (IsFractionRing v.Ô (FractionRing v.Ô))

def cincl : v.Ô →+* v.K := algebraMap _ _

/-- Localization map on fields. -/
def loc : B.K →+* v.K := IsFractionRing.map v.completion_injective

lemma loc_incl : v.loc.comp v.incl = v.cincl.comp v.completion := by
  ext x
  simp [loc, IsFractionRing.map, incl, cincl]

instance : CharP v.Ô B.p := charP_of_injective_ringHom v.completion_injective _
instance : CharP v.K B.p := charP_of_injective_ringHom v.loc.injective _

def resEquiv : v.k ≃+* ResidueField v.Ô :=
  RingEquiv.ofBijective (ResidueField.map v.completion)
    (AdicCompletion.residueField_map_bijective v.O)

def cres : v.Ô →+* v.k := v.resEquiv.symm.toRingHom.comp (residue _)
instance : IsLocalHom v.cres := by unfold cres; infer_instance
lemma cres_surjective : Surjective v.cres :=
  v.resEquiv.symm.surjective.comp residue_surjective

lemma cres_completion : v.cres.comp v.completion = v.res := by
  apply RingHom.ext
  intro x
  exact v.resEquiv.symm_apply_eq.mpr (ResidueField.map_residue v.completion x).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base.V
