module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Completion
import Mathlib.RingTheory.AdicCompletion.RingHom

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {R S : Type*} [CommRing R] [CommRing S]

theorem exists_completion_factor (I : Ideal R) (J : Ideal S)
    [IsAdicComplete J S] (f : R →+* S) (h : I.map f ≤ J) :
    ∃ g : AdicCompletion I R →+* S,
    g.comp (algebraMap R (AdicCompletion I R)) = f := by
  let P (n : ℕ) := (I ^ n • ⊤ : Ideal R)
  let a (n : ℕ) : AdicCompletion I R →+* R ⧸ P n := {
    toFun := fun x => x.val n
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  let b (n : ℕ) : R ⧸ P n →+* S ⧸ J ^ n := Ideal.quotientMap _ f (by
    rw [← Ideal.map_le_iff_le_comap]
    simp only [P, smul_eq_mul, Ideal.mul_top, Ideal.map_pow]
    exact Ideal.pow_right_mono h n)
  have sq {m n : ℕ} (hle : m ≤ n) :
      (Ideal.Quotient.factorPow J hle).comp ((b n).comp (a n)) = (b m).comp (a m) := by
    ext x
    change Ideal.Quotient.factorPow J hle ((b n) (x.val n)) = (b m) (x.val m)
    rw [← x.property hle]
    have ind (z : R ⧸ P n) :
        Ideal.Quotient.factorPow J hle (b n z) =
          b m (AdicCompletion.transitionMap I R hle z) := by
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    exact ind _
  refine ⟨IsAdicComplete.liftRingHom J (fun n => (b n).comp (a n)) sq, ?_⟩
  apply RingHom.ext
  intro x
  apply AdicCompletion.of_injective J
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, RingHom.comp_apply,
    IsAdicComplete.mk_liftRingHom]
  rfl

theorem Base.V.lift_completion {B : Base} (v : B.V)
    [IsLocalRing S] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
    (f : v.O →+* S) [IsLocalHom f] :
    ∃ g : v.Ô →+* S, g.comp v.completion = f :=
  exists_completion_factor _ (IsLocalRing.maximalIdeal S) f
    (IsLocalRing.map_maximalIdeal_le f)

end OAI.AlgebraicGeometry.FunctionFieldBSD
