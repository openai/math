module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
public import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LocalVolume.LocalVolume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Termwise independence, proof

Period, regulator and Sha order pass through ℚ by restriction of
scalars, absorbing the choice of completions. Individual Tamagawa
numbers use the direct comparison of models over different
completions. Dual torsion uses just the characterization of the
dual points.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.IndependenceImpl

open BSD BSD.Common

private theorem ε {I : Sort*} {T : Type*} [Nonempty T]
    (hn : Nonempty I) (f : I → T) (v : T) (h : ∀ i, f i = v) :
    (Classical.epsilon fun x => ∃ i, f i = x) = v := by
  obtain ⟨i⟩ := hn
  obtain ⟨j,hj⟩ := Classical.epsilon_spec
    (show ∃ x, ∃ i, f i = x from ⟨_,i,rfl⟩)
  exact hj.symm.trans (h j)

variable {K : Type} [Field K] (A : AV K)

theorem dualTorsion : A.spec.dualTorsion = A.dual.torsCount :=
  ε ⟨Dual.canonical A⟩ (fun D : Dual A.spec => torsionOrder D.D) _
    (dual_tors A)

variable [NumberField K] [Places K]

private theorem period_aux {C} {d} {b : A.spec.LieBasis d} (Y : LocalData C b) :
    Y.period = A.period := by
  rw [← A.period_res]
  let := C.places
  rw [A.period_res]
  exact LocalVolume.period_eq A b C Y

theorem period : A.spec.period = A.period :=
  ε A.spec_isAV.nonempty_arithmetic (fun x => x.Y.period) _
    fun x => period_aux A x.Y

private theorem reg_aux {C} {D : Dual A.spec} (Z : HeightData C D) :
    Z.regulator = A.regulator := by
  rw [← A.regulator_res ℚ]
  let := C.places
  rw [A.regulator_res ℚ]
  exact HeightData.regulator_eq C A D Z

theorem regulator : A.spec.regulator = A.regulator :=
  ε A.spec_isAV.nonempty_arithmetic (fun x => x.Z.regulator) _
    fun x => reg_aux A x.Z

private theorem sha_aux (C : Completions K) :
    Nat.card (Sha A.spec C) = Nat.card A.Sha := by
  rw [← Nat.card_congr (A.toGS.resSha ℚ).toEquiv]
  let := C.places
  rw [Nat.card_congr (A.toGS.resSha ℚ).toEquiv]
  exact Nat.card_congr (shaEquiv A.toGS C)

theorem shaOrder : A.spec.shaOrder = Nat.card A.Sha :=
  ε (Completions.nonempty K) _ _ (sha_aux A)

private theorem tam_aux (v : FPlace K) (L : FiniteLocal v.toPrime)
    (N : Neron (integers L.F) (A.spec.over L.F)) (m : N.special.Model) :
    Nat.card m.ComponentPoints = A.tamagawa v := by
  exact (Neron.tamagawa (A.bc (algebraMap K L.F)) N m).trans (A.tamagawa_eq_completion v L)

theorem tamagawa (v : FPlace K) :
    A.spec.tamagawa v.toPrime = A.tamagawa v :=
  ε A.spec_isAV.nonempty_arithmetic (fun x => x.Y.tamagawa v.toPrime) _
    fun x => tam_aux A v (x.C.finite _) _ (x.Y.finite _).special

private theorem tam_final (v) (L : FiniteLocal v)
    (N : Neron (integers L.F) (A.spec.over L.F)) (m : N.special.Model) :
    Nat.card m.ComponentPoints = A.spec.tamagawa v := by
  obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
  exact (tam_aux A v L N m).trans (tamagawa A v).symm

private theorem stable : Stable A.spec where
  dim b := (A.spec_isAV.lieBasis_iff _).mp ⟨b⟩
  dualTorsion D := by rw [dualTorsion, dual_tors A]
  euler := A.spec_isAV.euler_iff
  period Y := by rw [period_aux A Y, period]
  regulator Z := by rw [reg_aux A Z, regulator]
  tamagawa := tam_final A
  shaOrder C := by rw [sha_aux A C, shaOrder]
  B x := by
    have ht : x.Y.tamagawa = A.spec.tamagawa :=
      funext fun v => tam_final A v (x.C.finite _) _ (x.Y.finite _).special
    rw [Arithmetic.B, Points.B, ht, period_aux A, reg_aux A,
      sha_aux A, dual_tors A, dualTorsion, period, regulator, shaOrder]

theorem independence : Independence := by
  intro K _ _ A h
  let := Places.canonical K
  exact stable h.av

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.IndependenceImpl
