module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.System
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.StarsView
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.StarsView

/-! # Expose the kinetic accessor -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol BSD.Bound


variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)

lemma starsViewAdd_eq :
    starsViewAdd B S hs = ⟨system B S hs, inferInstanceAs (system B S hs).Additive⟩ := by
  rfl

lemma starsView_eq_system :
    starsView B S hs = system B S hs := by
  unfold starsView
  rw [starsViewAdd_eq]

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
