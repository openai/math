module

public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField
public import Mathlib.FieldTheory.PerfectClosure

/-! # Bundle a function field -/

@[expose] public section

noncomputable section
open PerfectClosure

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k]

variable (k)

def pack (F : Type) [Field F] [Algebra k F] [Curve k F]
    (p : ℕ) [Fact p.Prime] [CharP k p] : FunctionField k := by
  letI : CharP F p := charP_of_injective_algebraMap (algebraMap k _).injective _
  letI := (PerfectClosure.of F p).toAlgebra
  letI := Algebra.compHom (PerfectClosure F p) (algebraMap k F)
  exact {
    F := F
    Generic := PerfectClosure F p
    tower := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    inseparable := (isPurelyInseparable_iff_pow_mem F p).mpr (by
      intro x
      obtain ⟨⟨n,a⟩,rfl⟩ := PerfectClosure.mk_surjective F p x
      refine ⟨n,a,?_⟩
      rw [← iterate_frobenius,PerfectClosure.iterate_frobenius_mk]
      rfl)
  }

end OAI.AlgebraicGeometry.Langlands.CFF
