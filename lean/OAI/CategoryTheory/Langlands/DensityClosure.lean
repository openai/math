module

public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.GraphEval
import OAI.NumberTheory.Langlands.AF.DensityFull
import OAI.NumberTheory.Langlands.EquivExact

/-!
# Proof of the dense extension theorem

Evaluate the graph category on each side. On the source side the
evaluation is an exact equivalence, so we can invert it.
-/

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open RawPP

universe u

variable {C D E : Ac.{u}} [Abel D] [Abel E]
  {F : AF C D} {G : AF C E}

private theorem lift_equiv [Abel C] (eF : F.IsEquiv) (eG : G.Exact) :
    ∃ H : AF D E, H.Exact ∧ Nonempty (AI (F.seq H) G) :=
  ⟨eF.equiv.inverse.seq G, fun _ _ _ _ _ h => eG (eF.equiv.symm.exact h),
    ⟨eF.equiv.unit.symm.post G⟩⟩

private theorem canonicalEquiv (d : F.SubquotDense) :
    let i : F.pp.Hom F.pp := RawPP.Hom.id F.pp.toRawPP
    i.evaluator.IsEquiv := by
  intro i
  refine F.pp.dense.isEquiv i.evaluator_exact (fun X => ?_) d
  constructor
  · intro s t e
    obtain ⟨p, rfl⟩ := F.pp.asSub_surjective s
    obtain ⟨q, rfl⟩ := F.pp.asSub_surjective t
    rw [i.evaluator_sub, i.evaluator_sub] at e
    rw [show p = q from e]
  · intro s
    exact ⟨_, i.evaluator_sub (X := X) s⟩

public instance denseExtensions : HasDenseExtensions.{u} := by
  constructor
  intro C D E _ _ F G d m
  let i : F.pp.Hom F.pp := RawPP.Hom.id F.pp.toRawPP
  obtain ⟨H, eH, ⟨a⟩⟩ := lift_equiv (show i.evaluator.IsEquiv from canonicalEquiv d) m.evaluator_exact
  let β : AI (F.seq H) G := {
    app X := a.app (F.pp.wire X)
    natural f := by
      have := a.natural (F.pp.wire.map f)
      rw [AF.seq_map, i.evaluator_wire, m.evaluator_wire] at this
      exact this
  }
  refine ⟨H, eH, β, fun {X} p => ?_⟩
  have := a.push_sub (F.pp.asSub (X := X) p)
  rw [i.evaluator_exact.seq_sub, i.evaluator_sub, m.evaluator_sub] at this
  exact this

end OAI.CategoryTheory.Langlands
