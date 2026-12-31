module

public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Semisimple endomorphisms and base change
-/

public section

set_option autoImplicit false

namespace OAI.LinearAlgebra.Langlands

open Polynomial

variable {k l V : Type*} [Field k] [Field l] [Algebra k l]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {f : Module.End k V}

variable (l) in
omit [FiniteDimensional k V] in
private theorem minpoly_dvd_map (p : k[X]) :
    minpoly k f ∣ p ↔ minpoly l (Module.End.baseChangeHom k l V f) ∣ p.map (algebraMap k l) := by
  rw [minpoly.dvd_iff, minpoly.dvd_iff, aeval_map_algebraMap, aeval_algHom_apply,
    map_eq_zero_iff _ (show Function.Injective (Module.End.baseChangeHom k l V) from
      LinearMap.baseChangeHom_injective ..)]

theorem isSemisimple_of_baseChange (h : Module.End.IsSemisimple (f.baseChange l)) :
    f.IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (IsRadical.squarefree (minpoly.ne_zero (IsIntegral.of_finite k f)) ?_) (minpoly.aeval ..)
  intro n p
  rw [minpoly_dvd_map l, minpoly_dvd_map l p, Polynomial.map_pow]
  exact h.minpoly_squarefree.isRadical n _

theorem isSemisimple_baseChange_iff [PerfectField k] :
    Module.End.IsSemisimple (f.baseChange l) ↔ f.IsSemisimple := by
  refine ⟨isSemisimple_of_baseChange, fun h => ?_⟩
  have hs := PerfectField.separable_iff_squarefree.mpr h.minpoly_squarefree
  change Module.End.IsSemisimple (Module.End.baseChangeHom k l V f)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (show ((minpoly k f).map (algebraMap k l)).Separable from hs.map).squarefree
  rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]

end OAI.LinearAlgebra.Langlands
