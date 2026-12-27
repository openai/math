module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteMeasure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Slice
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.OpenMapping

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory

namespace BSD.P3.Phase.PlaceImpl
open P2
open scoped LocalNorm

theorem exists_place (p : Nat.Primes) :
    ∃ (f : Phase p → PlaceOver (.finite (ratPlace p)))
      (g : PlaceOver (.finite (ratPlace p)) → GQ),
      (∀ (x : TimeAxis) (a : Qbar),
        (f (of p x)).1.abs a = ‖(ratPlace p).prolong (x.g⁻¹ a)‖) ∧
      Continuous f ∧
      MeasurePreserving (fun q => (f q).1) volume
        (AbsPlace.μ.restrict {w | w.base = .finite (ratPlace p)}) ∧
      Continuous g ∧
      ∀ t w, f (of p ⟨t, g w⟩) = w := by
  let v : Place ℚ := .finite (ratPlace p)
  have hc : Continuous (fun g : GQ => g • PlaceOver.origin v) :=
    continuous_id'.smul continuous_const
  obtain ⟨s,hs⟩ := Common.exists_profinite_section hc
    (isOpenMap_smul_of_sigmaCompact _) (MulAction.exists_smul_eq _ _)
  let f : Phase p → PlaceOver v := lift (fun x => x.g • PlaceOver.origin v) (by
    intro x w; rw [TimeType.mul_g,mul_smul]
    congr 1
    exact PlaceOver.loc_smul_origin v (WeilGroup.gal w))
  have hf : Continuous f := continuous_iff.mpr (hc.comp TimeType.continuous_g)
  refine ⟨f,s,fun x a => AbsPlace.abs_smul x.g (PlaceOver.origin v).1 a,hf,
    (PlaceOver.measurePreserving_val v).comp ⟨hf.measurable,?_⟩,s.continuous,fun _ => hs⟩
  rw [← measurePreserving_chart.map_eq, Measure.map_map hf.measurable measurable_chart]
  exact ((PlaceOver.measurePreserving_origin v).comp measurePreserving_snd).map_eq

end BSD.P3.Phase.PlaceImpl

end OAI.NumberTheory.BirchSwinnertonDyer
