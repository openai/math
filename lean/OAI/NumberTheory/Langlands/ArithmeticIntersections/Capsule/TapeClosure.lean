module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Entry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Descend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Prescribe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule.Lens

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule

open Arith Set

public theorem enter {R : Arith} [Coherent R] [Complete R] {P : PrimePlaces R}
    {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (l : t.Label G) :
    Criterion l := by
  classical
  have := EvalSimplex.proved
  have := EvalRank.proved
  intro a ht hl
  have amb : Ambient R := Ambient.of_tiltConvolution (tilts_iff.mp a)
  refine ⟨amb,prescription ht hl,?_⟩
  intro full sep D h s sub sparse local_h horiz
  choose m u using fun p hp => descend ht hl (sub hp) (local_h p hp)
  let n : PrimeMotion P G := ⟨s,fun p => if hp : p ∈ s then m p hp else fun _ => 1⟩
  have eq p (hp : p ∈ s) : n.h p = m p hp := dite_eq_left hp
  have c p : Continuous (n.h p) := by
    by_cases hp : p ∈ s
    · rw [eq p hp]; exact (u p hp).2.1
    · have : n.h p = fun _ => 1 := dite_eq_right hp
      rw [this]; exact continuous_const
  have v : n.Valid := ⟨ht.places.mono sub, sparse, fun _ => c _, fun p => (c p).measurable⟩
  have law p (hp : p ∈ s) : n.law p = (D p).law.map (h p) := by
    rw [n.law_eq_map p (c p).aemeasurable, eq p hp]; exact (u p hp).2.2.1
  refine ⟨n,⟨⟨ht,v,hl,separation ht hl full sep,sub,?_⟩,?_⟩,rfl,?_⟩
  · intro p hp
    rw [eq p hp]; exact (u p hp).1
  · have meas : n.measure = s.indicator (fun p => (D p).law.map (h p)) := by
      funext p
      by_cases hp : p ∈ s
      · rw [n.measure_of_mem hp, indicator_of_mem hp,law p hp]
      · rw [n.measure_of_notMem hp, indicator_of_notMem hp]
    rwa [PrimeMotion.Horizon,meas]
  · intro p hp
    rw [eq p hp]
    exact ⟨law p hp, (u p hp).2.2.2⟩

public theorem canonical {R : Arith} (v : R.Place) : (expected v).Valid := by
  have := EvalSimplex.proved
  exact expected_valid v

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule
