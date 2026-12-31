module

public import OAI.NumberTheory.Langlands.ED.Mix.HeightCylinderAPI
public import OAI.NumberTheory.Langlands.ED.Mix.Income
public import OAI.NumberTheory.Langlands.Provision
import OAI.NumberTheory.Langlands.ED.Mix.Patch.UniformBudget

/-! # Cylinder estimate in renewal -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
  {L : ℝ} {R : Arith} {P : PrimePlaces R} {t : Tape P L}

def price (l : t.Label G) (g : Profile G) (w : ℝ) :=
  l.slotCost g + (w - g.mass) * g.moment

variable {I : Type} {U : UFrame I} [U.CI] [CylinderAPI] [R.NeutralTensor]
  {m : PrimeMotion P G} {l : t.Label G} {c : Bool} (h : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Provision l m c)
  (X : I → Pool m.D c) (v : Place R) (shift : I → ℝ)
  (w : ℝ) {g : Profile G} (hg : l.SlotOK 0 g)

include h hg in
theorem renewal_bound
    {s d u : ℝ} {f : TimeGroup G → ℝ} (cont : Continuous f)
    (slot : Patch.Sound U (fun i => (X i).patch (m.slotMover c l (w + shift i) g)) s d)
    (moved : ∀ {z : I → TimeGroup G} {r}, Tendsto z U.f (𝓝 r) →
      IsCompact (closure (Set.range z)) →
      Patch.Sound U (fun i => (X i).patch (m.movedMover c v (shift i) (z i))) u (f r)) :
    s ≤ g.mass * u ∧ (s = g.mass * u → d ≤ u * price l g w + income g f) := by
  let := h.ambient
  obtain ⟨C,k⟩ := CylinderAPI.cost h.toUnitPhase h.form v w hg
  refine Patch.uniform_compare
    (X := fun i z => (X i).patch (m.movedMover c v (shift i) z))
    cont moved g.hasCompactSupport slot _ _ _ C ?_ ?_
  · have hk := moved (r := 1) tendsto_const_nhds Set.finite_range_const.isCompact.closure
    exact ge_of_tendsto hk.rank (Eventually.of_forall fun _ => Patch.nonneg _)
  · intro i n u ε hn hu _ h
    rw [← income_const, ← income_add g cont continuous_const]
    exact k _ _ (cont.add continuous_const) hn hu h

end OAI.NumberTheory.Langlands.ED.Mix
