module

import OAI.NumberTheory.Langlands.EntropyGeoMetric
public import OAI.NumberTheory.Langlands.BlochKato.Kit.LeastAPI
public import OAI.NumberTheory.Langlands.BlochKato.AssemblyAPI
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
public import OAI.NumberTheory.Langlands.BlochKato.Flow
import OAI.NumberTheory.Langlands.BlochKato.Pad
import OAI.NumberTheory.Langlands.BlochKato.Least.ReplicaTank

/-!
# Combining the permit inputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
open Lab EN Section

namespace Least

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

private theorem pay_cont {L : Type} [Fintype L] {S : Stencil G L} {E : Engine B}
    (h : E.Assembled S) : Smooth E S := by
  intro Y Z p hp
  change Continuous ((fun r => E.pay ⟨S.ink B p.mask,r⟩) ∘ marker _ Z)
  refine (h.continuous_pay (valid_mask B hp)).comp ?_
  unfold marker Remote.tens
  fun_prop

-- As in Weigh
private theorem rate_match {X Y : Geo finiteKit} {J : Interaction X Y}
    (h : J.Law) (A) : rate Y A = rate X A := by
  trans J (warm (0 : State X A) 1) (warm 0 1)
  · rw [h.warm_left]; simp [h.zero_left, lon_warm]
  · rw [h.warm_right]; simp [h.zero_right, lon_warm]

theorem pipeline [Kit.AssemblyAPI] [Kit.SiteAPI] [Kit.InvoiceAPI]
    [ReplicaAPI] [FlipAPI] [EmHeatTheorem]
    (flow : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      [SecondCountableTopology G] [T2Space G]
      {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
      {K : Kit F}, K.Valid → K.engine.Flow) : Kit.LeastAPI where
  permit h ins pos tanks d := by
    have far := h.toBasic.far
    have asm := h.assembled ins d
    exact ⟨replica_permit (fun i p => (far i p).swap)
      (fun i p => rate_match (far i p).law)
      (flow h).push (h.invoice.pays d) asm.yields
      (principal asm.insertion) (pay_cont asm) pos tanks, asm.axisFresh⟩

end Least

end OAI.NumberTheory.Langlands.BlochKato
