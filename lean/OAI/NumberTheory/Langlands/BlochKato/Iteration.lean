module

public import OAI.NumberTheory.Langlands.BlochKato.Mechanical
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed.BackRecover
import OAI.NumberTheory.Langlands.BlochKato.Below

/-! # Mechanical iteration theorem -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato


open Section Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Engine

variable {E : Engine B} {d : PosReal}

lemma Backed.split [FlipAPI] (h : E.Backed d) : (E.repl d).SplitOK where
  base := FlipAPI.replica_split h.swap
  remote i p := FlipAPI.replica_split (h.swapRemote i p)
  site i a := FlipAPI.replica_split (h.swapSite i a)

lemma Backed.iterated [ReplicaAPI] [FlipAPI] [ReplicaInteractionAPI]
    [ReplicaFamilyAPI] [ReplicaGradesAPI] (h : E.Backed d) :
    E.Iterated d where
  rel := h.repRel
  axis := h.repAxis
  ray := h.repRay
  works := h.works
  split := h.split
  pays := h.pays
  cost hp _ hv := Pays.tendsto_cost h.pays hp hv
  recovers hp _ hv := h.recovers hp hv

end Engine

namespace Kit

variable {K : Kit F} [SecondCountableTopology G]
  [StabilizeAPI] [Fam.SweepAPI] [SiteAPI] [RepEyeAPI]

open _root_.MeasureTheory in
lemma Valid.backed (h : K.Valid) (hc : K.engine.CoreLaw) (hi : K.Invoice)
    (he : K.Eyes) (d) : K.engine.Backed d :=
  letI phase (p) : NeZero (phaseMeasure G p) := ⟨by
    intro e
    have v := phaseMeasure_univ G p
    rw [e, MeasureTheory.Measure.coe_zero, Pi.zero_apply] at v
    exact (ENNReal.ofReal_pos.mpr (logPrime_pos p)).ne v⟩
  letI leg (p) : NeZero (legMeasure G p) := by
    unfold legMeasure
    constructor
    rw [← Measure.measure_univ_ne_zero, ← Set.univ_prod_univ, Measure.prod_prod,
      phaseMeasure_univ]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (logPrime_pos p)).ne'
      (ENNReal.ofReal_pos.mpr (logPrime_pos p)).ne'
  letI := h.cart.cone
  {
    toCoreLaw := hc
    swap := h.cart.swap
    swapRemote i p := (h.far i p).swap
    swapSite i a := (h.site i a).swap
    pays := hi.pays d
    repRel := RepEyeAPI.repLaw he.rel d
    repAxis i p := RepEyeAPI.repLaw (he.axis i p) d
    repRay hp _ hs := RepEyeAPI.repLaw (he.ray hp hs) d
  }

end Kit
end OAI.NumberTheory.Langlands.BlochKato
