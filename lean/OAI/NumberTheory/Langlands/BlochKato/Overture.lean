module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Pulpit
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Output
public import OAI.NumberTheory.Langlands.BlochKato.Iteration
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed.BackSource
import OAI.NumberTheory.Langlands.BlochKato.Engine.MirrorLaw
import OAI.NumberTheory.Langlands.BlochKato.Engine.Scoop
import OAI.NumberTheory.Langlands.BlochKato.Engine.Seance

/-!
# The output iteration theorem

Finishes replication given stage hypotheses (mechanical,
pulpit). Compare SW-R4.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Mark EN Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

theorem Engine.Fine.flip {E : Engine B} (h : E.Fine) (s : B.score.Sound) : E.flip.Fine :=
  letI := h.cone
  ⟨h.toSound.flip s,h.toClear.flip,h.split⟩

namespace Kit

variable [SecondCountableTopology G]
  [ReplicaAPI] [ReplicaInteractionAPI] [ReplicaFamilyAPI] [ReplicaGradesAPI] [HS.TraceAPI]
  [StabilizeAPI] [Fam.SweepAPI] [SiteAPI] [RepEyeAPI]

lemma Mechanical.fine {K : Kit F} (m : K.Mechanical) (k : K.Valid)
    (s : K.engine.Sonar) (d : PosReal) : (K.engine.repl d).Fine :=
  have h := k.backed m.core m.toInvoice m.eyes d
  { toWorks := (m.iterated d).works
    split := (m.iterated d).split.base
    energy := (h.source s.toSource).energy
    background := h.background s
    law_rel := h.repRel.law
    law_axis i _ _ := (h.repAxis i _).law
    law_ray hp _ hs := (h.repRay hp hs).law
    prism_rel := h.repRel.prism m.eyes.prism_rel
    prism_axis i _ _ := (h.repAxis i _).prism (m.eyes.prism_axis i _)
    prism_ray := h.prismatic s }

variable [Cart.FreeAPI] [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

theorem Pulpit.output {K : Kit F} (s : K.Pulpit) (m : K.Mechanical) (k : K.Valid) :
    K.Output :=
  have f := m.fine k (s.sonar k.cart)
  ⟨m,s.toSource.energy,f, fun d => (f d).flip k.score⟩

end Kit
end OAI.NumberTheory.Langlands.BlochKato
