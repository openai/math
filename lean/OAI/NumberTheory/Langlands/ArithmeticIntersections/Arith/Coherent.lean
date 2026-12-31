module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric

/-! # Coherence of the arithmetics in a limit or passage -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem Reg.coherent {S : Arith} (h : S.Reg) : Coherent S where
  complete := h.complete
  bounded := h.bound
  usc A := by
    refine upperSemicontinuous_iff.mpr fun X => upperSemicontinuousAt_iff.mpr fun y hy => ?_
    obtain ⟨c, hc, hcy⟩ := EReal.exists_between_coe_real hy
    obtain ⟨δ, hδ, hh⟩ := h.usc A X c hc
    exact Metric.eventually_nhds_iff.mpr
      ⟨δ, hδ, fun Y hd => (hh Y (by rwa [← Sb.dist_eq, dist_comm])).trans hcy⟩

theorem reg_of_coherent (S : Arith) [Coherent S] : S.Reg where
  complete := LengthComplete.complete
  bound := Coherent.bounded
  usc A X c hc := by
    have us := upperSemicontinuous_iff.mp (Coherent.usc A)
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
      (upperSemicontinuousAt_iff.mp (us X) _ hc)
    exact ⟨δ, hδ, fun _ hd => h (by rwa [dist_comm, Sb.dist_eq])⟩

variable {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith}

theorem Passage.coherent (p : Passage U R T) : Coherent T := p.reg.coherent

theorem Passage.coherent_src (p : Passage U R T) (i : I) : Coherent (R i) :=
  (p.reg_src i).coherent

variable {s : Map T L}

theorem ALim.coherent (l : ALim U R s) : Coherent T := l.reg.coherent

theorem ALim.coherent_wide (l : ALim U R s) : Coherent L := l.reg_wide.coherent

theorem ALim.coherent_src (l : ALim U R s) (i : I) : Coherent (R i) :=
  (l.reg_src i).coherent

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
