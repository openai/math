module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-! Transport properties along isomorphisms. -/

public section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R}

lemma QC.of_equiv (h : M.QC) (e : M.Equiv N) : N.QC :=
  h.of_bijective e.toHom fun x => (e x).bijective

lemma FP.of_equiv (h : M.FP) (e : M.Equiv N) : N.FP :=
  h.of_bijective e.toHom fun x => (e x).bijective

lemma VB.of_equiv (h : M.VB) (e : M.Equiv N) : N.VB :=
  h.of_bijective e.toHom fun x => (e x).bijective

lemma Acyclic.of_equiv (h : M.Acyclic) (e : M.Equiv N) : N.Acyclic :=
  (acyclic_iff_of_bijective e.toHom fun x => (e x).bijective).mp h

end OAI.NumberTheory.Transcendence.ModSh
