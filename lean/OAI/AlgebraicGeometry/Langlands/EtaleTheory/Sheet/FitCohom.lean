module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet.LiftLaurent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.SplitRoot

/-! # Consequences of fitting -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet

open CategoryTheory NumberTheory.Langlands.AG Space PrimeSpectrum

variable {U : Spc} {s t w : Sheet U}

private def Marker (S : Set U.Pt) (s : Sheet U) (e : s.A) : Prop :=
  IsIdempotentElem e ∧ (ptSpec (aff s.A)).symm ⁻¹' (ptMap s.u ⁻¹' S) = basicOpen e

private lemma marker (s : Sheet U) {S : Set U.Pt} (h : IsClopen S) :
    ∃! e, Marker S s e :=
  existsUnique_idempotent_basicOpen_eq_of_isClopen
    ((h.preimage (continuous_ptMap _)).preimage (ptSpec _).symm.continuous)

private lemma Marker.link {S : Set U.Pt} {e} (m : Marker S s e) (i : Link s t) :
    Marker S t (i.hom e) := by
  refine ⟨m.1.map _,Set.ext fun p => ?_⟩
  change ptMap t.u _ ∈ S ↔ _
  rw [← i.eqn,ptMap_comp,sp_eq_ofRingMap,ptMap_ptSpec_symm]
  exact Set.ext_iff.mp m.2 _

private lemma Marker.no {S : Set U.Pt} (m : Marker S s 0) {p}
    (h : p ∈ Set.range (ptMap s.u)) : p ∉ S := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨q,rfl⟩ := (ptSpec _).symm.surjective q
  intro k
  exact ((Set.ext_iff.mp m.2 q).mp k) q.asIdeal.zero_mem

private lemma Marker.yes {S : Set U.Pt} (m : Marker S s 1) {p}
    (h : p ∈ Set.range (ptMap s.u)) : p ∈ S := by
  obtain ⟨q,rfl⟩ := h
  obtain ⟨q,rfl⟩ := (ptSpec _).symm.surjective q
  exact (Set.ext_iff.mp m.2 q).mpr (by simp)

variable {i : Link s w} {j : Link t w} {n : ℕ}

public theorem Cover.preconnected (h : Cover s t) (fit : Fitting i.hom j.hom n) :
    PreconnectedSpace U.Pt := by
  rw [preconnectedSpace_iff_clopen]
  intro S hs
  obtain ⟨x,m,_⟩ := marker s hs
  obtain ⟨y,l,_⟩ := marker t hs
  rcases fit.connected x y ((sq _).trans m.1) ((sq _).trans l.1)
      ((marker _ hs).unique (m.link i) (l.link j)) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (Set.eq_empty_iff_forall_notMem.mpr fun p => (h.points p).elim m.no l.no)
  · exact .inr (Set.eq_univ_iff_forall.mpr fun p => (h.points p).elim m.yes l.yes)

variable [Concrete]

public lemma Cover.binary (h : Cover s t) : etale.Binary s.u t.u :=
  ⟨Site.Spatial.chart s.op,Site.Spatial.chart t.op, s.mono,t.mono,
    fun p => (h.points p.loc).imp
      (etale.map_lift (Site.Spatial.chart s.op) p)
      (etale.map_lift (Site.Spatial.chart t.op) p)⟩

public lemma Cover.zero [NeZero n]
    (h : Cover s t) (o : Overlap i j) (fit : Fitting i.hom j.hom n)
    (unit : InvertibleOn U n) (x : (Mu U n).H 1)
    (l : (Mu U n).pullH s.u 1 x = 0) (r : (Mu U n).pullH t.u 1 x = 0) :
    x = 0 :=
  Mu.zero_of_split unit h.binary o.square fit.split x l r

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet
