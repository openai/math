module

public import OAI.NumberTheory.Langlands.TwoSides
public import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Spaces admitting étale atlases: flat pullback of punctured density
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}

open ThinPatch

def Latticed (X : Space k) : Prop :=
  ∀ x : X.Pt, ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ X), Etale a ∧ x ∈ range (ptMap a)

namespace Latticed

open Langlands

lemma point_scheme [IsScheme Y] {a : Y ⟶ X} (ha : Etale a) {x} (h : x ∈ range (ptMap a)) :
    ∃ (A : CommAlgCat.{0} k) (b : Spec A ⟶ X), Etale b ∧ x ∈ range (ptMap b) := by
  obtain ⟨y,rfl⟩ := h
  obtain ⟨c,hc⟩ := Chart.cover y
  rw [← c.range_ptMap] at hc
  obtain ⟨z,rfl⟩ := hc
  exact ⟨_,_,c.openImm.etale.comp ha,z,ptMap_comp ..⟩

lemma of_rep (hx : Latticed X) {f : Y ⟶ X} (hf : Representable f) : Latticed Y := by
  intro y
  obtain ⟨_,a,ha,hy⟩ := hx (ptMap f y)
  have sq := pb.isPullback f a
  have := (hf.base sq).scheme
  exact point_scheme (ha.base sq.flip) (by rw [sq.range_ptMap]; exact hy)

lemma smaller (hx : Latticed X) {s : Set X.Pt} (hs : IsOpen s) {x} (x₀ : x ∈ s) :
    ∃ (A : CommAlgCat.{0} k) (a : Spec A ⟶ X),
      Etale a ∧ x ∈ range (ptMap a) ∧ range (ptMap a) ⊆ s := by
  obtain ⟨u,rfl⟩ := (range_ptMap_onSet s).symm.subset x₀
  have o := openImm_onSet hs
  obtain ⟨A,a,ha,q,rfl⟩ := hx.of_rep o.representable u
  refine ⟨A,_,ha.comp o.etale,⟨q,ptMap_comp ..⟩,?_⟩
  rintro _ ⟨p,rfl⟩
  rw [ptMap_comp]
  exact (range_ptMap_onSet _).subset ⟨_,rfl⟩

private lemma spec_dense (t : Param (Spec A)) (h : Dense (locus t))
    {g : Spec B ⟶ Spec A} (b : Flat g) :
    Dense (ptMap g ⁻¹' locus t) := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  have down : GeneralizingMap (primeMap φ) :=
    RingHom.Flat.generalizingMap_comap b.spec
  let i := toAway (t.val (𝟙 A))
  have eq : (ptSpec A).symm ⁻¹' locus t = range (primeMap i) := by
    rw [range_primeMap_toAway]
    ext p
    exact point_locus t (𝟙 A) _
  have d := h.preimage (ptSpec A).symm.isOpenMap
  rw [eq] at d
  intro y
  obtain ⟨p,rfl⟩ := (ptSpec B).symm.surjective y
  obtain ⟨I,hI,e⟩ := Ideal.exists_minimalPrimes_le (J := (primeMap φ p).asIdeal) bot_le
  let q : PrimeSpectrum A := ⟨I,hI.1.1⟩
  have hq : q ∈ range (primeMap i) :=
    (PrimeSpectrum.denseRange_comap_iff_minimalPrimes _).mp d _ hI
  obtain ⟨x,xp,xq⟩ := down ((q.le_iff_specializes _).mp e)
  refine (xp.map (ptSpec B).symm.continuous).mem_closed isClosed_closure
    (subset_closure ?_)
  rw [mem_preimage,ptMap_ptSpec_symm,xq]
  exact eq.symm.subset hq

lemma dense_punctured (hx : Latticed X) {t : Param X} (h : Dense (locus t))
    {f : Y ⟶ X} (b : Flat f) :
    Dense (ptMap f ⁻¹' locus t) := by
  intro y
  obtain ⟨A,a,ha,q⟩ := hx (ptMap f y)
  have sq := pb.isPullback f a
  obtain ⟨z,rfl⟩ := sq.range_ptMap.symm.subset q
  have r := b.base sq
  have := r.representable.scheme
  obtain ⟨c,hc⟩ := Chart.cover z
  rw [← c.range_ptMap] at hc
  obtain ⟨u,rfl⟩ := hc
  have g := ha.smooth
  have d := h.preimage (g.flat.isOpenMap g.locallyFinitePresentation)
  rw [← locus_over] at d
  have e := spec_dense _ d (c.openImm.etale.smooth.flat.comp r) u
  rw [locus_over] at e
  refine closure_minimal ?_
    ((isClosed_closure.preimage (continuous_ptMap _)).preimage (continuous_ptMap _)) e
  intro v hv
  apply subset_closure
  rw [mem_preimage,sq.pt_comm]
  rwa [mem_preimage,ptMap_comp] at hv

end Latticed
end OAI.NumberTheory.Langlands.AG
