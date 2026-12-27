module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Puncture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Coords

/-!
# Coordinate plaques for SNC geometry

A `D.Plaque` is an affine chart with coordinates (test-point tangent space
criterion), some boundary components missing the chart and the rest cut out
within the chart by designated coordinates. We use a flexible form to enable
changing base, selecting components, and cutting subplaques.

Covering follows from the adapted étale charts of `CrossAt`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace Boundary

variable (D : Boundary X)

/-- SNC coordinate plaque. -/
structure Plaque where
  c : X.space.AffChart
  ι : Type
  [fintype : Fintype ι]
  [linearOrder : LinearOrder ι]
  z : ι → c.S
  coord : c.IsCoord z
  active : Finset D.I
  slot : active ↪ ι
  zero_iff {S : Type} [CommRing S] {a : R →+* S} {x : X.space.pt a} (hx : c.contains x)
      (i : active) :
    (D.cut i).Zero x ↔ c.coord (z (slot i)) x = 0
  inactive {S : Type} [CommRing S] {a : R →+* S} {x : X.space.pt a} (hx : c.contains x)
      {i : D.I} (hi : i ∉ active) : (D.cut i).Good x

namespace Plaque

attribute [instance] fintype linearOrder

variable {D} (p : D.Plaque)

/-- The plaque contains x and exactly the active components meet x. -/
structure Based (x : X.space.All) : Prop where
  mem : x ∈ p.c.region
  through (i : p.active) : (D.cut i).Zero x.pt

def coordFn (i : p.ι) : X.space.All → ℂ := p.c.value (p.z i)

open scoped Classical in
def param (i : D.I) : p.c.S :=
  if h : i ∈ p.active then p.z (p.slot ⟨i,h⟩) else 1

/-- Boundary equation, including all components (inactive: parameter 1);
extended outside the chart by zero. -/
def eqn (i : D.I) : X.space.All → ℂ := p.c.value (p.param i)

lemma param_of_mem {i : D.I} (h : i ∈ p.active) : p.param i = p.z (p.slot ⟨i,h⟩) :=
  _root_.dite_eq_left h
lemma param_of_notMem {i : D.I} (h : i ∉ p.active) : p.param i = 1 := _root_.dite_eq_right h

lemma eqn_slot (i : p.active) : p.eqn i = p.coordFn (p.slot i) :=
  congrArg p.c.value (p.param_of_mem i.property)

section
variable {a : R →+* S} {x : X.space.pt a} {i : D.I}

lemma mem_active [Nontrivial S] (hx : p.c.contains x) (hi : (D.cut i).Zero x) :
    i ∈ p.active := by
  by_contra h
  exact (p.inactive hx h).not_zero hi

lemma zero_param (hx : p.c.contains x) (i : D.I) :
    (D.cut i).Zero x ↔ p.c.coord (p.param i) x = 0 := by
  by_cases h : i ∈ p.active
  · rw [p.param_of_mem h]
    exact p.zero_iff hx ⟨i,h⟩
  rw [p.param_of_notMem h, p.c.coord_of_contains hx, map_one]
  rcases subsingleton_or_nontrivial S with hS|hS
  · have := Module.subsingleton S ((D.cut i).L.fiber x)
    exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · exact iff_of_false (p.inactive hx h).not_zero one_ne_zero

end

section
variable {x : X.space.All}

lemma eqn_one (hx : x ∈ p.c.region) {i : D.I} (h : i ∉ p.active) :
    p.eqn i x = 1 := by rw [eqn, param_of_notMem _ h]; exact p.c.value_one hx

lemma zero_eqn (hx : x ∈ p.c.region) (i : D.I) :
    (D.cut i).Zero x.pt ↔ p.eqn i x = 0 :=
  p.zero_param hx i

lemma good_eqn (hx : x ∈ p.c.region) (i : D.I) :
    (D.cut i).Good x.pt ↔ p.eqn i x ≠ 0 := by rw [Cut.field, p.zero_eqn hx]

lemma mem_inner (hx : x ∈ p.c.region) :
    x ∈ D.Inner ↔ ∀ i, p.eqn i x ≠ 0 :=
  forall_congr' fun i => p.good_eqn hx i

lemma mem_inner_iff (hx : x ∈ p.c.region) :
    x ∈ D.Inner ↔ ∀ i : p.active, p.coordFn (p.slot i) x ≠ 0 := by
  rw [mem_inner p hx]
  simp only [← eqn_slot]
  refine ⟨fun h i => h _, fun h i => ?_⟩
  by_cases hi : i ∈ p.active
  · exact h ⟨i,hi⟩
  · rw [p.eqn_one hx hi]
    exact one_ne_zero

lemma coord_algAt (hx : x ∈ p.c.region) (i : p.ι) :
    Sch.AlgAt (p.coordFn i) x := p.c.algAt hx _

lemma clears (hx : x ∈ p.c.region) (i : D.I) : D.Clears (p.eqn i) x where
  algAt := p.c.algAt hx _
  nonzero := (D.eventually_punct .alg).mpr <| (p.c.region_mem hx).mono fun _ hy h =>
    (p.mem_inner hy).mp h i

variable {p}

lemma Based.active_iff (h : p.Based x) (i : D.I) :
    i ∈ p.active ↔ (D.cut i).Zero x.pt :=
  ⟨fun hi => h.through ⟨i,hi⟩, p.mem_active h.mem⟩

lemma Based.eqn_zero (h : p.Based x) {i : D.I} (hi : i ∈ p.active) : p.eqn i x = 0 :=
  (p.zero_eqn h.mem i).mp (h.through ⟨i,hi⟩)

lemma Based.coord_zero (h : p.Based x) (i : p.active) : p.coordFn (p.slot i) x = 0 := by
  rw [← eqn_slot]; exact h.eqn_zero i.property

end

section
variable {s : Set D.I}

/-- Turn an adapted étale coordinate chart into a plaque. -/
@[instance_reducible]
def ofChart (c : Cut.Chart D.cut s) : D.Plaque where
  c := c.A
  ι := Fin (Nat.card (s ⊕ Fin c.n))
  z := c.t ∘ (Finite.equivFin _).symm
  coord := (Sch.AffChart.isCoord_of_etale c.etale).reindex _
  active := s.toFinite.toFinset
  slot := ⟨fun i => Finite.equivFin _ (.inl ⟨i, s.toFinite.mem_toFinset.mp i.property⟩),
    fun _ _ e => Subtype.ext (congrArg (fun i : s => i.val)
      (Sum.inl.inj ((Finite.equivFin _).injective e)))⟩
  zero_iff hx i := by
    rw [Function.comp_apply, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
    exact (D.cut i).zero_coord (c.frame i) hx
  inactive hx _ hi := c.good_pt hx _ (fun h => hi (s.toFinite.mem_toFinset.mpr h))

lemma mem_active_ofChart (c : Cut.Chart D.cut s) (i : D.I) :
    i ∈ (ofChart c).active ↔ i ∈ s :=
  s.toFinite.mem_toFinset

lemma param_ofChart (c : Cut.Chart D.cut s) {i : D.I} (hi : i ∈ s) :
    (ofChart c).param i = (D.cut i).equation (c.frame i) := by
  let j : (ofChart c).active := ⟨i,(mem_active_ofChart c i).mpr hi⟩
  rw [(ofChart c).param_of_mem j.property]
  change c.t ((Finite.equivFin _).symm (Finite.equivFin _ (.inl ⟨i,hi⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end

end Plaque

lemma exists_plaque_le {x : X.space.All} {V : X.space.scheme.left.Opens} (hx : x.support ∈ V) :
    ∃ p : D.Plaque, p.Based x ∧ p.c.opens ≤ V := by
  obtain ⟨c, hc, h⟩ := (D.cross.atPt x.pt).exists_etale_chart_le hx
  exact ⟨.ofChart c, ⟨hc, fun i =>
    (Plaque.mem_active_ofChart c i).mp i.property⟩, h⟩

lemma exists_plaque (x : X.space.All) : ∃ p : D.Plaque, p.Based x :=
  let ⟨p,h,_⟩ := D.exists_plaque_le (x := x) (V := ⊤) trivial
  ⟨p,h⟩

lemma exists_plaque_nhds {x : X.space.All} {U : Set X.space.All} (h : U ∈ 𝓝 x) :
    ∃ p : D.Plaque, p.Based x ∧ p.c.region ⊆ U := by
  obtain ⟨V,hx,hh⟩ := x.nhds_support h
  obtain ⟨p,hp,h⟩ := D.exists_plaque_le hx
  exact ⟨p,hp,fun _ hy => hh _ (h ((p.c.mem_region' _).mp hy))⟩

namespace Plaque

variable {D} (p : D.Plaque)

/-- With no boundary, an affine chart with coordinates suffices. -/
@[instance_reducible]
def plain {ι : Type} [Fintype ι] [LinearOrder ι]
    {c : X.space.AffChart} {z : ι → c.S} (hz : c.IsCoord z) :
    (none X).Plaque where
  c := c
  ι := ι
  z := z
  coord := hz
  active := ∅
  slot := Function.Embedding.ofIsEmpty
  zero_iff _ i := (i.val : Empty).elim
  inactive _ i := (i : Empty).elim

section BaseChange

variable (a : R →+* S)

@[instance_reducible]
def bc : (D.bc a).Plaque where
  c := p.c.bc a
  ι := p.ι
  z := p.c.bcMap a ∘ p.z
  coord := p.coord.bc a
  active := p.active
  slot := p.slot
  zero_iff hx i := by
    rw [Function.comp_apply, p.c.bc_coord]
    exact p.zero_iff ((p.c.bc_contains a _).mp hx) i
  inactive hx _ hi := p.inactive ((p.c.bc_contains a _).mp hx) hi

lemma bc_region :
    (p.bc a).c.region = X.space.allProj a ⁻¹' p.c.region :=
  p.c.bc_region _

lemma bc_based (x : (X.bc a).space.All) :
    (p.bc a).Based x ↔ p.Based (X.space.allProj a x) :=
  ⟨fun h => ⟨(Set.ext_iff.mp (p.bc_region a) x).mp h.mem, h.through⟩,
    fun h => ⟨(Set.ext_iff.mp (p.bc_region a) x).mpr h.mem, h.through⟩⟩

lemma bc_coordFn (i : p.ι) :
    (p.bc a).coordFn i = p.coordFn i ∘ X.space.allProj a :=
  p.c.bc_value a _

lemma bc_param (i : D.I) :
    (p.bc a).param i = p.c.bcMap a (p.param i) := by
  by_cases h : i ∈ p.active
  · rw [(p.bc a).param_of_mem h, p.param_of_mem h]; rfl
  · rw [(p.bc a).param_of_notMem h, p.param_of_notMem h, map_one]

lemma bc_eqn (i : D.I) :
    (p.bc a).eqn i = p.eqn i ∘ X.space.allProj a := by
  rw [eqn, bc_param]
  exact p.c.bc_value a _

end BaseChange

section Shrink
variable {c : X.space.AffChart} (h : c ≤ p.c)

@[instance_reducible]
def shrink (h : c ≤ p.c) : D.Plaque where
  c := c
  ι := p.ι
  z := p.c.res h ∘ p.z
  coord := p.coord.shrink h
  active := p.active
  slot := p.slot
  zero_iff hx i := by
    have hm : c.MapsTo (𝟙 X.space) p.c := h
    exact (p.zero_iff (hm.contains hx) i).trans (by rw [hm.coord hx]; exact Iff.rfl)
  inactive hx _ hi := p.inactive (Sch.AffChart.contains_mono h hx) hi

lemma shrink_coordFn (i : p.ι) {x : X.space.All} (hx : x ∈ c.region) :
    (p.shrink h).coordFn i x = p.coordFn i x :=
  p.c.value_res h _ hx

lemma shrink_param (i : D.I) :
    (p.shrink h).param i = p.c.res h (p.param i) := by
  by_cases hi : i ∈ p.active
  · rw [(p.shrink h).param_of_mem hi, p.param_of_mem hi]; rfl
  · rw [(p.shrink h).param_of_notMem hi, p.param_of_notMem hi, map_one]

lemma shrink_eqn (i : D.I) {x : X.space.All} (hx : x ∈ c.region) :
    (p.shrink h).eqn i x = p.eqn i x := by
  rw [eqn, shrink_param]; exact p.c.value_res h _ hx

end Shrink

end Plaque
end Boundary

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
