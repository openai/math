module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Plaque
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Attach

/-!
# Selecting, tracing and deleting components

* `D.Picks s B`: B selects cuts indexed by s among D, up to reindexing.
* `E.Traces B u`: E is pullback of B along u, up to reindexing.
* `D.Face J B u E`: B deletes cuts indexed by J among D;
  u is the closed J-stratum,
  E traces B there. Thus D has E as a face.
* `D.Sheds i B u E`: singleton specialization.

Also plaque on selected boundary.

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

/-- B selects the cuts s among D. -/
def Picks (D : Boundary X) (s : Set D.I) (B : Boundary X) : Prop :=
  ∃ f : B.I ↪ D.I, Set.range f = s ∧ ∀ i, B.cut i = D.cut (f i)

/-- E traces the boundary B on Y. -/
def Traces (E : Boundary Y) (B : Boundary X) (u : Y ⟶ X) : Prop :=
  ∃ e : E.I ≃ B.I, ∀ i, E.cut i = (B.cut (e i)).pull u.hom

/-- D has a face: B remaining cuts, u inclusion of locus cut by J,
E tracing B there. -/
structure Face (D : Boundary X) (J : Finset D.I) (B : Boundary X)
    (u : Y ⟶ X) (E : Boundary Y) : Prop where
  picks : D.Picks (J : Set D.I)ᶜ B
  cutBy : Cut.CutBy (fun i : J => D.cut i) u.hom
  traces : E.Traces B u

abbrev Sheds (D : Boundary X) (i : D.I) (B : Boundary X)
    (u : Y ⟶ X) (E : Boundary Y) : Prop :=
  D.Face {i} B u E

variable {D A B : Boundary X} {s t : Set D.I}
variable {u : Y ⟶ X} {E : Boundary Y} {a : R →+* S}

namespace Picks

lemma refl (D : Boundary X) : D.Picks Set.univ D :=
  ⟨.refl _, Set.range_id, fun _ => rfl⟩

lemma sub (D : Boundary X) (s : Set D.I) : D.Picks s (D.sub s) :=
  ⟨⟨Subtype.val,Subtype.val_injective⟩, Subtype.range_val, fun _ => rfl⟩

lemma empty (D : Boundary X) : D.Picks ∅ (none X) :=
  have : IsEmpty (none X).I := inferInstanceAs (IsEmpty Empty)
  ⟨.ofIsEmpty, Set.range_eq_empty _, fun i => (i : Empty).elim⟩

variable (h : D.Picks s B)

def idx : B.I ↪ D.I := h.choose

lemma mem (i) : h.idx i ∈ s :=
  Set.mem_of_mem_of_subset (Set.mem_range_self _) h.choose_spec.1.subset

lemma hit {i : D.I} (hi : i ∈ s) : ∃ j, h.idx j = i :=
  h.choose_spec.1.symm.subset hi

lemma cut (i) : B.cut i = D.cut (h.idx i) :=
  h.choose_spec.2 _

include h

lemma good (x : X.space.pt a) :
    B.Good x ↔ ∀ i ∈ s, (D.cut i).Good x := by
  simp only [Good, h.cut]
  refine ⟨fun b i hi => ?_, fun k j => k _ (h.mem j)⟩
  obtain ⟨j,rfl⟩ := h.hit hi; exact b j

lemma maps : D.MapsTo B (𝟙 X) :=
  MapsTo.iff.mpr fun x g => (h.good x).mpr fun i _ => g i

lemma maps_of (k : D.Picks t A) (le : s ⊆ t) : A.MapsTo B (𝟙 X) :=
  MapsTo.iff.mpr fun x g => (h.good x).mpr fun i hi => (k.good x).mp g i (le hi)

lemma clears (p : D.Plaque) {x : X.space.All} (hx : x ∈ p.c.region)
    {i} (hi : i ∈ s) : B.Clears (p.eqn i) x where
  algAt := (p.clears hx i).algAt
  nonzero := (B.eventually_punct .alg).mpr <| (p.c.region_mem hx).mono fun _ k g =>
    (p.good_eqn k i).mp ((h.good _).mp g i hi)

end Picks

namespace Traces

lemma none (u : Y ⟶ X) : (none Y).Traces (none X) u :=
  ⟨.refl _,fun i => (i : Empty).elim⟩

lemma pull (k : B.PullOK u) : (B.pull u k).Traces B u :=
  ⟨.refl _, fun _ => rfl⟩

variable (h : E.Traces B u)

def idx : E.I ≃ B.I := h.choose

lemma cut (i) : E.cut i = (B.cut (h.idx i)).pull u.hom :=
  h.choose_spec _

include h

lemma good (y : Y.space.pt a) : E.Good y ↔ B.Good (u.hom.app _ y) := by
  simp only [Good, h.cut, Cut.pull_good]
  symm; exact h.idx.surjective.forall

lemma maps : E.MapsTo B u := MapsTo.iff.mpr fun y => (h.good y).mp

end Traces

lemma face (D : Boundary X) (J : Finset D.I) :
    D.Face J (D.sub (J : Set D.I)ᶜ) (D.stratumι J) (D.onStratum J) where
  picks := .sub ..
  cutBy := (D.sub J).cutBy
  traces := Traces.pull _

lemma Attach.sheds {c : Cut X.space} (g : Attach c B) :
    g.big.Sheds g.tip B g.ι g.trace where
  picks := by
    refine ⟨⟨Sum.inr,Sum.inr_injective⟩, Set.ext ?_, fun _ => rfl⟩
    intro i
    change (∃ j, Sum.inr j = i) ↔ i ∉ ({Sum.inl ()} : Finset (Unit ⊕ B.I))
    cases i <;> simp
    rfl
  cutBy := ⟨g.one.cutBy.mono, fun x => (g.one.cutBy.range x).trans
    ⟨fun h i => by
      rw [Finset.mem_singleton.mp i.property]; exact h (),
      fun h _ => h ⟨g.tip, Finset.mem_singleton_self _⟩⟩⟩
  traces := Traces.pull _

namespace Face

variable {J : Finset D.I} (h : D.Face J B u E)
include h

lemma maps : D.MapsTo B (𝟙 X) := h.picks.maps

lemma closed : IsClosedImmersion u.hom.scheme.left := h.cutBy.closed

lemma closed_map (v : View R) : IsClosedEmbedding (v.map u) :=
  have := h.closed
  v.isClosedEmbedding_map u

lemma range_map {v : View R} (x : v.site X) :
    x ∈ Set.range (v.map u) ↔ ∀ i ∈ J, (D.cut i).Zero (v.atPt x).pt := by
  rw [v.mem_range_map, u.hom.mem_range_allApp, h.cutBy.range]
  exact Subtype.forall

lemma zero_map {v : View R} (y : v.site Y) (i) (hi : i ∈ J) :
    (D.cut i).Zero (v.atPt (v.map u y)).pt :=
  (h.range_map _).mp (Set.mem_range_self _) i hi

lemma subset (p : D.Plaque) {v : View R} {y : v.site Y}
    (hx : v.atPt (v.map u y) ∈ p.c.region) :
    J ⊆ p.active :=
  fun i hi => p.mem_active hx (h.zero_map y i hi)

lemma range_based {p : D.Plaque} {v : View R} {x : v.site X}
    (hp : p.Based (v.atPt x)) :
    x ∈ Set.range (v.map u) ↔ J ⊆ p.active := by
  simp only [h.range_map, ← hp.active_iff]; rfl

end Face

namespace Plaque

variable (p : D.Plaque) (h : D.Picks s B)

/-- The same plaque, marking only the components of a selected sub-boundary. -/
@[instance_reducible]
def pick : B.Plaque where
  c := p.c
  ι := p.ι
  z := p.z
  coord := p.coord
  active := p.active.preimage h.idx h.idx.injective.injOn
  slot := {
    toFun := fun i => p.slot ⟨h.idx i, Finset.mem_preimage.mp i.property⟩
    inj' := fun _ _ e =>
      Subtype.ext (h.idx.injective (congrArg Subtype.val (p.slot.injective e)))
  }
  zero_iff hx i := by
    rw [h.cut]
    exact p.zero_iff hx ⟨_,Finset.mem_preimage.mp i.property⟩
  inactive hx i hi := by
    rw [h.cut]
    exact p.inactive hx (fun k => hi (Finset.mem_preimage.mpr k))

lemma pick_active (i : B.I) : i ∈ (p.pick h).active ↔ h.idx i ∈ p.active :=
  Finset.mem_preimage (hf := h.idx.injective.injOn)

lemma pick_eqn (i : B.I) : (p.pick h).eqn i = p.eqn (h.idx i) := by
  unfold eqn
  by_cases hi : i ∈ (p.pick h).active
  · rw [(p.pick h).param_of_mem hi, p.param_of_mem ((p.pick_active h _).mp hi)]
    rfl
  · rw [(p.pick h).param_of_notMem hi,
      p.param_of_notMem (fun k => hi ((p.pick_active h _).mpr k))]
    rfl

lemma pick_free {i : p.active} (hi : i.val ∉ s) :
    p.slot i ∉ Set.range (p.pick h).slot := by
  rintro ⟨j,e⟩
  have e' := p.slot.injective e
  subst i
  exact hi (h.mem _)

end Plaque
end Boundary
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
