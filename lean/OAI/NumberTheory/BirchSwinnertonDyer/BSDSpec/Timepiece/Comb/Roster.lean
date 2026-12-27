module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Separation

import Mathlib.MeasureTheory.Measure.Support

/-!
# Fresh probes on fresh pairs; abstract Signals assembly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def
open scoped RankMetric

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

open Set TopologicalSpace TopologicalSpace.SecondCountableTopology
variable {p : Nat.Primes}

/-- Countable separating probes on one scale. -/
theorem Probe.countable_separating (p : Nat.Primes) :
    ∃ s : Set Probe, s.Countable ∧ ∀ q q' : Phase p, q ≠ q' →
      ∃ Z ∈ s, q ∈ Probe.region Z p false ∧ q' ∈ Z.region p true := by
  let U (Z : Probe) := Z.region p false ×ˢ Z.region p true
  have ho (Z) : IsOpen (U Z) := (Z.isOpen_region p false).prod (Z.isOpen_region p true)
  obtain ⟨s,hs,e⟩ := isOpen_iUnion_countable U ho
  refine ⟨s,hs,fun q q' ne ↦ ?_⟩
  have h : (q,q') ∈ ⋃ i, U i := mem_iUnion.mpr (Probe.exists_separating ne)
  obtain ⟨Z,hZ,h⟩ := mem_iUnion₂.mp (e.ge h)
  exact ⟨Z,hZ,h⟩

variable {A : Type*} [Ring A]

structure Test (G : Grid A) where
  pair : G.Pair
  recipe : Probe

namespace Test

variable {G : Grid A}

def forecast (p : Nat.Primes) (t : Test G) := t.recipe.predict p t.pair

def Apart (t t' : Test G) := Disjoint (range t.pair.axis) (range t'.pair.axis)

lemma fresh (p : Nat.Primes) (k : G.Kind) :
    ∃ s : Set (Test G), s.Countable ∧ s.Pairwise Apart ∧
      ∀ P : Set G.Axis, P.Finite →
        Separating (forecast p) {t ∈ s | Disjoint P (range t.pair.axis)} := by
  obtain ⟨u,hu,sep⟩ := Probe.countable_separating p
  have := hu.to_subtype
  have := G.infinite
  let e : ((u × ℕ) × Bool) ↪ G.Axis :=
    (nonempty_embedding_nat _).some.trans (Infinite.natEmbedding _)
  let pair (i : u × ℕ) : G.Pair :=
    ⟨⟨fun b ↦ e (i,b), fun _ _ h ↦ (Prod.mk.inj (e.injective h)).2⟩, fun _ ↦ k⟩
  let test (i : u × ℕ) : Test G := ⟨pair i,i.1⟩
  refine ⟨range test, countable_range _, ?_, fun P hP q q' ne ↦ ?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    rw [Apart, Set.disjoint_left]
    rintro _ ⟨b,rfl⟩ ⟨c,hc⟩
    exact h (congrArg _ (Prod.mk.inj (e.injective hc)).1.symm)
  · let c := phase p (G.size k)
    obtain ⟨Z,hZ,hq,hq'⟩ := sep (q-c) (q'-c) (sub_left_injective.ne ne)
    obtain ⟨n,hn⟩ := ((hP.preimage e.injective.injOn).image (fun i ↦ i.1.2)).exists_notMem
    let i : u × ℕ := (⟨Z,hZ⟩,n)
    refine ⟨test i, ⟨mem_range_self _, Set.disjoint_left.mpr ?_⟩, false, ?_⟩
    · rintro _ h ⟨b,rfl⟩
      exact hn ⟨(i,b),h,rfl⟩
    · simp only [forecast, Probe.predict, Grid.Frame.track, G.scale_rail, _root_.Set.mem_ofPred]
      exact ⟨hq,hq'⟩

theorem spin [Length.Complete C] (k : G.Kind) {z : Test G → End X}
    (compat : ∀ s : Set (Test G), s.Finite → s.Pairwise Apart → Compatible z (forecast p) s)
    (hc : ∀ t t', Apart t t' → Commute (z t) (z t')) :
    ∃ S : Spin len p X, ∀ t, S.Reads (z t) (forecast p t) := by
  obtain ⟨s,hs,hw,sep⟩ := fresh p k
  refine Spin.exists_all Apart compat (fun t => t.recipe.isOpen_predict _ _) hc hs hw
    ((sep ∅ finite_empty).mono fun _ h => h.1) ?_
  exact fun t ↦ (sep _ (finite_range t.pair.axis)).mono fun _ h => ⟨h.1,h.2,h.2.symm⟩

theorem separating (p : Nat.Primes) (k : G.Kind)
    {P : Set G.Axis} (hP : P.Finite) :
    Separating (forecast p) {t : Test G | Disjoint P (range t.pair.axis)} := by
  obtain ⟨_,_,_,sep⟩ := fresh p k
  exact (sep _ hP).mono fun _ h => h.2

def run [Calculus A] (W : Weft G) (t : Test G) : A := t.recipe.run W t.pair

end Test

variable [Length.Complete C] [Calculus (End X)] {G : Grid (End X)} {W : Weft G}

open MeasureTheory in
lemma Spin.concentration (S : Spin len p X) (P : G.Pair) (q : Phase p)
    (hr : ∀ Z : Probe, S.Reads (Z.run W P) (Z.predict p P)) :
    S.proj {q} = 1 ↔ Approves p W P q := by
  let E := S.toEvents
  change E {q} = _ ↔ _
  rw [← E.mem_ae_iff (measurableSet_singleton _)]
  constructor
  · intro h Z b hb
    have h' : S.proj (Z.predict p P b) = 1 :=
      (E.mem_ae_iff (Z.isOpen_predict p P b).measurableSet).mp
        (mem_of_superset h (singleton_subset_iff.mpr hb))
    simpa [h'] using ((hr Z).2 b).2
  intro ha
  have em : MeasureTheory.ae E.measure = E.ae := S.isCountablyAdditive.ae_measure
  rw [← em]
  apply mem_of_superset Measure.support_mem_ae
  intro x hx
  by_contra ne
  obtain ⟨Z,hx',hq⟩ := Probe.separates P (show x ≠ q from ne)
  have hu := (unit_opposite_iff _ _).mp (ha Z true hq)
  have hz := ((S.reads_iff _ _).mp (hr Z)).2 (!true)
  rw [live_of_unit hu, one_mul] at hz
  have ho := Z.isOpen_predict p P false
  have hc := (E.compl_mem_ae_iff ho.measurableSet).mpr hz
  rw [← em, MeasureTheory.mem_ae_iff, compl_compl] at hc
  exact ((Measure.mem_support_iff_forall _).mp hx _ (ho.mem_nhds hx')).ne' hc

theorem exists_signals (k : G.Kind)
    (compat : ∀ s : Set (Test G), s.Finite → s.Pairwise Test.Apart →
      Compatible (Test.run W) (Test.forecast p) s)
    (support : ∀ t : Test G, t.run W ∈ G.reg (Finset.univ.map t.pair.axis))
    (transitive : ∀ q, W.TransitiveAt p q → ∀ P, Approves p W P q) :
    ∃ S : Spin len p X, Signals W S := by
  have hc {P : Finset G.Axis} {x} (hx : x ∈ G.reg P)
      (t : Test G) (ht : Disjoint (P : Set G.Axis) (range t.pair.axis)) :
      Commute x (t.run W) :=
    G.commute (by rwa [← Finset.disjoint_coe, Finset.coe_map, Finset.coe_univ, image_univ]) _ hx _ (support t)
  obtain ⟨S,h⟩ := Test.spin k compat (fun t t' d ↦
    hc (support t) t' (by rw [Finset.coe_map, Finset.coe_univ, image_univ]; exact d))
  have cen {P : Set G.Axis} (hP : P.Finite) {x : End X}
      (hx : ∀ t : Test G, Disjoint P (range t.pair.axis) → Commute x (t.run W)) :
      S.toEvents.CommutesWith x :=
    Spin.central (Test.separating p k hP) (fun t _ ↦ t.recipe.isOpen_predict _ _) (fun t _ ↦ h t) hx
  have hr (P : G.Pair) (Z : Probe) : S.Reads (Z.run W P) (Z.predict p P) := h ⟨P,Z⟩
  refine ⟨S, {
    central := fun s P _ hx => cen P.finite_toSet (hc hx) s
    bicommutant := fun s _ hx => cen finite_empty (fun t _ => hx _ _ (support t)) s
    reads := hr
    open_prediction := fun P Z => Z.isOpen_predict p P
    separates := fun P _ _ => Probe.separates P
    concentration := fun P q => S.concentration P q (hr P)
    transitive := ?_
    lifts := ?_
    determination := determinacy p
  }⟩
  · intro q hq
    have := G.infinite
    let P : G.Pair := ⟨(nonempty_embedding_nat Bool).some.trans (Infinite.natEmbedding _), fun _ ↦ k⟩
    exact (S.concentration P q (hr P)).mpr (transitive q hq P)
  · intro Y f hf z hz hcz
    let w (t : Test G) := z t.pair t.recipe
    obtain ⟨T,hT⟩ := Test.spin (z := w) (p := p) k
      (fun s hs ds ↦ (compat s hs ds).lift hf (fun t _ ↦ hz _ _))
      (fun t t' d ↦ hcz _ _ d _ _)
    exact ⟨T, fun P Z ↦ hT ⟨P,Z⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
