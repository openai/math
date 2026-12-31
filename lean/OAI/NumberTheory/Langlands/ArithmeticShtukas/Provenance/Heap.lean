module

public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
A sample on a family of venues: generator images up to
isomorphism of graphs; limiting phase fares at each probe.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications Lab DG _root_.CategoryTheory _root_.Filter Topology

variable {I ι : Type} {U : UFrame I} {L : Lab ι}

/-- Bounded ultraproduct defining this target. -/
abbrev heap (U : UFrame I) (A : I → Venue L) :=
  (Catalog.family U A).bup

variable {A : I → Venue L} {V : Venue L} {G : Graph}

/-- Limit of fares at every gauge, through representatives.
Plus actual image of a graph of seeds, including edges,
also via representatives. -/
structure RecordsGraphs (x : G.Rep V.C.Obj) (y : ∀ i, G.Rep (A i).C.Obj)
    (f : V.C ⟶ (heap U A).cat) : Prop where
  limit {z} : z ∈ L.tube → ∀ (X) (u : (heap U A).pre.Obj), ((heap U A).ob u ≅ f.obj X) →
    Tendsto (fun i => ((A i).P.price z).fare (u.1 i)) U.f
      (𝓝 ((V.P.price z).fare X))
  images : ∃ z, Glimmers U.f y z ∧ (heap U A).Issues z (x.post f.h)

variable [BookLaw] {d : ℕ} (ok : (Catalog.family U A).Stock d)
include ok

lemma heap_valid : (heap U A).Valid :=
  ok.inPrint.valid

omit [BookLaw] in
lemma heap_gauge [Price.InitialAPI] {z} (hz : z ∈ L.tube) :
    (heap U A).MatchesNow (fun i => (A i).P.price z) :=
  ok.inPrint.family_matches hz

private lemma readings {z} (hz : z ∈ L.tube) (u : (heap U A).pre.Obj)
    {Y} (e : (heap U A).ob u ≅ Y) :
    Tendsto (fun i => ((A i).P.price z).fare (u.1 i)) U.f
      (𝓝 ((Catalog.family U A).book.P.fare z Y)) := by
  have o := ok.inPrint
  rw [o.bench.fare_eq hz, ← Price.fare_iso _ e, ← o.bench.fare_eq hz]
  exact (o.fare (L.tube_subset_ctube hz) u).congr' (ok.lot.mono fun _ b =>
    (Catalog.bid_family ..).trans (b.bench.fare_eq hz _))

theorem records_iff {e : ℕ} (v : V.P.Bench e)
    {x : G.Rep V.C.Obj} {y : ∀ i, G.Rep (A i).C.Obj} {f : V.C ⟶ (heap U A).cat}
    {Y} (i : (heap U A).Issues y Y) :
    RecordsGraphs x y f ↔ (Catalog.family U A).Echoes V x y f := by
  have := ok.finite
  constructor
  · intro h
    obtain ⟨z,t,u⟩ := h.images
    have images := i.iso (fun _ => ⟨Iso.refl _⟩) (i.glimmers u (heap_valid ok) ok.inPrint.thin t)
    refine ⟨Venue.Passport.extend v ok.inPrint.bench (Route.enters_id L).toSafe
      (fun z hz => ⟨one_pos, fun X => ?_⟩), images⟩
    obtain ⟨u,⟨g⟩⟩ := (heap_valid ok).exists_rep (f.obj X)
    rw [one_smul,v.fare_eq hz]
    exact tendsto_nhds_unique (readings ok hz u g) (h.limit hz X u g)
  · intro h
    refine ⟨fun {z} hz X u g => ?_, y, .refl, h.issues⟩
    have eq := (h.toPassport.open_quotes hz).fare X
    rw [one_smul] at eq
    rw [← v.fare_eq hz, ← eq]
    exact readings ok hz u g

/-- A complete price here for which all limiting fares are read. -/
lemma heap_price {z} (hz : z ∈ L.tube) :
    ((Catalog.family U A).book.P.price z).Complete ∧
      ∀ (u : (heap U A).pre.Obj) {Y}, ((heap U A).ob u ≅ Y) →
        Tendsto (fun i => ((A i).P.price z).fare (u.1 i)) U.f
          (𝓝 (((Catalog.family U A).book.P.price z).fare Y)) := by
  refine ⟨ok.inPrint.complete hz,fun u Y e => ?_⟩
  rw [← ok.inPrint.bench.fare_eq hz]
  exact readings ok hz u e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
