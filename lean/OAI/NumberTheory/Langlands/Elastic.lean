module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Canonical
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
import OAI.NumberTheory.Langlands.LatticeModifications.Grant
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Removing duplicate or zero generators -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph.Rep

open _root_.CategoryTheory

variable {G H : Graph} {C : Type} [Category* C] [Preadditive C]
  {X Y : G.Rep C} {u : Map H G}

theorem Resolves.replace (h : X.Resolves u) (a : X ≅ Y) :
    Y.Resolves u := by
  let q := isoAt a
  constructor
  · intro i
    obtain ⟨j,p,s⟩ := h.cover i
    exact ⟨j,(q _).symm ≪≫ p ≪≫ q i,s.iso a⟩
  · intro i j f r
    have t := (h.full (r.iso a.symm)).iso (isoPre a u)
    change (Y.pre u).Span ((q _).inv ≫ ((q _).hom ≫ f ≫ (q _).inv) ≫ (q _).hom) at t
    simpa using t

end OAI.NumberTheory.Langlands.DG.Graph.Rep

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Licence

open _root_.CategoryTheory Limits DG

/-- A subgraph given by an edge predicate. -/
structure Listens (G : Graph) where
  atEdge {i j} (e : G.edge i j) : Prop

namespace Listens

variable {G : Graph} (l : Listens G)

abbrev sub : Graph := ⟨G.Obj, fun i j => {e : G.edge i j // l.atEdge e}⟩

abbrev submap : Graph.Map l.sub G := ⟨(fun i => i), fun e => e.val⟩

variable {C : DGCat.{0}} {g : G.Rep C.Obj}

/-- Covers the nonzero generator-edge actions in a given representation. -/
def Hears (g : G.Rep C.Obj) : Prop :=
  ∀ {i j} (e : G.edge i j), g.map e = 0 ∨
    ∃ e' : G.edge i j, l.atEdge e' ∧ g.map e = g.map e'

variable {l}

theorem Hears.resolves (h : l.Hears g) : g.Resolves l.submap := by
  apply g.resolves_of l.submap (fun i => i) (fun _ => Iso.refl _)
    (fun _ => .id _) (fun _ => .id _)
  intro i j e
  rw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
  rcases h e with t|⟨e,p,t⟩
  · rw [t]
    exact .zero
  · rw [t]
    exact Graph.Rep.Span.edge (X := g.pre l.submap) (i := i) (j := j) ⟨e,p⟩

end Listens

theorem Canonical.push {ι : Type} [Fintype ι] {d : ι → ℕ} {S : Test ι} {G : Graph}
    {M : Metal} {R : Roll G S.Packet M.C.Obj} {m : Seal.Mode}
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {p : (ι → ℂ) → Price C.triCat} {q : (ι → ℂ) → Price D.triCat}
    {g : G.Rep C.Obj} {h : G.Rep D.Obj}
    (k : Canonical d S G M R m C p g)
    {f : C ⟶ D} [IsIso f] (r : ∀ ⦃z⦄, z ∈ Probe.upper → f.Shows (p z) (q z) 1)
    (u : Nonempty (g.post f.h ≅ h)) :
    Canonical d S G M R m D q h := by
  apply k.of_iso (asIso f).symm
  · intro z hz
    apply DMap.shows_one.mp
    apply DMap.shows_of_trans (r hz)
    rw [show (asIso f).symm.hom = inv f from rfl, IsIso.inv_hom_id, one_mul]
    exact .refl _
  · exact ⟨Graph.Rep.isoPost u.some.symm (inv f).h ≪≫ g.postIso (DMap.hUnit f).symm⟩


variable {ι : Type} [Fintype ι]

/-- Canonical licence, also on any edge subquiver still hitting every
nonzero generator edge action. -/
structure Elastic (d : ι → ℕ) (S : Test ι) (G : Graph)
    (M : Metal) (R : Roll G S.Packet M.C.Obj) (m : Seal.Mode)
    (C : DGCat.{0}) [Stable C] (p : (ι → ℂ) → Price C.triCat)
    (g : G.Rep C.Obj) : Prop where
  canonical : Canonical d S G M R m C p g
  sub (l : Listens G) : l.Hears g →
    Canonical d S l.sub M (R.pre l.submap) m C p (g.pre l.submap)

structure Stretches (d : ι → ℕ) (S : Test ι) (G : Graph)
    (M : Metal) (R : Roll G S.Packet M.C.Obj) (m : Seal.Mode)
    (C : DGCat.{0}) [Stable C] (p : (ι → ℂ) → Price C.triCat)
    (g : G.Rep C.Obj) : Prop where
  canonical : Canonical d S G M R m C p g
  pre {H} (u : Graph.Map H G) : g.Resolves u →
    Canonical d S H M (R.pre u) m C p (g.pre u)

variable {d : ι → ℕ} {S : Test ι} {G : Graph} {M : Metal} {R : Roll G S.Packet M.C.Obj}
  {m : Seal.Mode} {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat}
  {g : G.Rep C.Obj}

theorem Stretches.elastic (k : Stretches d S G M R m C p g) :
    Elastic d S G M R m C p g :=
  ⟨k.canonical, fun _ h => k.pre _ h.resolves⟩

theorem Stretches.elastic_pre (k : Stretches d S G M R m C p g)
    {H} {u : Graph.Map H G} (h : g.Resolves u) :
    Elastic d S H M (R.pre u) m C p (g.pre u) :=
  ⟨k.pre _ h, fun _ r => k.pre _ (h.trans r.resolves)⟩

theorem Stretches.push {D : DGCat.{0}} [Stable D] {q : (ι → ℂ) → Price D.triCat}
    {h : G.Rep D.Obj}
    (k : Stretches d S G M R m C p g)
    {f : C ⟶ D} [IsIso f] (r : ∀ ⦃z⦄, z ∈ Probe.upper → f.Shows (p z) (q z) 1)
    (u : Nonempty (g.post f.h ≅ h)) :
    Stretches d S G M R m D q h :=
  ⟨k.canonical.push r u, fun l t => (k.pre l
      ((t.post (inv f).h).replace
        (Graph.Rep.isoPost u.some.symm _ ≪≫ g.postIso (DMap.hUnit f).symm))).push r
    ⟨Graph.Rep.isoPre u.some _⟩⟩

end Licence

open _root_.CategoryTheory DG Licence

theorem Studio.Valid.sublease {ι : Type} [CanvasLaw] {L : Lab ι}
    {U : Studio ι} {b} (v : U.Valid L b)
    {m : Seal.Mode} {H} {l : Graph.Map H U.seed}
    (h : ((U.stage L).gen m).Resolves l) :
    Lease (U.pre l) L b m ((U.stage L).sec m) (((U.stage L).gen m).pre l) := by
  have w := v.pre l
  let A := U.stage L
  let B := (U.pre l).stage L
  let f := B.go m (A.sec m).P.price ((A.gen m).pre l)
  have t : B.At m (A.sec m).P.price _ 1 f :=
    v.works.pre_transfer m l w.plank
  have := (t.shows (Scene.tube_nonempty _).choose_spec).reflectsIsomorphisms
  obtain ⟨k,⟨i⟩,⟨j⟩⟩ :=
    h.complete _ _ t.gen.some ((w.tiny m).faithful t.shows)
  have := w.ready.iso_of_split v.ready l t k i j
  exact ⟨w, asIso f, t⟩

/-- Lease restricted along any resolution. -/
theorem Licence.Lease.pre {ι : Type} [CanvasLaw] {L : Lab ι}
    {U : Studio ι} {b} {m : Seal.Mode} {V : L.Venue} {g : U.seed.Rep V.C.Obj}
    {H} {u : Graph.Map H U.seed} (p : Lease U L b m V g)
    (r : g.Resolves u) :
    Lease (U.pre u) L b m V (g.pre u) := by
  obtain ⟨f, -, i⟩ := p.forward
  obtain ⟨v, e, h⟩ := p
  obtain ⟨w, d, k⟩ := v.sublease ((r.post f.hom.h).replace i.some)
  have t := k.post h.shows
  rw [one_mul] at t
  exact ⟨w, d ≪≫ e, t.of_iso (Graph.Rep.isoPre h.gen.some _)⟩

theorem Studio.Valid.stretches {ι : Type} [Fintype ι] {d : ι → ℕ}
    [CanvasLaw] {U : Studio ι} {b} (v : U.Valid (Lab.orthant ι) b)
    (a : Axis d U.test) (cone : U.test.cone = Lab.orthant ι)
    {Y : Mint U.heart} (y : Y.Good 1) (m : Seal.Mode) :
    let A := U.stage (Lab.orthant ι)
    Stretches d U.test U.seed Y.metal (U.roll.post Y.up) m
      (A.sec m).C (A.sec m).P.price (A.gen m) := by
  intro A
  refine ⟨v.canonical a cone y m,fun l h => ?_⟩
  obtain ⟨w, _, t⟩ := v.sublease h
  exact (w.canonical a cone y m).push t.shows t.gen

end OAI.NumberTheory.Langlands.LatticeModifications
