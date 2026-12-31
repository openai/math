module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Seeds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Tile.Merge

/-!
# Trials for arithmetic elimination

A trial ("run") will consist of:

* A hub: a sufficiently complete arithmetic extending the old one.
* A spectator in it.
* Seeds, subject to the conditions of the elimination theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

/-- Strong extension of the old arithmetic. -/
structure Hub (O : Arith) where
  R : Arith
  [full : Full R]
  [trim : Trimmed R]
  m : Map O R
  strong : m.Strong

attribute [instance] Hub.full Hub.trim

variable {O : Arith}

/-- Property of hubs. We will want to stay in a given zone (provided a
stability hypothesis). -/
abbrev Zone (O : Arith) := Hub O → Prop

namespace Hub

variable (h : Hub O)

/-- Generic fibers of old wires. -/
abbrev F : TFun O.B h.R.G := h.m.bundleT.seq h.R.genT

/-- Plates with an arbitrary generic spectator. -/
abbrev plates (H : h.R.G) := Tile.plates h.F H

/-- Cylinder structure on plates. -/
abbrev ten (H : h.R.G) := Tile.ten h.F H

/-- Cut with spectator. -/
abbrev Cut (H : h.R.G) (A : O.B) := Tile.Cut h.F H A

/-- Cut with spectator coming from an old cut. -/
abbrev old (H : h.R.G) (A : O.B) (p : Bundle.Cut A) : h.Cut H A :=
  Tile.castIn h.F H (X := A) (h.m.g.sub p)

/-- Bundle on which we take cuts. -/
abbrev obj (H : h.R.Bundle) (A : O.B) := H.tensor (h.m.bundle A)

end Hub

/-- A trial in arithmetic elimination. -/
structure Run (I : O.B → Type) extends Hub O where
  H : R.Spectator
  seed : Seeds I (H.wire m.bundleT)
  valid : GoodSeeds m H seed

namespace Run

variable {I : O.B → Type} (x : Run I)

/-- Wires of the trial. -/
abbrev W : WireSys O.B := x.H.wire x.m.bundleT

/-- Generic spectator. -/
abbrev gen : x.R.G := x.H.obj.gen

/-- Bundle with spectator. -/
abbrev box (A : O.B) : x.R.Bundle := x.toHub.obj x.H.obj A

/-- Ranks of seeds. -/
def plan : Tile.Plan I := fun i => rk (x.seed i)

theorem rank : len x.R.G x.gen = 1 := x.H.rank

theorem good : Tile.Good x.F x.plan (H := x.gen) x.seed := by
  refine ⟨Tile.fits_top_iff.mpr (fun i => ?_), ?_, ?_⟩
  · rw [x.rank, one_mul]; rfl
  · intro A B p i
    exact sub_nonpos.mp (x.valid.flat i p)
  · intro A i B j
    exact sub_eq_zero.mp (x.valid.independent i j)

theorem mass (A : O.B) : x.W.mass A = Bundle.rank A :=
  (x.H.mass_wire x.m.bundleT A).trans (x.m.rank_eq _)

end Run
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
end
end

/-!
# Limits of plates

A limit operation represented relationally. Not every sequence of cuts
need have a limit (there may be trimming). But every cut on the limit
side must lift.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac Topology
open Filter

variable {O : Arith} {ι : Type}

/-- A (possibly trimmed) limit. -/
structure PlateLimit (U : UFrame ι)
    (h : ι → Hub O) (H : ∀ i, (h i).R.G) (k : Hub O) (K : k.R.G) where
  rel {A : O.B} : (∀ i, (h i).Cut (H i) A) → k.Cut K A → Prop
  old (A : O.B) (p : Arith.Bundle.Cut A) :
    rel (fun i => (h i).old (H i) A p) (k.old K A p)
  top {A : O.B} : rel (A := A) (fun _ => ⊤) ⊤
  bot {A : O.B} : rel (A := A) (fun _ => ⊥) ⊥
  inf {A : O.B} {x y : ∀ i, (h i).Cut (H i) A} {p q} :
    rel x p → rel y q → rel (fun i => x i ⊓ y i) (p ⊓ q)
  sup {A : O.B} {x y : ∀ i, (h i).Cut (H i) A} {p q} :
    rel x p → rel y q → rel (fun i => x i ⊔ y i) (p ⊔ q)
  map {A B : O.B} (f : Mor A B) {x p} (hx : rel x p) :
    rel (fun i => ((h i).plates (H i)).map f (x i)) ((k.plates K).map f p)
  pre {A B : O.B} (f : Mor A B) {x p} (hx : rel x p) :
    rel (fun i => ((h i).plates (H i)).pre f (x i)) ((k.plates K).pre f p)
  cyl {A : O.B} (B : O.B) {x : ∀ i, (h i).Cut (H i) A} {p} (hx : rel x p) :
    rel (fun i => ((h i).ten (H i)).cyl B (x i)) ((k.ten K).cyl B p)
  rank {A : O.B} {x : ∀ i, (h i).Cut (H i) A} {p} (hx : rel x p) :
    Tendsto (fun i => rk (x i)) U.f (𝓝 (rk p))
  lift {A : O.B} (p : k.Cut K A) : ∃ x, rel x p

namespace PlateLimit

variable {U : UFrame ι}
  {h : ι → Hub O} {H : ∀ i, (h i).R.G} {k : Hub O} {K : k.R.G}
  (L : PlateLimit U h H k K)
  {I : O.B → Type} {A B : O.B}
  {x y : ∀ i, (h i).Cut (H i) A} {p q : k.Cut K A}

/-- Sheets transported to the limit. -/
def Pass (s : ∀ i, Tile.Sheet (h i).F I (H i)) (t : Tile.Sheet k.F I K) : Prop :=
  ∀ {A} (a : I A), L.rel (fun i => s i a) (t a)

theorem lcyl (B : O.B) (hx : L.rel x p) :
    L.rel (fun i => ((h i).ten (H i)).lcyl B (x i)) ((k.ten K).lcyl B p) :=
  L.map (tBraid A B).hom (L.cyl B hx)

theorem rect (hx : L.rel x p) {y : ∀ i, (h i).Cut (H i) B} {q} (hy : L.rel y q) :
    L.rel (fun i => ((h i).ten (H i)).rect (x i) (y i)) ((k.ten K).rect p q) :=
  L.inf (L.cyl B hx) (L.lcyl A hy)

theorem mono (hx : L.rel x p) (hy : L.rel y q) (le : ∀ i, x i ≤ y i) : p ≤ q := by
  rw [← gap_eq_zero]
  apply tendsto_nhds_unique ((L.rank hx).sub (L.rank (L.inf hx hy)))
  exact tendsto_const_nhds.congr (fun i => (gap_eq_zero.mpr (le i)).symm)

theorem eq (hx : L.rel x p) (hy : L.rel y q) (e : ∀ i, x i = y i) : p = q :=
  le_antisymm (L.mono hx hy (fun i => (e i).le)) (L.mono hy hx (fun i => (e i).ge))

variable {s : ∀ i, Tile.Sheet (h i).F I (H i)} {t : Tile.Sheet k.F I K} {r : Tile.Plan I}

theorem fits (hs : L.Pass s t) (hx : L.rel x p)
    (hf : ∀ i, Tile.Fits (h i).F r (s i) (x i)) : Tile.Fits k.F r t p :=
  fun B a => tendsto_nhds_unique (L.rank (L.rect hx (hs a)))
    (((L.rank hx).mul tendsto_const_nhds).congr fun i => (hf i B a).symm)

theorem good (hs : L.Pass s t) (hg : ∀ i, Tile.Good (h i).F r (s i)) :
    Tile.Good k.F r t where
  top := L.fits hs L.top (fun i => (hg i).top)
  fits a := L.fits hs (hs a) (fun i => (hg i).fits a)
  flat p a := by
    obtain ⟨x, hx⟩ := L.lift p
    exact le_of_tendsto_of_tendsto' (L.rank (L.rect hx (hs a)))
      ((L.rank hx).mul tendsto_const_nhds) (fun i => (hg i).flat _ a)

end PlateLimit
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
end

/-!
# Transformations of plates

Starting from one trial we can take steps on the plates with the named
cuts. These steps preserve purely rank-based conditions on the seeds:
flatness against *arbitrary* cuts, and ranks and independence, in
proportion to the changing spectator.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

variable {O : Arith} {I : O.B → Type}

/-- Reachable by the elementary steps. -/
inductive Reach (x : Run I) :
    ∀ (h : Hub O) {H : h.R.G}, Tile.Sheet h.F I H → Prop where
  /-- Start at the given run. -/
  | start : Reach x x.toHub (H := x.gen) x.seed
  /-- Move an old wire into the spectator. -/
  | annex {h : Hub O} {H} {s : Tile.Sheet h.F I H}
      (hs : Reach x h @s) (B : O.B) :
      Reach x h (fun i => Tile.annex h.F B (s i))
  /-- Pull to a compatible subobject. -/
  | back {h : Hub O} {H K} {s : Tile.Sheet h.F I H}
      (hs : Reach x h @s) (f : Mor K H) (hf : f.Monic)
      (hr : Tile.FitsRange s x.plan f) :
      Reach x h (fun i => Tile.back h.F f (s i))
  /-- Push to the quotient by a compatible subobject. -/
  | send {h : Hub O} {H K} {s : Tile.Sheet h.F I H}
      (hs : Reach x h @s) (f : Mor H K) (hf : f.Epic)
      (hk : Tile.FitsKernel s x.plan f) :
      Reach x h (fun i => Tile.send h.F f (s i))
  /-- Direct sum, staying in one background. -/
  | merge {h : Hub O} {H K} {s : Tile.Sheet h.F I H} {t : Tile.Sheet h.F I K}
      (hs : Reach x h @s) (ht : Reach x h @t) :
      Reach x h (fun i => Tile.merge h.F (s i) (t i))
  /-- Pass to a limit. -/
  | limit {ι : Type} {U : UFrame ι} [U.CI]
      {h : ι → Hub O} {H : ∀ j, (h j).R.G} {k : Hub O} {K : k.R.G}
      {s : ∀ j, Tile.Sheet (h j).F I (H j)} {t : Tile.Sheet k.F I K}
      (L : PlateLimit U h H k K) (hs : ∀ j, Reach x (h j) (@s j))
      (ht : L.Pass s t) :
      Reach x k @t

variable {x y : Run I}

theorem Reach.good {h : Hub O} {H : h.R.G} {s : Tile.Sheet h.F I H}
    (hs : Reach x h @s) : Tile.Good h.F x.plan s := by
  induction hs with
  | start => exact x.good
  | annex _ B ih => exact (Tile.advances_annex ih B).good
  | back _ f hf hr ih => exact (Tile.advances_back ih hf hr).good
  | send _ f hf hk ih => exact (Tile.advances_send ih hf hk).good
  | merge _ _ ih jh => exact ih.merge jh
  | limit L _ ht ih => exact L.good ht ih

/-- Going from one run to another by the elementary steps. -/
abbrev Run.To (x y : Run I) := Reach x y.toHub (H := y.gen) y.seed

theorem Run.To.plan_eq (h : x.To y) : @Run.plan _ _ y = @Run.plan _ _ x := by
  funext A i
  have e := h.good.rank i
  rw [y.rank, one_mul] at e
  exact e

theorem Reach.prepend {h : Hub O} {H : h.R.G} {s : Tile.Sheet h.F I H}
    (hs : Reach y h @s) (hy : x.To y) : Reach x h s := by
  induction hs with
  | start => exact hy
  | annex _ B ih => exact ih.annex B
  | back _ f hf hr ih => exact ih.back f hf (by rwa [← hy.plan_eq])
  | send _ f hf hk ih => exact ih.send f hf (by rwa [← hy.plan_eq])
  | merge _ _ ih jh => exact ih.merge jh
  | limit L _ ht ih => exact Reach.limit L ih ht

theorem Run.To.trans {z : Run I} (h : x.To y) (h' : y.To z) : x.To z :=
  h'.prepend h

theorem Reach.valid {h : Hub O} {H : h.R.Spectator} {s : Seeds I (H.wire h.m.bundleT)}
    (hs : Reach x h (H := H.obj.gen) s)
    (hc : ∀ {A} (i : I A), (h.obj H.obj A).Clear (s i)) :
    GoodSeeds h.m H s := by
  have e {A} (i : I A) : rk (s i) = x.plan i :=
    (hs.good.rank i).trans (by rw [show len _ H.obj.gen = 1 from H.rank, one_mul])
  refine ⟨x.valid.neutral, hc, ?_, ?_⟩
  · intro A i B p
    rw [WireSys.discrepancy, sub_nonpos, e]
    exact hs.good.flat p i
  · intro A B i j
    rw [WireSys.discrepancy, sub_eq_zero, e j]
    exact hs.good.fits i B j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
end

/-!
# Removing the spectator

We want to leave the world with a common spectator, for a new solution
in a strong extension without spectator. But we also want to *remember*
a model with common spectator. We call this an exit.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open Arith

variable {O : Arith} {I : O.B → Type}

/-- Wires without spectator. -/
noncomputable abbrev Hub.wire (k : Hub O) : WireSys O.B :=
  k.R.wireOver k.m.bundleT

/-- Representation of wires in the presence of a spectator. -/
structure Display (k h : Hub O) (H : h.R.Spectator) where
  e : k.wire.Emb (H.wire h.m.bundleT)
  d (A : O.B) (p : k.wire.pred A) :
    (h.obj H.obj A).d (e p) = (k.m.bundle A).d p
  old (A : O.B) (p : Bundle.Cut A) :
    e (X := A) (k.m.g.sub p) = h.old H.obj.gen A p

/-- Seeds can exit into a system without spectator. -/
structure Exit (x : Run I) (k : Hub O) extends Display k x.toHub x.H where
  seed : Seeds I k.wire
  eq {A} (i : I A) : e (seed i) = x.seed i

/-- Every run in the zone can reach a run, still in the zone, having an exit. -/
def Escapes (Z : Zone O) : Prop :=
  ∀ {I : O.B → Type} (x : Run I), Z x.toHub →
    ∃ y : Run I, Z y.toHub ∧ x.To y ∧ ∃ k : Hub O, Nonempty (Exit y k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
