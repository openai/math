module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Mill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Optic

/-!
# Seeing through a zoomed incidence kernel

Passage from an incidence kernel to the test after zoom, using local
observation quotients in wide sections. Criterion `Unveiled`:
choose a veil (local submodules) on vertices and edges. Along proper edges,
vertex veiling forces darkness of the incidence difference across that edge;
restoration vanishes on veiled vertices. All tuples with dark incidence
land in H by restoration, with kernel contained in the veiled tuples.
Thus for instance, in a finite diagram with all edges proper and H arising
as test images from tuples with leg-span incidence, **restoration maps
the kernel of incidence modulo these local submodules isomorphically
onto H**.

This property *at* zoom complements `Counted`, which talks instead about
a pre-zoom kernel, its presentation by a thin tower and its restoration
mapping isomorphically onto H upon applying zoom.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Tower FIN
open scoped ENNReal

variable {P : Point} {Ω : Type} {U : Ultrafilter Ω} {α : Ω → ℝ≥0∞} {μ : Ω → Cardinal.{0}}
  (T : Point.Transfer (fun _ => P) U α μ) (k : Ω → ℕ)
  {V E : Type} {x y : E → V} (M : Mill P.R x y)

structure Veil where
  v : ∀ i, Submodule T.target.R (scan T k (M.A i))
  e : ∀ i, Submodule T.target.R (scan T k (M.B i))

variable {T k M}

def Veil.veiled (ν : Veil T k M) (a : scan T k (pi M.A)) : Prop :=
  ∀ i, scanned T k (proj M.A i) a ∈ ν.v i

def Veil.dark (ν : Veil T k M) (b : scan T k (pi M.B)) : Prop :=
  ∀ i, scanned T k (proj M.B i) b ∈ ν.e i

structure Adequate (g : ∀ i, (M.t i).Cart) (ν : Veil T k M)
    (H : Submodule T.target.R (scan T k (pi M.T))) : Prop where
  ample (i) : (scanned T k (M.sum i)).range ≤ ν.e i
  forget (i) : ν.v i ≤ (scanned T k (M.cut g i)).ker
  send (i) : x i ≠ y i → ∀ u ∈ ν.v (x i), ∀ v ∈ ν.v (y i),
      scanned T k (M.evy i) v - scanned T k (M.evx i) u ∈ ν.e i
  uniq (a) : ν.dark (scanned T k (M.blade g).d a) →
    scanned T k (M.blade g).o a = 0 → ν.veiled a
  lands (a) : ν.dark (scanned T k (M.blade g).d a) →
    scanned T k (M.blade g).o a ∈ H
  stone (i) : T.target.Stone (ν.v i)
  stone_edge (i) : T.target.Stone (ν.e i)

variable (T k M)

def Unveiled (H : Submodule T.target.R (scan T k (pi M.T))) : Prop :=
  ∃ g, ∃ ν : Veil T k M, Adequate g ν H

end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
