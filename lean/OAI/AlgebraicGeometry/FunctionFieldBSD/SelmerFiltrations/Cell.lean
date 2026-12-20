module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Pair
public import Mathlib.RingTheory.LaurentSeries

/-!
# Deep levels

From a rational basis of the tangent of a smooth group, we make
deep-level subgroups corresponding to lattices in that basis.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Depth

abbrev O (k : Type) := PowerSeries k
abbrev K (k : Type) [CommRing k] := LaurentSeries k

variable {S : Scheme.{0}} {G : AGp S} {I : Type} {k : Type} [CommRing k]

abbrev u (k : Type) [CommRing k] : O k := PowerSeries.X
abbrev invU (k : Type) [CommRing k] : O k →+* K k := algebraMap _ _

/-- Coordinates on the rationalized tangent lattice. -/
structure Grid (G : AGp S) (I k : Type) [CommRing k] where
  s : S.pt (O k)
  e : G.Tan (s.map (invU k)) ≃ₗ[K k] (I → K k)

namespace Grid

variable (g : Grid G I k)

def coord : G.Tan g.s →ₛₗ[invU k] (I → K k) :=
  g.e.toLinearMap.comp (G.tanMap (s := g.s) (invU k) rfl)

/-- `At j t v`: the tangent vector t has coordinates uʲv. -/
def At (j : ℕ) (t : G.Tan g.s) (v : I → O k) : Prop :=
  ∀ i, g.coord t i = invU k (u k ^ j * v i)

structure Gap (c : ℕ) : Prop where
  up (v : I → O k) : ∃ t, g.At c t v
  down (t : G.Tan g.s) : ∃ v, g.At 0 (u k ^ c • t) v

/-- `At` on group elements at sufficiently large j.
Here v is not unique; the relation specifies it to linear order. -/
def Hits (c j : ℕ) (x : G.pt g.s) (v : I → O k) : Prop :=
  ∃ t, Matches (u k ^ (j-c)) x t ∧ g.At c t v

variable {g} {c j : ℕ}

lemma At.zero : g.At j 0 0 := by intro; simp

lemma At.sub {t t' : G.Tan g.s} {v v'} (h : g.At j t v) (h' : g.At j t' v') :
    g.At j (t-t') (v-v') := by intro; rw [map_sub, Pi.sub_apply, h, h', Pi.sub_apply, mul_sub, map_sub]

lemma Hits.zero : g.Hits c j 0 0 := ⟨_, .zero _, .zero⟩

lemma Hits.sub {x x' : G.pt g.s} {v v'} (h : g.Hits c j x v) (h' : g.Hits c j x' v') :
    g.Hits c j (x-x') (v-v') := by
  obtain ⟨t, m, h⟩ := h; obtain ⟨t', m', h'⟩ := h'
  exact ⟨_, m.sub m', h.sub h'⟩

lemma Hits.neg {x : G.pt g.s} {v} (h : g.Hits c j x v) : g.Hits c j (-x) (-v) := by
  simpa using Hits.zero.sub h

lemma Hits.add {x x' : G.pt g.s} {v v'} (h : g.Hits c j x v) (h' : g.Hits c j x' v') :
    g.Hits c j (x+x') (v+v') := by simpa using h.sub h'.neg

variable (g)

/-- Level j subgroup. -/
def cell (c j : ℕ) : AddSubgroup (G.pt g.s) where
  carrier := {x | ∃ v, g.Hits c j x v}
  zero_mem' := ⟨_, .zero⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, h.neg⟩
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, h'⟩; exact ⟨_, h.add h'⟩

lemma mem_cell (x : G.pt g.s) : x ∈ g.cell c j ↔ ∃ v, g.Hits c j x v := Iff.rfl

end OAI.AlgebraicGeometry.FunctionFieldBSD.Depth.Grid
