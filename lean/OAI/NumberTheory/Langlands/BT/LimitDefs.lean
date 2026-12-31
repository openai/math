module

public import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# BT limits

Interface to the tight pointed ultralimit. The metric units and origins are
assumed already chosen to suit the problem.

`L.Rep x p` means the sequence x represents p **weakly**, i.e., possibly with
a lost squared-distance component (a "ghost" or "residual"). Every bounded
sequence has a unique limit in this sense. `L.Strong x p` means x represents p
with no lost mass.

In fact, the square root of the squared-distance loss is exactly the limit
of the tail as we send the strike to infinity. In particular the loss is a
pseudometric (after square rooting). Thus we can also think of the weak limit
map as a projection from the full pointed limit onto the tight part.

For countably incomplete ultrafilters, every point has a strong representative,
and the limit is complete.
-/

@[expose] public section

open Filter Topology
namespace OAI.NumberTheory.Langlands.BT

variable {ι : Type*} (u : Ultrafilter ι) {X : ι → Type*}
    [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]

/-- Bounded distance from zero along u. -/
def Bounded (x : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in u, dist (x i) 0 ≤ C

variable [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]

/-- No second moment escaping at infinity. -/
structure Tame (x : ∀ i, X i) : Prop where
  bounded : Bounded u x
  tails (ε : ℝ) (hε : 0 < ε) : ∃ t, 0 ≤ t ∧ ∀ᶠ i in u, tail₂ (x i) 0 t < ε

variable {Y : Type*} [Zero Y] [Lattice Y] [Ranked Y] [BT Y]

variable (X Y) in
/-- A limit relation. The axioms are stated for `Rep`.
Use together with BT metric instances on all inputs and the output. -/
structure Limit where
  Rep : (∀ i, X i) → Y → Prop
  rep_iff : ∀ x, (∃ p, Rep x p) ↔ Bounded u x
  surj (p : Y) : ∃ x, Rep x p
  rep_zero : Rep (fun _ => 0) 0
  rep_sup {x y p q} : Rep x p → Rep y q → Rep (fun i => x i ⊔ y i) (p ⊔ q)
  rep_inf {x y p q} : Rep x p → Rep y q → Rep (fun i => x i ⊓ y i) (p ⊓ q)
  rep_shift {x p} : Rep x p → ∀ t, Rep (fun i => shift (x i) t) (shift p t)
  tendsto_mass : Tendsto (fun i => mass (X i)) u (𝓝 (mass Y))
  tendsto_rk {x p} : Rep x p → Tendsto (fun i => rk (x i)) u (𝓝 (rk p))

variable {u}

/-- Strong representation. -/
structure Limit.Strong (L : Limit u X Y) (x : ∀ i, X i) (p : Y) : Prop where
  rep : L.Rep x p
  tame : Tame u x

/-- Bundled pointed BT metric space. -/
structure Space where
  Pt : Type*
  [zero : Zero Pt]
  [lattice : Lattice Pt]
  [ranked : Ranked Pt]
  [bt : BT Pt]
  [metric : MetricSpace Pt]
  [btMetric : BTMetric Pt]

attribute [instance] Space.zero Space.lattice Space.ranked Space.bt Space.metric Space.btMetric

instance : CoeSort Space (Type _) := ⟨Space.Pt⟩

end OAI.NumberTheory.Langlands.BT
