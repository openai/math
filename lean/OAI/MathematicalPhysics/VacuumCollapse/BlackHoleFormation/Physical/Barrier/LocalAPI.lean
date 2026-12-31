module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs

/-!
# Barriers to weak trapping
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier

set_option autoImplicit false
@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Matrix ContDiff

open SmoothBranching

/-!
## Sending a signal to null infinity rules out weak trapping

If a trap's future accumulates on a boundary generator and is closed on
the interior near that generator, then it also accumulates at all earlier
points on that generator. Typically impossible by an early cut. Used
twice: in the retained physical region and in a larger auxiliary region.
This API also lets us pull `TrapSet`s back from MG to the retained region.
-/

section

variable {M : Mfd 4}

/-- Gradient for the given metric. -/
def grad (h : Lor M) (Ω : M → ℝ) (x : M) : V 4 :=
  (h.mat x)⁻¹ *ᵥ jac M line Ω x 0

/-- Good null infinity and relative closedness condition at a point. -/
structure FaceAt (g h : Lor M) (U S : Set M) (Ω : M → ℝ) (x : M) : Prop where
  zero : Ω x = 0
  side : ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < Ω y
  conformal : ∀ᶠ y in 𝓝 x, y ∈ U → h.mat y = Ω y ^ 2 • g.mat y
  reg : ∃ W, x ∈ W ∧ h.Regular 1 W
  cd : CdAt M line 2 Ω x
  null : ∀ᶠ y in 𝓝 x, Ω y = 0 →
    bil (h.mat y) (grad h Ω y) (grad h Ω y) = 0 ∧ grad h Ω y ≠ 0
  closed : ∀ᶠ y in 𝓝 x, y ∈ U → y ∈ closure (g.future U S) → y ∈ g.future U S

class BarrierAPI : Prop where
  propagate {M : Mfd 4} {g h : Lor M} {U S : Set M} {Ω : M → ℝ}
      {c : ℝ → M} {a b : ℝ} :
    g.RicciFlat 8 U → g.TrapSet U S → a ≤ b →
    (∀ t ∈ Icc a b, FaceAt g h U S Ω (c t)) →
    (∀ t ∈ Icc a b, ∃ r : ℝ, 0 ≤ r ∧
      HasVelWithinAt M c (r • grad h Ω (c t)) (Icc a b) t) →
    c b ∈ closure (g.future U S) → c a ∈ closure (g.future U S)
  pull {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {V : Set N}
      {e : M → N} :
    g.Regular 1 U → g.IsoEmb h 1 U V e →
    ∀ {S}, S ⊆ e '' U → h.TrapSet V S → g.TrapSet U (U ∩ e ⁻¹' S)

end

/-!
## A local obstruction to weak trapping

Consider weakly trapped surfaces in a sequence of metrics and any system of
charts and rescalings in which the metrics have a C¹ Lorentzian limit.
Consider the local cluster set of the surfaces. It cannot start out contained
in just one causal generator. Nor can it start out contained in a null sheet
with strictly positive expansion. Indeed in either case we can find a smooth
function with timelike past gradient, a strict local minimum on that cluster
set, and negative Hessian trace on all spatial 2-planes tangent to its level.
Nearby minima on the traps would then contradict trapping at those points.

A simple weakening allows us to include a causal path from the trapped
surface in the set under consideration. The local minimum can't occur
only on the path.
-/

section

variable {M : Mfd 4}

/-- Weak trapping condition at a point: trap paths or an arbitrarily
close distinct causal predecessor in the set. -/
def WeakAt (g : Lor M) (S : Set M) (x : M) : Prop :=
  (∃ c, g.TrapPaths S x c) ∨ (∀ V ∈ 𝓝 x, ∃ y ∈ S, y ≠ x ∧ g.Causal V y x)

def Weak (g : Lor M) (S : Set M) : Prop := ∀ x ∈ S, WeakAt g S x

lemma of_trap {g : Lor M} {U S : Set M} (h : g.TrapSet U S) : Weak g S :=
  fun _ hx => .inl (h.paths _ hx)

variable {ι : Type}

def cluster (l : Ultrafilter ι) (S : ι → Set (V 4)) : Set (V 4) :=
  {x | ∃ y, Tendsto y l (𝓝 x) ∧ ∀ᶠ i in l, y i ∈ S i}

/-- Cluster point of weakly trapped sets in converging coordinates.
Only need hypotheses on the metrics near the sets themselves. -/
structure Limit (l : Ultrafilter ι) (G : ι → Lor (flat 4))
    (S : ι → Set (V 4)) (g : Lor (flat 4)) (x : V 4) : Prop where
  mem : x ∈ cluster l S
  closed : ∃ U ∈ 𝓝 x, ∀ᶠ i in l, closure (S i) ∩ U ⊆ S i
  good : (g.cone x).Good
  conv : ∀ y, Tendsto y l (𝓝 x) → (∀ᶠ i in l, y i ∈ S i) →
    Tendsto (fun i => (G i).cone (y i)) l (𝓝 (g.cone x)) ∧
    Tendsto (fun i => Coord.christ (G i).mat (y i)) l (𝓝 (Coord.christ g.mat x)) ∧
    (∀ᶠ i in l, WeakAt (G i) (S i) (y i) ∧ ∃ U, y i ∈ U ∧ (G i).Regular 1 U)

/-- Hypersurface `z=0`, null at the point, normal past-directed;
cut `τ` increasing on the null generator; expansion positive
(expressed as a screen-trace condition, with screen chosen by `τ`). -/
structure Expanding (g : Lor (flat 4)) (x : V 4) (z τ : V 4 → ℝ) : Prop where
  cz : ContDiffAt ℝ 2 z x
  ct : ContDiffAt ℝ 2 τ x
  future : g.causal x (-Coord.gradUp g.mat z x)
  null : bil (g.mat x) (Coord.gradUp g.mat z x) (Coord.gradUp g.mat z x) = 0
  pos : 0 < fderiv ℝ τ x (-Coord.gradUp g.mat z x)
  trace : ∀ e : Fin 2 → V 4,
    (∀ i j, bil (g.mat x) (e i) (e j) = if i = j then 1 else 0) →
    (∀ i, fderiv ℝ z x (e i) = 0) → (∀ i, fderiv ℝ τ x (e i) = 0) →
    ∑ i, bil (Coord.hessian g.mat z x) (e i) (e i) < 0

class LocalAPI : Prop where
  enlarge {M : Mfd 4} {g : Lor M} {S T : Set M} :
    Weak g S → S ⊆ T → (∀ x ∈ T, ∃ y ∈ S, g.Causal T y x) → Weak g T
  pull {M N : Mfd 4} {g : Lor M} {h : Lor N} {U S : Set M} {V T : Set N}
      {e : M → N} {r : ℝ} {x : M} :
    g.Regular 1 U → 0 < r → g.LocalIso (h.scale r) 1 U V e →
    x ∈ U → WeakAt h T (e x) →
    (∀ᶠ y in 𝓝 x, e y ∈ T → y ∈ S) → WeakAt g S x
  ray {ι : Type} {l : Ultrafilter ι} {G : ι → Lor (flat 4)}
      {S : ι → Set (V 4)} {g : Lor (flat 4)} {x : V 4} :
    Limit l G S g x → (∃ U, x ∈ U ∧ g.Regular 1 U) →
    (∀ U ∈ 𝓝 x, ∀ᶠ y in 𝓝[cluster l S] x, g.Causal U x y) → False
  sheet {ι : Type} {l : Ultrafilter ι} {G : ι → Lor (flat 4)}
      {S : ι → Set (V 4)} {g : Lor (flat 4)} {x : V 4} {z τ : V 4 → ℝ} :
    Limit l G S g x → Expanding g x z τ →
    (∀ᶠ y in 𝓝[cluster l S] x, z y = z x ∧ τ x ≤ τ y) → False

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier
