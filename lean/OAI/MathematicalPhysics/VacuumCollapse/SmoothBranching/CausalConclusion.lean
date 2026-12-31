module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalCBG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyIntrinsic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalVariationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseObstructionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.EmitterHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cylinder

/-!
# Theorems A & C: causal conclusions

For an MG development `g` on `M` with initial surface `σ`.

Use a single ambient manifold, with regions:
* M the development (the predictable region)
* P extension through the full horizon H
* S smooth extension through the retained panels Hstar
* B ordinary conformal completion of M
* D conformal completion of P

The physical metric is g, the unphysical (conformally rescaled) metric h.

See Theorems A(1–3), C (excluding past completeness,
smooth futures multiplicity and data/news statements).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

section
open Set
open scoped ContDiff

variable {N : Mfd 4}

/-- Common properties at regularity k of the extension through the full horizon;
for Theorem A we have k=r, for Theorem C already k=∞.

Emitters γ are indexed by Bool (false: null, true: timelike), with affine parameter
on (a,0). In the A case (`winding=true`) required to witness curvature winding.
-/
structure CausalFacts (k : ℕ∞ω) (winding : Bool)
    (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P H S Hstar : Set N)
    (h : Lor N) (B D : Set N) (F : Sky N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop where
  nonflat : ∃ x ∈ M, g.kretsch x ≠ 0
  full : g.Passage k M σ P H
  smooth : g.Passage ∞ M σ S Hstar
  smaller : S ⊆ P
  retained : S ∩ H = Hstar
  panels : g.Panels M Hstar
  cross : ∀ l t, g.Cross S M Hstar σ l t → g.Cross P M H σ l t
  sky : F.End g h M B P D
  exhausts : g.Exhausts M P D
  emitters : ∀ b, g.IsEmitter M winding b (a b) (γ b)
  signals : ∀ b, g.Signal M σ P H B (a b) (γ b)
  arrivals : ∀ b, F.Arrivals g h M B (a b) (γ b)
  receives : ∀ l t, g.Cross P M H σ l t → ∀ b, g.Receives M σ (γ b) l t
  intrinsic : g.IntrinsicVisibility h M B

/-- Causal conclusions of Theorem A (excluding past completeness).
The horizon is the cylinder image; all but its exceptional
generator retained in S. The crossings in S (open and full measure) also cross
in P and hence receive light as stated.

Trailing arguments explicit, to also use for observables. -/
def CausalConclusionA (r : ℕ)
    (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (h : Lor N) (B D : Set N) (F : Sky N) (c : Cylinder N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ S,
    CausalFacts r true g M σ P c.image S c.good h B D F a γ ∧
    c.IsNull h r ∧
    c.NullEnd F.Ω D (range (fun θ => F.e (F.cut B θ, θ))) ∧
    (∀ x ∈ M, h.Visible M B x) ∧
    g.NoWeakTrap M

/-- Causal conclusions in Theorem C. Here P itself is smooth, with a crease on
the full horizon; S just retains all smooth panels.
The initial surface is visible but there is also an open black region. -/
def CreasedConclusion (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P H : Set N) (h : Lor N) (B D : Set N) (F : Sky N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ S Hstar,
    CausalFacts ∞ false g M σ P H S Hstar h B D F a γ ∧
    (∃ x, g.CreaseAt H x) ∧
    (∀ x ∈ range σ, h.Visible M B x) ∧
    (∃ T, IsOpen T ∧ T.Nonempty ∧ T ⊆ M ∧
      ∀ x ∈ T, ∀ q ∈ B \ M, ¬ h.Causal B x q) ∧
    N.Null 3 (H \ Hstar) ∧
    (∀ U ⊆ H, g.Panels M U → U ⊆ Hstar)

/-- Packaged causal conclusions. -/
def CausalConclusionC (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (h : Lor N) (B D : Set N) (F : Sky N) : Prop :=
  ∃ H a γ, CreasedConclusion g M σ P H h B D F a γ

variable {g : Lor N} {M : Set N} {σ : V 3 → N}
variable {P : Set N} {h : Lor N} {B D : Set N} {F : Sky N}

-- For interface with the possible-futures theorem.

theorem CausalConclusionA.smooth
    {r : ℕ} {c : Cylinder N}
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
    (hc : CausalConclusionA r g M σ P h B D F c a γ) :
    ∃ S Hstar, g.Passage ∞ M σ S Hstar ∧ g.Panels M Hstar ∧ ∃ x ∈ M, g.kretsch x ≠ 0 := by
  obtain ⟨_, cf, _⟩ := hc
  exact ⟨_, _, cf.smooth, cf.panels, cf.nonflat⟩

theorem CreasedConclusion.smooth
    {H : Set N} {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
    (hc : CreasedConclusion g M σ P H h B D F a γ) :
    ∃ S Hstar, g.Passage ∞ M σ S Hstar ∧ g.Panels M Hstar ∧ ∃ x ∈ M, g.kretsch x ≠ 0 := by
  obtain ⟨_, _, cf, _⟩ := hc
  exact ⟨_, _, cf.smooth, cf.panels, cf.nonflat⟩

theorem CausalConclusionC.smooth (hc : CausalConclusionC g M σ P h B D F) :
    ∃ S Hstar, g.Passage ∞ M σ S Hstar ∧ g.Panels M Hstar ∧ ∃ x ∈ M, g.kretsch x ≠ 0 :=
  let ⟨_, _, _, c⟩ := hc; c.smooth

end

/-!
## Causal reduction (interface)

From development in a physical extension, geometry, signals and typical
crossing, deduce maximality of the development, horizon identification,
visibility and other headline conclusions.

This groups final steps only: e.g., it *takes* typical crossing before
discarding the exceptional panels. To supply that hypothesis from the
escape analysis we use separate lemmas on observers (`Observer.API`).
-/

namespace Cau
open Set
open scoped ContDiff

variable {N : Mfd 4}

/-- Inputs in the physical spacetime. -/
structure Physical
    (k : ℕ∞ω) (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P H Hstar : Set N) : Prop where
  dev : g.Dev M σ
  pastMax : g.PastMax M σ
  vacuum : g.Vacuum k P
  strong : g.StronglyCausal P
  subset : M ⊆ P
  past : g.PastSet P M
  frontier_eq : P ∩ frontier M = H
  observers : g.ObserverExit P M H σ
  star : Hstar ⊆ H
  panels : g.Panels M Hstar
  smooth : ∀ x ∈ Hstar, ∃ U : Set N, x ∈ U ∧ g.Regular ∞ U
  almost : N.Null 3 (H \ Hstar)

/-- Causal reduction, closed and creased versions. -/
class ReductionAPI : Prop where
  closed
    {N : Mfd 4} {r : ℕ} {g h : Lor N} {M P H Hstar B D : Set N} {σ : V 3 → N}
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N} {F : Sky N} {c : Cylinder N}
    (hr : 2 ≤ r)
    (phys : Physical r g M σ P H Hstar)
    (emit : ∀ b, g.IsEmitter M true b (a b) (γ b))
    (signals : ∀ b, g.Signal M σ P H B (a b) (γ b))
    (sky : F.Closed g h M B P D)
    (gh : h.GH B)
    (exh : g.Exhausts M P D)
    (cylinder : c.IsNull h r)
    (ending : c.NullEnd F.Ω D (range (fun θ => F.e (0, θ))))
    (full : c.image = H)
    (star : c.good = Hstar) :
      g.MG M σ ∧ CausalConclusionA r g M σ P h B D F c a γ
  creased
    {N : Mfd 4} {g h : Lor N} {M P H Hstar B D : Set N} {σ : V 3 → N}
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N} {F : Sky N}
    (phys : Physical ∞ g M σ P H Hstar)
    (emit : ∀ b, g.IsEmitter M false b (a b) (γ b))
    (signals : ∀ b, g.Signal M σ P H B (a b) (γ b))
    (sky : F.Paint g h M B P D)
    (gh : h.GH B)
    (exh : g.Exhausts M P D)
    (crease : ∃ x, g.CreaseAt H x)
    (visible : ∀ x ∈ range σ, h.Visible M B x) :
      g.MG M σ ∧ CreasedConclusion g M σ P H h B D F a γ

end Cau

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
