module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Problem
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Spec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder

set_option maxSynthPendingDepth 3

open Filter Function Metric Set Symp
open scoped Topology ContDiff

variable {d : ℕ} {m : Machine d}
abbrev Map (d : ℕ) := PC d ≃ PC d

/-- Regular with constant ratio `a`, near `K`. -/
structure CSym (k : ℕ) (f : Map d) (K : Set (PC d)) (a : ℝ) : Prop where
  smooth (x) : x ∈ K → ContDiffAt ℝ k f x
  preserves (x) : x ∈ K → ∀ᶠ y in 𝓝 x, Preserves (a • std d) (std d) (fderiv ℝ f y)

def FRegular (T : Table m) (k : ℕ) : Prop := ∀ e, CSym k (T e) e.K 1

def FClose (T U : Table m) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ e x, x ∈ e.K → CBound k (⇑(T e) - ⇑(U e)) x δ

structure FRoot (T : Table m) (k : ℕ) (η : ℝ) : Prop where
  regular : FRegular T k
  small : FClose T nominal k η

variable (s : Scheme m)

/-- Safety conditions like `Scheme.Safe` (see there), forward-only. -/
structure Safe (a : Door d) (M θ : ℝ) (T : Table m) (k : ℕ) : Prop where
  regular : FRegular T k
  actual_in (e : m.Edge) : MapsTo (T.act e) e.K (interior m.disk)
  factor : 1 / 2 < s.factor T ∧ s.factor T < 2
  emb (p : m.Phase) : CSym k (s.emb T p) m.disk (s.ratio M T)
  emb_in (p : m.Phase) : MapsTo (s.emb T p) m.disk (interior m.disk)
  emb_contracts (p : m.Phase) : Contracts (s.emb T p) m.disk θ
  separated (p p' : m.Phase) : p ≠ p' →
    Disjoint (s.emb T p '' m.disk) (s.emb T p' '' m.disk)
  link (b : Bool) : CSym k (s.link T b) (a.band M b) (s.ratio M T)
  link_in (b : Bool) : MapsTo (s.link T b) (a.band M b) (interior m.disk)
  through (e : m.Edge) (u) (g : m.Edge) : u ++ [g] <+: s.sub e →
    MapsTo (s.place T e u) e.K (interior g.K) ∧
      CSym k (s.place T e u) e.K (s.ratio M T) ∧
      Contracts (s.place T e u) e.K θ
  link_read (b : Bool) (u) (g : m.Edge) : u ++ [g] <+: s.linkPath b →
    MapsTo (s.linkPlace T b u) (a.band M b) (interior g.K) ∧
      CSym k (s.linkPlace T b u) (a.band M b) (s.ratio M T)
  correct (p : m.Phase) (u) (r : Read m) : u ++ [.read r false] <+: s.correct p →
    let f := (run (s.move T) u).trans r.before
    MapsTo f m.disk (interior r.edge.K) ∧
      (∀ x ∈ m.disk, ContDiffAt ℝ k f x) ∧ Contracts f m.disk θ

/-- Observations and their test patches.
Last index flags direct table observations. -/
inductive Obs (a : Door d) (M : ℝ) : (Table m → Map d) → Set (PC d) → Prop → Prop
  | entry (e : m.Edge) : Obs a M (fun T => T e) e.K True
  | emb (p : m.Phase) : Obs a M (fun T => s.emb T p) m.disk False
  | link (b : Bool) : Obs a M (fun T => s.link T b) (a.band M b) False
  | place (e : m.Edge) (u) (g : m.Edge) : u ++ [g] <+: s.sub e →
      Obs a M (fun T => s.place T e u) e.K False
  | linkPlace (b : Bool) (u) (g : m.Edge) : u ++ [g] <+: s.linkPath b →
      Obs a M (fun T => s.linkPlace T b u) (a.band M b) False

structure FCompared (a : Door d) (M : ℝ) (T U : Table m) (k : ℕ) (δ : ℝ) : Prop where
  factor : |s.factor T - s.factor U| ≤ δ
  bound {f K entry} : Obs s a M f K entry → ∀ x ∈ K, CBound k (⇑(f T) - ⇑(f U)) x δ

/-- Hypothesis on parameters. On each slice we have a parameter
derivative field of bounded `C^k` norm. Only require *pointwise*
parameter differentiation, and only on the patch itself.
The field is defined and spatially `C^k` in a neighborhood. -/
def Velocity (f : ℝ → PC d → PC d) (S : Set ℝ) (K : Set (PC d))
    (k : ℕ) (δ : ℝ) : Prop :=
  ∀ t ∈ S, ∃ v, ∀ x ∈ K, CBound k v x δ ∧
    HasDerivWithinAt (fun y => f y x) (v x) S t

/-- Conclusion at an arbitrary parameter. The family is continuous
in `C^k`, with a bounded parameter derivative in `C^(k-1)`.
Convergence and differentiation are local (on neighborhoods);
bounds are on `K`. -/
structure Variation (f : ℝ → PC d → PC d) (S : Set ℝ) (c : ℝ) (K : Set (PC d))
    (k : ℕ) (δ : ℝ) : Prop where
  tends : CConvOn k (𝓝[S \ {c}] c) K f (f c)
  velocity : ∃ g, CConvOn ↑(k-1 : ℕ) (𝓝[S \ {c}] c) K (fun t => (t-c)⁻¹ • (f t - f c)) g ∧
    ∀ x ∈ K, CBound (k-1) g x δ

structure Varies (a : Door d) (M : ℝ) (T : ℝ → Table m) (S : Set ℝ) (c : ℝ)
    (k : ℕ) (δ : ℝ) (includeEntries : Prop) : Prop where
  factor : ∃ x, |x| ≤ δ ∧ HasDerivWithinAt (fun t => s.factor (T t)) x S c
  variation {f K entry} : Obs s a M f K entry → (entry → includeEntries) →
    Variation (fun t => f (T t)) S c K k δ

/-- Finite-regularity stability, error estimates, parameter estimates.

`η` is the root tolerance (a threshold); `δ` is the actual size of
the errors or of a given parameter derivative, respectively.

Apply `varies` separately to each parameter slice (interval `S`) at
each point (possibly testing one-sidedly). Estimates are uniform over all
parameters. The conclusion is for all outputs, excluding only the
inputs themselves (table observations at level zero). -/
structure Through (a : Door d) (M θ : ℝ) (k D : ℕ) (η C : ℝ) : Prop where
  safe {T : Table m} : FRoot T k η → ∀ i, Safe s a M θ (s.level T i) k
  smooth {T : Table m} : FRoot T k η → ∀ j, k ≤ j → FRegular T j →
    ∀ i, Safe s a M θ (s.level T i) j
  error {T : Table m} {δ : ℝ} :
    FRoot T k δ → 0 ≤ δ → δ ≤ η → ∀ i,
    FCompared s a M (s.level T i) nominal (k-1) (C * δ * (M⁻¹ ^ i)^D)
  varies {T : ℝ → Table m} {S : Set ℝ} {c δ : ℝ} :
    Convex ℝ S → c ∈ S → (𝓝[S \ {c}] c).NeBot → 0 ≤ δ →
    (∀ t ∈ S, FRoot (T t) k η) →
    (∀ e : m.Edge, Velocity (fun t => T t e) S e.K (k+1) δ) → ∀ i,
    Varies s a M (fun t => s.level (T t) i) S c k (C * δ * (M⁻¹ ^ i)^D) (i ≠ 0)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.FinOrder
