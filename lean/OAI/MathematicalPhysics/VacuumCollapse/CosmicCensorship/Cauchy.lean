module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalConclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureFull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TipEnds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Statement

/-!
# Paper I.A: the Cauchy problem (statement)

We use the formalization of Smooth Branching. In particular:
* `Lor.MG` for the maximal globally hyperbolic development;
* `CausalFacts` for much of the description of the development;
* `WideOpen` for the data topology;
* `Typical` for open full-measure in observer launch coordinates;
* `Future.tide` for the tidal reading.

We make
especially explicit the simultaneous experiment in A(4): each maximal
extension has a smooth subextension sharing horizon points with the
baseline passage; our observers cross at these points; their readings
agree to all orders at the crossing; etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter
open scoped ContDiff Matrix Topology
open SmoothBranching.Future

variable {N : Mfd 4}

/-- One of the possible futures.

* `X`: the maximal smooth vacuum extension.
* `mark`: embeds the development into `X`. We also use it on a larger
  set `E` (common to all branches).
* `h`: the branch's metric on `E` (the subextension).
-/
structure Branch (N : Mfd 4) where
  X : Region
  mark : N → X.M
  h : Lor N

namespace Branch

variable (b : Branch N)

/-- A maximal extension with a strongly causal smooth subextension.
The latter has as horizon precisely the retained part of the frontier of
the development. Both embeddings in the maximal extension use `mark`. -/
structure Valid (g : Lor N) (M : Set N) (σ : V 3 → N) (E : Set N) : Prop where
  vacuum : b.X.Vacuum ∞
  maximal : b.X.IsMaximal
  embedding : g.IsoEmb b.X.g ∞ M b.X.U b.mark
  proper : b.mark '' M ≠ b.X.U
  subextension : b.h.Vacuum ∞ E
  agree : EqOn b.h.cone g.cone M
  strong : b.h.StronglyCausal E
  past : b.h.PastSet E M
  horizon : b.h.horizon E (range σ) = E ∩ frontier M
  inclusion : b.h.IsoEmb b.X.g ∞ E b.X.U b.mark

def observer (p : Tangent N) : Tangent b.X.M :=
  SmoothBranching.tangentMap N b.X.M b.mark p

def vector (p : Tangent N) (v : V 4) : V 4 :=
  jac N b.X.M b.mark p.base *ᵥ v

/-- Reading along the observer **in the maximal extension**, comparing
using the marking: same launch `p`, same initial axis `v`. -/
def record (p : Tangent N) (v : V 4) : ℝ → ℝ :=
  tide b.X (b.observer p) (b.vector p v)

/-- This observer continues, through the same point in the subextension
as in the baseline smooth passage (`S`). We also make explicit the right
to use parallel transport `haul` (`Carriage`). -/
structure Ride (g : Lor N) (M S E : Set N) (p : Tangent N) (T δ : ℝ) : Prop where
  passage : Crossing g M p T δ ⟨N, b.h, E⟩ id p
  point : b.h.pos E p T = g.pos S p T
  crossing : Crossing g M p T δ b.X b.mark (b.observer p)
  carriage : Carriage b.X.g b.X.U (b.observer p)
  rest : ∀ v, Rest g p v → Rest b.X.g (b.observer p) (b.vector p v)
  smooth : ∀ v, ContDiffAt ℝ ∞ (b.record p v) T

end Branch

/-- The common experiment of one observer across all branches. `J` is
the regular part of the horizon in the baseline passage. Time measured
from launch, `T` the crossing, `(T,T+δ)` the common experiment window. -/
def Witnesses (g : Lor N) (M : Set N) (σ : V 3 → N) (S J : Set N)
    (γ : Bool → ℝ → Tangent N) (E : Set N) (b : ℝ → Branch N) (l : Initial) : Prop :=
  let p := g.launch σ l
  ∃ T δ, 0 < δ ∧
    g.Cross S M J σ l T ∧ g.endTime M σ l = T ∧
    (∀ k, g.Receives M σ (γ k) l T) ∧
    (∀ i, (b i).Ride g M S E p T δ) ∧
    ∀ i j, i ≠ j → ∀ v, Rest g p v →
      -- identical jets at crossing, locally finite coincidence times in window
      let f := (b i).record p v
      let f' := (b j).record p v
      (∀ n, iteratedDeriv n f T = iteratedDeriv n f' T) ∧
      (∀ t ∈ Ioo T (T + δ), ∀ᶠ s in 𝓝[≠] t, f s ≠ f' s)

/-- A(4): continuum family, mutually inequivalent (not even mutual
conformal immersibility), with one open full-measure set of launches. -/
def Futures (g : Lor N) (M : Set N) (σ : V 3 → N) (S J : Set N)
    (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ (E : Set N) (b : ℝ → Branch N) (L : Set Initial),
    M ⊂ E ∧ E ⊆ S ∧
    (∀ i, (b i).Valid g M σ E) ∧
    (Pairwise fun i j => ¬ Mutual (b i).X (b j).X) ∧
    Typical L ∧ ∀ l ∈ L, Witnesses g M σ S J γ E b l

/-- A(1–4) for one development. We keep the passages in a single manifold:

* `P` is the finite-order extension, `c` the horizon cylinder, `S` the
  baseline smooth passage (retaining exactly the cylinder minus one
  generator);
* `h` is the unphysical metric on `D`, a conformal completion of `P`;
  `B` is the completion of `M` (with ordinary null infinity attached),
  `F` specifies the sky frame;
* `a`, `γ`: start parameters and emitting geodesics (false: null,
  true: timelike).

`CausalFacts` includes:
* `sky`, `exhausts`: round Bondi frame, last cut, exhaustion;
* `emitters`, `arrivals`: singular end diagnostics (including Jacobi
  volumes) and the first arrivals on each generator;
* `full`, `smooth`, `smaller`, `retained`: horizon, strong causality,
  observer incompleteness, crossings. -/
structure Description (r : ℕ) (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (c : Cylinder N) (S : Set N)
    (h : Lor N) (B D : Set N) (F : Sky N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop where
  causal : CausalFacts r true g M σ P c.image S c.good h B D F a γ
  past : g.PastComplete M
  visible : ∀ x ∈ M, h.Visible M B x
  noTrap : g.NoWeakTrap M
  signed : ∀ i s, |s| = 1 → ∀ K : ℝ, ∃ᶠ t in 𝓝[<] 0, K < s * g.kretsch (γ i t).base
  ends : g.Ends M P D
  cylinder : c.IsNull h r
  transverse : c.NullEnd F.Ω D (range (fun θ => F.e (F.cut B θ, θ)))
  futures : Futures g M σ S c.good γ
  -- Further confirmations of ordinary null infinity
  vanishes : Cau.Plus.WaveZero h P D F.Ω
  canonical : Cau.Plus.Canonical g h M B F
  affine : Cau.Plus.AffineTest g M B F

def Collapse (r : ℕ) : DevPred :=
  fun _ g M σ => ∃ P c S h B D F a γ, Description r g M σ P c S h B D F a γ

/-- I.A, at order `r`, data regularity `j`, data set `u`.
`HasDev`: there is an MG development with the stated properties
(developments treated up to marked isometry). -/
def CauchyResult (r j : ℕ) (u : Set Data) : Prop :=
  WideOpen j u ∧ u.Nonempty ∧ ∀ d ∈ u, HasDev (Collapse r) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
