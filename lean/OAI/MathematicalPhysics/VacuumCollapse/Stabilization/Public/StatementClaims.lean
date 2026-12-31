module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementSound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior.Decay
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.GraphDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraBasic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Defs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public

open Stabilization

/-!
# IV: headline results
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

/-!
# IV.A, IV.B: joint statement

See the algebraic results alongside B for the specification of quadrics.
-/

section
open Stabilization.Branching

open Set SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

local notation "Y" => Ten ℝ

structure West (G : Network) (θ : Turf) (rates : Frame.Rates) (P γ C : ℝ)
    (west : Setup) (u : Ground Y) : Prop where
  decay : ∃ h, Horizon P 0.133 (met u) west.locus h ∧
    Interior.Decays θ rates P γ C west u h
  graph : G.Realized P (met u) {z | rad (sp z) < 0.130}

/-- Interior location with a spacetime clearance. -/
structure Clearance (P δ : ℝ) (u v : Ground Y) (W E : Set (V 4)) : Prop where
  west : Inside P 0.133 .i u (Metric.thickening δ W)
  east : Inside P (rflip 0.123) .e v (Metric.thickening δ E)

/-- The example family (only read on `0 ≤ σ < ε`). -/
structure Example (d : ℕ) where
  P : ℝ
  S : ℝ
  ε : ℝ
  cyl : ℝ → Cylinder
  step : ℝ → Step Y
  block : ℝ → Block Y d

variable {d : ℕ}

/-- Actual quadratic coefficient on the given spectral input space,
with cubic error in full top spectral norm. -/
def Quadratic (Q : V d →L[ℝ] V d →L[ℝ] V d) (P J : ℝ)
    (p : Cylinder) (b : Block Y d) : Prop :=
  NLUnique p.east p.v ∧
  ∃ B : V d →ₗ[ℝ] V d →ₗ[ℝ] Phase Y,
    (∀ x y, B x y = B y x) ∧
    (∀ x y, DE.Core (B x y) ∧ (Phase.gauge J).mem (B x y)) ∧
    (∀ x y, b.get (B x y) = Q x y) ∧
    ∃ δ > (0 : ℝ), ∃ C, ∀ x, ‖x‖ < δ →
      ∃ w, NLSol p.east p.v (Icc 0 P) w ∧ w.Class (⌈J⌉₊ + 10) (Icc 0 P) ∧
        w.pair 0 = b.emb x ∧
        DE.Core (w.pair P) ∧
        Phase.gauge J (w.pair P - b.emb (b.M x) - B x x) (C * ‖x‖ ^ 3)

/-- Same setup on the E-chamber; only extension of the
local fields beyond the chamber may differ. -/
structure Agrees (s s' : Setup) : Prop where
  keys : s.Keys s'
  localS : EqOn s'.localS.uncurry s.localS.uncurry (sp ⁻¹' DE.disk)
  recvX : s'.recvX = s.recvX
  recvC : s'.recvC = s.recvC
  sendX : s'.sendX = s.sendX
  sendC : s'.sendC = s.sendC
  recvA : s'.recvA = s.recvA
  sendA : s'.sendA = s.sendA

namespace Example

abbrev interval (ex : Example d) : Set ℝ := Ico 0 ex.ε
abbrev top (ex : Example d) : ℝ := 0.01 * ex.S

/-- Continuity of the example and spectral basis at σ. -/
def Continuous (ex : Example d) (σ : ℝ) : Prop :=
  let k := ⌈0.02 * ex.S⌉₊
  let l := 𝓝[ex.interval] σ
  let p := ex.cyl σ
  (Iso k univ).Tendsto (fun t => (ex.cyl t).u) l p.u ∧
  (Iso k univ).Tendsto (fun t => (ex.cyl t).v) l p.v ∧
  ∀ x, (Phase.gauge ex.top).Tendsto (fun t => (ex.block t).emb x) l ((ex.block σ).emb x)

/-- A and B on the same example. -/
structure Claims (ex : Example d) (G : Network)
    (A : V d →L[ℝ] V d) (Q : V d →L[ℝ] V d →L[ℝ] V d) : Prop where
  period : 1 ≤ ex.P
  size : 10 ^ 12 ≤ ex.S
  pos : 0 < ex.ε
  interior : ∃ θ, ∃ rates : Frame.Rates, ∃ γ C, |rates.s - ex.S| < 0.01 ∧
    ∀ σ ∈ ex.interval,
      West G θ rates ex.P γ C (ex.cyl σ).west (ex.cyl σ).u
  expansion : ∃ γ > 0, ∀ σ ∈ ex.interval,
    (ex.cyl σ).Replies ex.P ex.S γ (ex.step σ) (ex.block σ) ∧
      (∀ z ∈ eig (ex.block σ).M, Real.exp (-γ) < ‖z‖)
  linear : ∀ σ ∈ ex.interval, (ex.block σ).M = 1 + σ • A
  quadratic : ∀ σ ∈ ex.interval, Quadratic Q ex.P ex.top (ex.cyl σ) (ex.block σ)
  stable : ∀ σ ∈ Ioo 0 ex.ε, (ex.step σ).Stable DE ex.P ex.top
  equipment : ∃ i e : Setup, i.RightI ⊤ ex.P ∧ e.RightE ⊤ ex.P ∧ ∀ σ ∈ ex.interval,
    (ex.cyl σ).west = i ∧ Agrees e (ex.cyl σ).east
  clearance : ∃ δ > 0, ∀ σ ∈ ex.interval, Clearance ex.P δ (ex.cyl σ).u (ex.cyl σ).v
    (ex.cyl σ).west.locus (ex.cyl σ).east.locus
  continuous : ∀ σ ∈ ex.interval, ex.Continuous σ
  obstruction :
    let p := ex.cyl 0
    Obstruction.Property ex.P (ballE 0.130) p.eScene p.v (ex.block 0).emb Q ex.top

end Example

def TheoremAB : Prop :=
  ∀ (d : ℕ) (G : Network) (A : V d →L[ℝ] V d) (Q : V d →L[ℝ] V d →L[ℝ] V d)
    (M : ℝ), 0 < d → Hurwitz A → (∀ x y, Q x y = Q y x) →
    ∃ ex : Example d, M ≤ ex.S ∧ ex.Claims G A Q

end

/-!
# IV.C: counting extensions

In examples as in A and B. The list can consist entirely of zeros: then
*all* the periodic exteriors we count are attracting.

For small positive σ the representatives give exactly the requested
list. They inhabit a common neighborhood, the classification there
being up to periodic changes of coordinates fixing the interior. Even
if we compare the physical exteriors unmarked, the list has no duplicates.

See also

* `Cylinder.Sound.cuff` for the agreement on an open collar
  (all representatives are in gauge and share the interior chart).
* `Regauge.Candidate`, `Regauge.Exhausts` for counting competitors,
  not assumed to be in gauge.
* `IsoChamber.Isometric` for the maps excluded, which need not respect
  any interior data, or even be periodic.
* `Step` and `Block` for the expanding chamber return and its splitting
  (finite block + exponentially decaying complement).
* `Attracts` for the exponential estimate on supported perturbations.
-/

open Stabilization.Branching
open Set Filter SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground Stabilization.Regauge
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

local notation "Y" => Ten ℝ

variable {d : ℕ} {ι : Type}

namespace Example

/-- Regularity/topology used to count extensions (not to be confused with
the regularity of representatives, which can be made arbitrarily high). -/
def searchOrder : ℕ := 602000

/-- Representatives indexed by a type (in the theorem: a finite list). -/
structure ListAt (ex : Example d) (indices : ι → ℕ) (η C σ : ℝ)
    (v : ι → Ground Y) : Prop where
  candidate (i) : Candidate searchOrder ex.P (ex.cyl σ).v (v i)
  base : ∃ i, v i = (ex.cyl σ).v
  size (i) : Iso ⌈0.02 * ex.S⌉₊ univ (v i - (ex.cyl σ).v) (C * σ)
  exhausts : Exhausts searchOrder ex.P (ex.cyl 0).v η (ex.cyl σ).east (ex.cyl σ).v (range v)
  spectrum : 0 < σ → ∀ i,
    ∃ γ > 0, ∃ r, ∃ b : Block Y d,
      Cylinder.Replies { ex.cyl σ with v := v i } ex.P ex.S γ r b ∧
        ReturnIndex (indices i) b.M
  distinct : 0 < σ → ∀ i j,
    IsoChamber.Isometric (rflip 0.130) (physical (v i)) (physical (v j)) → i = j
  attraction : 0 < σ → ∀ i, indices i = 0 → ∀ j : ℕ, 600000 ≤ j → (j : ℝ) ≤ ex.top →
    Attracts (ex.cyl σ).east (v i) j

/-- η specifies one counting neighborhood for all small σ, containing
all the representatives and exhausted by them up to periodic changes
of coordinates fixing the interior. At zero all representatives
reduce to `(ex.cyl 0).v` (by `size`). -/
def Many (ex : Example d) (indices : ι → ℕ) : Prop :=
  ∃ η > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ᶠ σ in nhdsWithin 0 ex.interval, ∃ v, ex.ListAt indices η C σ v ∧
      ∀ i, Iso searchOrder univ (v i - (ex.cyl 0).v) η

end Example

/-- In particular `indices` can be identically zero. -/
def TheoremC : Prop :=
  ∀ (m : ℕ) (indices : Fin (2*m) → ℕ) (G : Network) (M : ℝ),
    0 < m → (∃ i, indices i = 0) →
    ∃ (d : ℕ) (A : V d →L[ℝ] V d) (Q : V d →L[ℝ] V d →L[ℝ] V d)
      (ex : Example d),
      0 < d ∧ Hurwitz A ∧ (∀ x y, Q x y = Q y x) ∧
        (∀ x, Q x x = 0 → x = 0) ∧ M ≤ ex.S ∧
        ex.Claims G A Q ∧ ex.Many indices

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public
