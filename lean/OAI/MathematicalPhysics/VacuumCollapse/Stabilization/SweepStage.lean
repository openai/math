module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Beam.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SweepFaint
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.CrossBounds
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Packets on the whole periodic chamber

The Mc quartet interaction calculation will use this interface to the
periodic beams. Keeping the interface local in the PDE coefficients
(weak bounds are included to handle nonlocal terms later) helps separate
the single-ray transport arguments from delayed setup and multilinear
analysis.

* `Stage`: geometric data, four ray tubes per event.
* `Prepared`: one leg, with shifted single and backward responses.
* `Packet`: an uncut local profile realized by global waves.

All statements are in a fixed high frequency zoom. Hard supports and
"cores" let us distinguish exact vanishing (off the former) from
negligibility (off the latter). The crossed support estimates do *not*
require the whole tube to embed in the periodic quotient.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching

section
namespace Sweep
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter
open SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Beam
open SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open Stabilization.Branching.Rig.Probe Stabilization.Branching.Rig.Probe.Gaussian
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise Stabilization.Fixed
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "P4" => V 4

open SmoothBranching.Micro in
/-- Distance less than R after a period lattice shift. -/
def Near (P : ℝ) (y : P4) (R : ℝ) (x : P4) : Prop :=
  ∃ (n : ℤ) (k : Λ 3), dist (x + tx (n * P) (grid k)) y < R

structure Stage (m : ℕ) where
  event : Fin m → P4
  lane : Fin 4 → Fin m → Lane
  hard : Fin 4 → Fin m → Set P4
  core : Fin 4 → Fin m → Set P4
deriving Inhabited

variable {m : ℕ}

/-- Open neighborhood on which we require the local operator bounds. -/
def hall : Set P4 := {x | 0.126 < radF (sp x)}

structure Arranged (P r : ℝ) (s : Stage m) : Prop where
  core (i j) : s.core i j ⊆ s.hard i j
  hard (i j x) : x ∈ s.hard i j → 0.126 < torRadF (sp x)
  at_event (i j) : (s.lane i j).z (s.lane i j).event = s.event j
  hall (i j) : (s.lane i j).tube r ⊆ hall
  crossing (i j) : Metric.ball (s.event j) (r ^ (0.45 : ℝ)) ⊆
    {x ∈ (s.lane i j).tube r |
      (s.lane i j).gate₂ < x 0 ∧ 0.138 < radF (sp x)}
  near (i j x) : Near P (s.event j) (r ^ (0.45 : ℝ)) x → x ∈ s.hard i j
  clash {i i' j j' x} : i ≠ i' → x ∈ s.hard i j → x ∈ s.hard i' j' →
    j = j' ∧ 0.138 < torRadF (sp x)
  focus {i i' j x} : i ≠ i' → x ∈ s.core i j → x ∈ s.core i' j →
    Near P (s.event j) (r ^ (0.495 : ℝ)) x

abbrev Op := Ground (LC SymIx ℝ)
abbrev Diff2 := Ground (Jet2 G →L[ℝ] G)

/-- Generic local second-order operator. -/
def apply2 (d : Diff2) (f : P4 → G) : P4 → G :=
  fun x => d.uncurry x (j2 f x)

/-- Adjoint beam source in uncut coordinates after removing
the full complex phase. -/
def emitter (r : ℝ) (φ : P4 → ℂ) (d : Diff2) (A : CField) : CField :=
  osc r (-φ) (r ^ 2 • complexify (apply2 d) (osc r φ A))

variable [Zoom]

structure Active (B : Hy BackgroundE) (P : Hy ℝ) (s : Hy (Stage m)) : Prop where
  time : P ≐[mac] 1
  pos : Ev (0 < P)
  arranged : Ev (Arranged P r s)
  base (i : Fin 4) (j : Fin m) : Base B (s.lane i j)

/-- Operator near the base reduced operator. Closeness is only tested
in the hall; on the whole chamber we also need mild bounds, including
periodicity. -/
structure Drift (B : Hy BackgroundE) (P : Hy ℝ) (l : Hy Op)
    (Δ : Hy (P4 → Mat 4 4)) : Prop where
  op : Mild P l
  close {x : Hy P4} : Ev (x ∈ hall) →
    AllJetAt subp r (l.uncurry - B.L) x
  principal {x : Hy P4} : Ev (x ∈ hall) →
    AllJetAt subp (r ^ 2) (fun y => (l.uncurry y).a - B.a y - r • Δ y) x
  leading {x : Hy P4} : Ev (x ∈ hall) → AllJetAt subp 1 Δ x
  early : Ev (∀ x ∈ hall, radF (sp x) < 0.130 → l.uncurry x = B.L x)

structure Quiet (P : Hy ℝ) (s : Hy (Stage m)) (i : Fin 4) (j : Fin m)
    (v : Hy (Ground G)) : Prop where
  faint : Faint P v
  slope (k : ℕ) (x : Hy P4) : JetAt subp k (r⁻¹ ^ k) v.uncurry x
  hard : Ev (∀ x ∉ s.hard i j, v.uncurry =ᶠ[𝓝 x] 0)
  core {x : Hy P4} : Ev (x ∉ s.core i j) → NullJet v.uncurry x

structure Packet (P : Hy ℝ) (s : Hy (Stage m)) (i : Fin 4) (j : Fin m)
    (φ : Hy (P4 → ℂ)) (A : Hy CField) (v : Hy (Ground G)) : Prop
    extends Quiet P s i j v where
  match_ball : Ev (∀ x ∈ Metric.ball (s.event j) (r ^ (0.45 : ℝ)),
    v.uncurry x = (2 : ℝ) • Gaussian.realPart (osc r φ A x))

/-- A forward beam for `l`, with the possibility of sending a matched
adjoint beam with linear source on it. -/
structure Fired (B : Hy BackgroundE) (P : Hy ℝ) (s : Hy (Stage m)) (i : Fin 4) (j : Fin m)
    (k : Hy (Ten ℂ)) (φ : Hy (P4 → ℂ)) (l : Hy Op) (Δ : Hy (P4 → Mat 4 4))
    (A : Hy CField) (v : Hy (Ground G)) : Prop where
  shift : Shift B (s.lane i j) l.uncurry Δ
  incident : Incident B (s.lane i j) k φ l.uncurry Δ A
  packet : Packet P s i j φ A v
  residual {x : Hy P4} : Ev (0.1275 ≤ torRadF (sp x)) →
    NullJet (LC.run l v).uncurry x
  return_beam {d : Hy Diff2} : Mild P d → Decays (s.lane i j) (emitter r φ d A) →
    ∃ (A' : Hy CField) (w : Hy (Ground G)),
      ReturnBeam B (s.lane i j) φ l.uncurry Δ (emitter r φ d A) A' ∧
      Packet P s i j φ A' w ∧
      ∀ ⦃x : Hy P4⦄, Ev (0.1275 ≤ torRadF (sp x)) →
        NullJet (r • (LC.run (LC.formal l) w).uncurry - r ^ 2 • apply2 d v.uncurry) x

/-- A forward beam at the base point, compatible with beams on
perturbed backgrounds using a common phase. -/
structure Prepared (B : Hy BackgroundE) (P : Hy ℝ) (s : Hy (Stage m)) (i : Fin 4) (j : Fin m)
    (k : Hy (Ten ℂ)) (φ : Hy (P4 → ℂ)) (w : Hy (Ground G)) : Prop
    extends Quiet P s i j w where
  phase : Beam.Phase B (s.lane i j) φ
  residual {x : Hy P4} : Ev (0.1275 ≤ torRadF (sp x)) →
    NullJet (LC.run (fun t z => B.L (tx t z)) w).uncurry x
  constraint {x : Hy P4} : Ev (0.1275 ≤ torRadF (sp x)) →
    NullJet (Reduced.dConstraint B.p B.u 0 w.uncurry) x
  shift {l : Hy Op} {Δ : Hy (P4 → Mat 4 4)} : Drift B P l Δ →
    ∃ A v, Fired B P s i j k φ l Δ A v ∧
      Ev (∀ t z, torRadF z < 0.130 → v t z = w t z)

end Sweep
end

/-!
## Operations on negligible jets

At fixed depth 1 these are exactly jets negligible with respect to the
polynomial budget.
-/

namespace Beam.NullJet
open scoped SmoothBranching.Ultra.Grow
open Stabilization.Branching

open Filter SmoothBranching.Ultra SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom
open scoped Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

local notation "P4" => V 4

variable [Zoom]
variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : Hy P4} {f : Hy (P4 → E)} {u : Hy (P4 → F)}

section
variable [Depth]

lemma map (h : NullJet f x) (L : E →L[ℝ] F) : NullJet (fun y => L (f y)) x :=
  fun n => (h n).map L

lemma prodMk (h : NullJet f x) (g' : NullJet u x) :
    NullJet (fun y => (f y, u y)) x :=
  fun n => (h n).prodMk (g' n)

lemma pi {ι : Type*} [Fintype ι] {H : ι → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
    {v : Hy (P4 → (i : ι) → H i)}
    (h : ∀ i, NullJet (fun y => v y i) x) : NullJet v x :=
  fun n => .pi fun i => h i n

protected lemma fderiv (h : NullJet f x) : NullJet (fderiv ℝ f) x :=
  fun n => (h n).fderiv

protected lemma pd (h : NullJet f x) (i : Fin 4) : NullJet (SmoothBranching.pd i f) x :=
  fun n => (h n).pd i

lemma unit (h : NullJet f x) : AllJetAt subp 1 f x := by simpa using h 0

end

open scoped Stabilization.Fixed

variable [Early]

lemma iff_poly : NullJet f x ↔ ∀ k : ℕ, Ev (ContDiffAt ℝ k f x) ∧ jnorm k f x ≺[poly] 1 :=
  ⟨fun h k => ⟨(h.unit k).cd, Fixed.all_powers.mpr fun n => (h n k).bound⟩,
    fun h n k => ⟨(h k).1, Fixed.all_powers.mp (h k).2 n⟩⟩

lemma tiny (h : NullJet f x) (k : ℕ) : jnorm k f x ≺[poly] 1 :=
  (iff_poly.mp h k).2

lemma tiny_val (h : NullJet f x) : ‖f x‖ ≺[poly] 1 :=
  Fixed.all_powers.mpr fun n => (h n).val

lemma of_poly {A : Hy ℝ} (h : AllJetAt poly A f x) (ha : A ≺[poly] 1) : NullJet f x :=
  iff_poly.mpr fun k => ⟨(h k).cd, by ugrow [(h k).bound, ha]⟩

lemma bilinearPoly (L : E →L[ℝ] F →L[ℝ] G)
    (h : NullJet f x) (g' : AllJetAt poly 1 u x) :
    NullJet (fun y => L (f y) (u y)) x := by
  refine iff_poly.mpr fun k => ?_
  have hk : JetAt poly k (jnorm k f x) f x := ⟨(h.unit k).cd, .refl _⟩
  have hj := hk.bilinear L (g' k) (.const _)
  exact ⟨hj.cd, by ugrow [hj.bound, h.tiny k]⟩

lemma clm_applyPoly {L : Hy (P4 → E →L[ℝ] F)}
    (h : NullJet f x) (g' : AllJetAt poly 1 L x) :
    NullJet (fun y => L y (f y)) x :=
  h.bilinearPoly (.flip (.id ..)) g'

end Beam.NullJet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
