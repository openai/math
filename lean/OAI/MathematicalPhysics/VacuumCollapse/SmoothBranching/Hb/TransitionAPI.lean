module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI

/-!
# Differential of optical readings and transitions

Differentials here are used without slippage or tilt.

* Basic differential formulas at a point of acceptance.
* Comparison at a mounting, between different kits and through
  repetition. Includes comparison tangentially to zero detuning,
  given submersion on detuning rows.
* Infinitesimal gauge invariance at a mounting (top tier).

See Hb6.5.

-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb

set_option autoImplicit false

noncomputable section

open Filter Set Matrix Code
open scoped Topology
open scoped ContDiff Matrix.Norms.Elementwise
open Bichar hiding Phase

set_option genSizeOf false
set_option genInjectivity false

/-- Admissible variations for differential calculus at a point of
acceptance, with metric regular to this same order. -/
structure Variation (j : Job) (U : Set (V 4)) (v : Met) : Prop where
  cd : ∀ x ∈ interior U, ContDiffAt ℝ (1 + j.loss : ℕ) v x
  symm : ∀ x ∈ interior U, (v x).IsSymm
  periodic : Function.Periodic v (tx j.P 0)

namespace Variation

variable {j : Job} {U : Set (V 4)} {v w : Met}

theorem zero : Variation j U 0 :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => isSymm_zero, fun _ => rfl⟩

theorem add (hv : Variation j U v) (hw : Variation j U w) :
    Variation j U (v + w) :=
  ⟨fun x hx => (hv.cd x hx).add (hw.cd x hx),
   fun x hx => (hv.symm x hx).add (hw.symm x hx), hv.periodic.add hw.periodic⟩

theorem smul (hv : Variation j U v) (a : ℝ) :
    Variation j U (a • v) :=
  ⟨fun x hx => contDiffAt_const.smul (hv.cd x hx), fun x hx => (hv.symm x hx).smul a,
    fun x => congrArg (a • ·) (hv.periodic x)⟩

theorem neg (hv : Variation j U v) : Variation j U (-v) := by simpa using hv.smul (-1)

theorem sub (hv : Variation j U v) (hw : Variation j U w) :
    Variation j U (v - w) :=
  sub_eq_add_neg v w ▸ hv.add hw.neg

theorem mono (hv : Variation j U v) {W} (hs : W ⊆ U) : Variation j W v :=
  ⟨fun x hx => hv.cd x (interior_mono hs hx), fun x hx => hv.symm x (interior_mono hs hx),
    hv.periodic⟩

theorem repeatP (hv : Variation j U v) (n : ℕ) : Variation (j.repeatP n) U v := by
  refine ⟨hv.cd, hv.symm, ?_⟩
  have he : tx (j.repeatP n).P (0 : V 3) = n • tx j.P 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← tx_smul, smul_zero]
    rfl
  rw [he]
  exact hv.periodic.nsmul n

end Variation

namespace MarkKit

variable (k : MarkKit) (j : Job)

def dEval (g : Met) (z : Knob → ℝ) (v : Met) (dz : Knob → ℝ) (r : Row) : ℝ :=
  deriv (fun t : ℝ => k.eval j (g + t • v) (z + t • dz) 0 0 r) 0

def dDetune (g v : Met) (n : Node) : ℝ :=
  deriv (fun t : ℝ => k.detune j (g + t • v) n) 0

def dRed (g v : Met) : Frame.Rates :=
  deriv (fun t : ℝ => k.red j (g + t • v)) 0

structure BasePoint (U : Set (V 4)) (g : Met) (z : Knob → ℝ) : Prop where
  works : k.Works j 1
  accepts : k.Accepts j U g z 0
  metric : MetricOn (1 + j.loss) (interior U) g

/-- Differential formula. -/
structure ReadingDerivative (g : Met) (z : Knob → ℝ)
    (v : Met) (dz : Knob → ℝ) (G : ℝ → Met) (Z : ℝ → Knob → ℝ) : Prop where
  detune {n} (hn : n ∈ j.c.nodes) :
    HasDerivAt (fun t => k.detune j (G t) n) (k.dDetune j g v n) 0
  red : HasDerivAt (fun t => k.red j (G t)) (k.dRed j g v) 0
  eval {r} (hr : r ∈ j.rows) :
    HasDerivAt (fun t => k.eval j (G t) (Z t) 0 0 r) (k.dEval j g z v dz r) 0

/-- Linear on variations. -/
structure Linear (U : Set (V 4)) (g : Met) (z : Knob → ℝ) : Prop where
  detune_add {v w} (hv : Variation j U v) (hw : Variation j U w)
      {n} (hn : n ∈ j.c.nodes) :
    k.dDetune j g (v + w) n = k.dDetune j g v n + k.dDetune j g w n
  detune_smul {v} (hv : Variation j U v) (a : ℝ) {n} (hn : n ∈ j.c.nodes) :
    k.dDetune j g (a • v) n = a • k.dDetune j g v n
  red_add {v w} (hv : Variation j U v) (hw : Variation j U w) :
    k.dRed j g (v + w) = k.dRed j g v + k.dRed j g w
  red_smul {v} (hv : Variation j U v) (a : ℝ) :
    k.dRed j g (a • v) = a • k.dRed j g v
  eval_add {v w} (hv : Variation j U v) (hw : Variation j U w)
      (dz dz') {r} (hr : r ∈ j.rows) :
    k.dEval j g z (v + w) (dz + dz') r = k.dEval j g z v dz r + k.dEval j g z w dz' r
  eval_smul {v} (hv : Variation j U v) (a : ℝ) (dz) {r} (hr : r ∈ j.rows) :
    k.dEval j g z (a • v) (a • dz) r = a • k.dEval j g z v dz r

theorem dDetune_zero (g : Met) (n) : k.dDetune j g 0 n = 0 := by simp [dDetune]

theorem dRed_zero (g : Met) : k.dRed j g 0 = 0 := by simp [dRed]

theorem dEval_zero (g : Met) (z r) : k.dEval j g z 0 0 r = 0 := by simp [dEval]

/-- Submersion on detuning rows. -/
def Submersive (U : Set (V 4)) (g : Met) : Prop :=
  ∀ b : Node → ℝ, ∃ v, Variation j U v ∧ ∀ n ∈ j.c.nodes, k.dDetune j g v n = b n

/-- Knobs related by just an offset adjustment. -/
def ByOffset (j : Job) (z z' : Knob → ℝ) : Prop :=
  ∀ a, ¬(a ∈ j.knobs ∧ a.isOffset) → z a = z' a

/-- Comparison of differentials with a second kit (possibly with changed period). -/
structure Transition (U : Set (V 4)) (g : Met) (z : Knob → ℝ)
    (k' : MarkKit) (j' : Job) (z' : Knob → ℝ) (factor : ℝ) : Prop where
  detune {v} (hv : Variation j U v) {n} (hn : n ∈ j.c.nodes) :
    k'.dDetune j' g v n = factor * k.dDetune j g v n
  red {v} (hv : Variation j U v) :
    k'.dRed j' g v = k.dRed j g v
  eval (hs : k.Submersive j U g) {v} (hv : Variation j U v)
      (hd : ∀ n ∈ j.c.nodes, k.dDetune j g v n = 0) (dz) :
    ∃ dz', ByOffset j dz dz' ∧
      ∀ r ∈ j.rows, k'.dEval j' g z' v dz' r = k.dEval j g z v dz r

end MarkKit

open MarkKit

class TransitionAPI : Prop where
  linear {j k U g z} (h : BasePoint k j U g z) :
    k.Linear j U g z
  /-- Differential as derivative on straight lines. -/
  straight {j k U g z v} (h : BasePoint k j U g z)
      (hv : Variation j U v) (dz) :
    k.ReadingDerivative j g z v dz (fun t => g + t • v) (fun t => z + t • dz)
  /-- Differential as derivative along metric and knob motions. -/
  path {j k U g z v dz G Z} (h : BasePoint k j U g z)
      (hv : Variation j U v)
      (hg : MetricPath j (2 + j.loss) (interior U) G 0)
      (he : G 0 = g)
      (hdg : ∀ x ∈ interior U, HasDerivAt (fun t => G t x) (v x) 0)
      (hz : KnobPath j 1 Z 0)
      (he' : Z 0 = z)
      (hdz : ∀ a ∈ j.keys, HasDerivAt (fun t => Z t a) (dz a) 0) :
    k.ReadingDerivative j g z v dz G Z

  /-- The differential ignores inactive keys and data off the footprint. -/
  congr {j k U} {g g' : Met} {z z'} {v v' : Met} {dz dz'}
      (h : BasePoint k j U g z) (hv : Variation j U v)
      (gp : Function.Periodic g' (tx j.P 0))
      (vp : Function.Periodic v' (tx j.P 0))
      (hg : EqOn g g' (interior U))
      (hdg : EqOn v v' (interior U))
      (hz : EqOn z z' ↑j.keys)
      (hdz : EqOn dz dz' ↑j.keys) :
    (∀ n ∈ j.c.nodes, k.dDetune j g v n = k.dDetune j g' v' n) ∧
    k.dRed j g v = k.dRed j g' v' ∧
    (∀ r ∈ j.rows, k.dEval j g z v dz r = k.dEval j g' z' v' dz' r)

  /-- Persistence of exact detuning and bridge at zero.
  A bridges-only variant of `MarkAPI.privacy`, only requiring
  agreement along bridges. -/
  privacy_detune {ι : Type} {j : Job} {k : MarkKit} {m U} {l : Filter ι}
      {g : ι → Met} {g₀ z} {p : Program}
      (hw : k.Works j m) (hm : k.Mounted j U g₀ z p)
      (hg : TendsMetric j j.loss (interior U) l g g₀)
      (hq : ∀ᶠ i in l, ∀ n ∈ j.c.nodes, ∀ t ∈ Icc 0 j.P,
        g₀ =ᶠ[𝓝 (p.bridgePoint g₀ n t)] g i) :
    ∀ᶠ i in l, ∀ n ∈ j.c.nodes,
      k.detune j (g i) n = 0 ∧ ((k.setting n).cell (g i)).dir 0 = p.bridge n

  /-- Through repetition. -/
  repeatP {j : Job} {k k' : MarkKit} {U g z z' p} {n : ℕ}
      (hn : 0 < n)
      (hw : k.Works j 1) (hw' : k'.Works (j.repeatP n) 1)
      (h : k.Mounted j U g z p)
      (h' : k'.Mounted (j.repeatP n) U g z' p)
      (hg : MetricOn (1 + j.loss) (interior U) g) :
    k.Transition j U g z k' (j.repeatP n) z' ((n : ℝ) ^ 2)

  /-- Gauge: infinitesimal Lie derivative on the physical metric,
  put back in periodic scale. At a mounting, gives no variation of detuning
  or of red rates; on other rows it is cancelled with an auxiliary variation.
  The hypothesis on `v` requires the formula only in the interior. -/
  gauge {j : Job} {k : MarkKit} {U g z p} {X : V 4 → V 4} {v : Met}
      (ht : j.tier = .top)
      (hw : k.Works j 1)
      (h : k.Mounted j U g z p)
      (hg : MetricOn (3 + j.loss) (interior U) g)
      (xp : Function.Periodic X (tx j.P 0))
      (xc : ∀ x ∈ interior U, ContDiffAt ℝ (3 + j.loss : ℕ) X x)
      (vp : Function.Periodic v (tx j.P 0))
      (he : ∀ x ∈ interior U,
        v x = fderiv ℝ g x (X x) + ((jacmat X x)ᵀ * g x + g x * jacmat X x) -
          (2 * X x 0) • g x) :
    Variation j U v ∧
      (∀ n ∈ j.c.nodes, k.dDetune j g v n = 0) ∧ k.dRed j g v = 0 ∧
      ∃ dz, (∀ a, a ∉ j.knobs → dz a = 0) ∧ ∀ r ∈ j.rows, k.dEval j g z v dz r = 0

theorem Job.repeatP_one (j : Job) : j.repeatP 1 = j := by simp [Job.repeatP]

/-- Changing kit, same period. -/
theorem TransitionAPI.transfer [TransitionAPI]
    {j : Job} {k k' : MarkKit} {U g z z' p}
    (hw : k.Works j 1) (hw' : k'.Works j 1)
    (h : k.Mounted j U g z p)
    (h' : k'.Mounted j U g z' p)
    (hg : MetricOn (1 + j.loss) (interior U) g) :
    k.Transition j U g z k' j z' 1 := by
  simpa [Job.repeatP_one] using
    TransitionAPI.repeatP (k' := k') (z' := z') Nat.zero_lt_one hw
      (j.repeatP_one.symm ▸ hw') h (j.repeatP_one.symm ▸ h') hg

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb
