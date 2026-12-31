module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Channel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAndSupportConstructions
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

/-- Pairing at a shot. -/
def Shot.pairs (s : Shot) (Ω : Set AsymptoticVector3)
    (x y : AsymptoticVector3 → AsymptoticVector3) : 𝓡 :=
  s.vol Ω fun p => x p ⬝ᵥ y p

namespace Spool
variable [p : Params]

/-- Pairing over label spacetime, physical volume. -/
def pairs (v : Venue) (g : Vie) (x y : FieldOn AsymptoticVector3) : 𝓡 :=
  intervalIntegral start finish fun t => (g.shot t).pairs v.b.Ω (slice x t) (slice y t)

/-! ## Decision times and design scales -/

/-- Distance to launch threshold, in mesh units, adjusted for phase. -/
def nodeDepth : 𝓡 := (finish - hand 20) / mesh - phase

theorem le_center (z : 𝓡) : hand 20 ≤ center z ↔ z ≤ nodeDepth := by
  rw [center, nodeDepth, le_sub_comm, le_sub_iff_add_le (a := z),
    le_div_iff₀ mesh_pos, mul_comm]

theorem nodeDepth_nonneg : 0 ≤ nodeDepth := by
  have m : mesh ≤ 1 := by
    refine (col_lt zero_le_one ?_).le
    rw [norm_mesh, norm_one, Real.exp_lt_one_iff, neg_neg_iff_pos]
    exact Params.B_pos _ _
  rw [← le_center, center, zero_add, le_sub_iff_add_le]
  calc
    hand 20 + mesh * phase ≤ 0.301 + 1 * (1 / 2) :=
      add_le_add (hand_bounds (by rw [norm_ofNat_col])).2.le
        (mul_le_mul m phase_band.2 phase_pos.le zero_le_one)
    _ ≤ 1 := by norm_num
    _ ≤ finish := HarmonicTransfer.Slot.one_lt_last.le

/-- Number of decision times. -/
def count : StepCount where
  n := cfloor nodeDepth + 1
  int := add_mem (cfloor_mem _) (one_mem _)
  one := le_add_of_nonneg_left ((le_cfloor (zero_mem _)).mpr nodeDepth_nonneg)

/-- Nodes numbered backwards from the end. -/
abbrev Node := Index.Range count

/-- Center time: numbered mesh ticks backwards from finish, with phase shift. -/
def time (i : Node) : 𝓡 := center (Index.encode i)

/-- Signal/cloak indices. -/
abbrev Pin (n : ℕ) := Node × Fin n

/-- Early spatial design budget. -/
abbrev spaceOld (v : Venue) : Box AsymptoticVector3 := Box.jet v.b.Ω (ball (cost 548))

/-- Spacetime design budget. -/
abbrev plan := design (cost 548) (pace (hand 14) (cost 640) (cost 686))

/-! ## Workspace -/

/-- A collar. -/
structure Pad (v : Venue) (K L : Set AsymptoticVector3) : Prop where
  closed : KSet K
  subset : K ⊆ L
  mask : ∃ u : AsymptoticVector3 → 𝓡, Tab (spaceOld v) u (cost 548) ∧ Inside v.b.Ω L u ∧
    ∀ x ∈ K, u =ᶠ[nhds x] (1 : AsymptoticVector3 → 𝓡)

/-- Workspace layers from `base` (game data live here) to `v.R` (momentum
and control) to `v.Q` (communication). Use collars as needed for
smooth cutoffs. `ink` and `work` are layers for divergence input/output;
on `shelf` we have room for a transmission via a spare point separated
from the main data on `desk`. -/
structure Room where
  base : Set AsymptoticVector3
  pen : Set AsymptoticVector3
  ink : Set AsymptoticVector3
  work : Set AsymptoticVector3
  desk : Set AsymptoticVector3
  shelf : Set AsymptoticVector3
  stash : Set AsymptoticVector3

structure Room.OK (r : Room) (v : Venue) (g : Vie) : Prop where
  base : Pad v r.base r.pen
  pen : Pad v r.pen r.ink
  ink : r.ink ⊆ r.work
  work : Pad v r.work v.R
  core : Pad v v.R r.desk
  desk : r.desk ⊆ r.shelf
  shelf : Pad v r.shelf r.stash
  stash : Pad v r.stash v.Q
  space : ∃ y, (∀ x, ‖x - y‖ ≤ (cost 548)⁻¹ → x ∈ r.shelf) ∧
    ∀ i : Node, ∀ x ∈ r.desk, (cost 548)⁻¹ ≤ ‖g.Y (time i, x) - g.Y (time i, y)‖

/-- Access to a compact scalar divergence kernel at the decision times. -/
def DivOK (g : Vie) (r : Room) : Prop :=
  ∃ (B : ℝ) (I : Set 𝓡) (w : 𝓡 → ℝ) (Γ : Moments.Profile) (R : Moments.ScalarKernel),
    1 < B ∧ Moments.bill B ≤ cost 548 ∧
    (∀ i, time i ∈ I ∧ 0 ≤ w (time i) ∧
      (g.shot (time i)).Y '' r.ink ⊆ Moments.tube (B ^ 100)⁻¹ Γ (time i) ∧
      Moments.tube B⁻¹ Γ (time i) ⊆ (g.shot (time i)).Y '' r.work) ∧
    R.Good B I w Γ

/-! ## Game data -/

/-- A translation lift (`P`, acts on a vector to give a test of
that mean), cloaks and incident sensors. -/
structure Game (n : ℕ) where
  P : FieldOn AsymptoticMatrix3
  cloak : Pin n → AsymptoticVector3 → AsymptoticVector3
  hear : Pin n → FieldOn AsymptoticVector3

variable {n : ℕ}

/-- Translation impulse response on a lift. -/
def effect (s : Shot) (Ω : Set AsymptoticVector3)
    (f : AsymptoticVector3 → AsymptoticVector3) : AsymptoticVector3 :=
  s.vol Ω fun x => (s x).L.Av *ᵥ f x - (s x).B *ᵥ s.tr Ω f x

/-- Temporal design budget. -/
abbrev clock (v : Venue) : Box 𝓡 :=
  ⟨v.b.U, wide, plan.pace, ∅, 0⟩

/-- A bounded fundamental matrix for the effective action on impulse.
Writing μ for physical volume (`Shot.vol`), L*(f) for the integrand in
`effect`, we require U′ + μ L* P U = 0 and have bounds also on U′ and
the inverse. Thus we can use variation of parameters at low cost,
to adjust tests for mean constraints. This and direct impulse control
are crucial to avoiding runaway losses over long time. -/
structure Gauge (v : Venue) (g : Vie) (a : Game n) (U V : 𝓡 → AsymptoticMatrix3) : Prop where
  u : Tab (clock v) U (cost 548)
  d : Tab (clock v) (dirDerivWithin univ 1 U) (cost 548)
  vprice : Tab (clock v) V (cost 548)
  id : ∀ t ∈ span, U t * V t = 1
  ode : ∀ t ∈ span, ∀ c,
    (dirDerivWithin univ 1 U t) *ᵥ c +
      effect (g.shot t) v.b.Ω (fun x => a.P (t, x) *ᵥ (U t *ᵥ c)) = 0

variable [NeZero n]

/-- Requirements for a game. All game data fixed before channel construction. -/
structure Game.OK (a : Game n) (v : Venue) (g : Vie) (r : Room) : Prop where
  room : r.OK v g
  curl : v.b.Holds r.base g.B
  div : DivOK g r
  lift : v.b.Holds r.base a.P
  price : Tab (plan.box v.b) a.P (cost 548)
  slope : Tab (plan.box v.b) (dot a.P) (cost 548)
  mean : ∀ t ∈ span, ∀ c,
    (g.shot t).vol v.b.Ω (fun x => a.P (t, x) *ᵥ c) = c
  gauge : ∃ U V, Gauge v g a U V

  outer : ∀ i, Inside v.b.Ω r.base (a.cloak i)
  budget : Bill (spaceOld v) a.cloak (cost 548)
  meanFree : ∀ i, (g.shot (time i.1)).vol v.b.Ω (a.cloak i) = 0

  inner : ∀ i, v.b.Holds r.base (a.hear i)
  hear : Bill (plan.box v.b) a.hear (cost 641)
  derivative : ∀ i, Tab (plan.box v.b) (dot (a.hear i)) (cost 641)
  buffer : ∀ i, ∀ p ∈ v.b.slab wide, a.hear i p ≠ 0 →
    p.1 < time i.1 - mesh

/-! ## Uniform test and performance specs -/

/-- Intended cloak at a node. -/
def aim (v : Venue) (g : Vie) (a : Game n) (c : Contest (Pin n)) (s : Team)
    (i : Node) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ∑ j : Fin n, (c.signal (i, j) - pairs v g (a.hear (i, j)) s.Q) • a.cloak (i, j) x

/-- Hypotheses for accurate aiming: at near nodes we have scores of
the desired cloaks already within tolerance, with the translation lift
invisible to the probe (at the requested instant). -/
structure Lock (v : Venue) (g : Vie) (a : Game n) (c : Contest (Pin n)) (s : Team) :
    Prop where
  late : hand 24 ≤ c.instant
  close : ∀ i, ‖c.instant - time i‖ ≤ ‖mesh‖ →
    ‖test v s (aim v g a c s i) - c.target‖ ≤ c.tol
  blind : ∀ z, test v s (fun x => slice a.P c.instant x *ᵥ z) = 0

/-- Admissible contest: the incident is harmonic-type, invisible
against P, and its primitive is small and has even smaller increments
on short intervals. d controls an enhanced size estimate, potentially
sharper than the nominal contest budget.

Score dichotomy (`forecast`): either a coarse response bound (in d)
will suffice to hit target with tolerance, or we can use `Lock`. -/
structure Trial (v : Venue) (g : Vie) (a : Game n) (c : Contest (Pin n)) (s : Team)
    (d : ℝ) : Prop where
  contest : c.OK
  sizes : d ∈ Icc 0 (cost 548 * c.size)
  reg : RegularOn s.Q v.b.dom
  harmonic : ∀ p ∈ v.b.slab span, STF (g.jac s.Q p)
  gauge : ∀ t ∈ span, ∀ z,
    (g.shot t).pairs v.b.Ω (fun x => a.P (t, x) *ᵥ z) (slice s.Q t) = 0
  integral : ∀ t ∈ span,
    Tab ((plain 4).spatial v.b.Ω) (interval start t s.Q) (cost 548 * d)
  small : ∀ t ∈ span, ∀ r ∈ span, ‖r - t‖ ≤ ‖mesh‖ →
    Tab ((plain 4).spatial v.b.Ω) (interval t r s.Q)
      ((cost 608)⁻¹ * c.size)
  aims : ∀ i, Tab ((plain 4).spatial v.b.Ω) (aim v g a c s i) (cost 548 * d)

  probe : Tab (spaceOld v) s.probe (cost 548)
  exterior : (g.shot c.instant).Reports v.b.Ω s.probe
  forecast : (‖c.target‖ ≤ c.tol ∧ cost 551 * d ≤ c.tol) ∨ Lock v g a c s

/-- Existence of a channel stable in every admissible test. -/
def Result (v : Venue) (g : Vie) (a : Game n) : Prop :=
  ∃ (ι κ : Type) (_ : Index ι) (_ : Index κ) (C : Channel ι κ (Pin n)), C.OK v ∧
    ∀ c s d, Trial v g a c s d → C.Stable v g c s

/-- Smooth channel theorem: in smooth pressure-day geometry, design for
each game a channel with the uniform guarantee above. -/
class Spools : Prop where
  result {v : Venue} {g : Vie} : Day v g →
    ∀ {n : ℕ} [NeZero n] {a : Game n} {r : Room},
      a.OK v g r → Result v g a

end Spool
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
