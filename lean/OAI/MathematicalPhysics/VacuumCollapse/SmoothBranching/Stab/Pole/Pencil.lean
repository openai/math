module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open Stabilization

/-!
# Bordered pole response of the ordinary wave seam

Cf. IV Hm5. Here the extra actuators and sensor rows are smooth,
compactly supported before folding (`Device`). Neither row nor column
needs to be supported within the basic slab.

`PBH`: every ordinary seam fault can be compensated using actuators.
`Regular`: zero reading detects the zero actuator/wave pair.
This will express invertibility of the square bordered seam.
`D`: obstruction matrix, reading to actuator coefficients.

`PencilAPI` supplies:
* a finite-testing criterion for `PBH`;
* `Regular` iff `PBH` and all readings achievable;
* unique response, avoidance, persistence and complex differentiability;
* semisimple pole criterion by twist derivative.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Columns of the complex reading space -/

section
open Stabilization.Branching

open scoped Cx

variable {d : ℕ}

def column (i : Fin d) : Cx (V d) := Cx.single (Pi.single i 1)

def entry (x : Cx (V d)) (i : Fin d) : ℂ := ⟨x.re i, x.im i⟩

theorem column_apply (i : Fin d) (w : ℂ) : column i w = Pi.single i w.re := by
  funext j
  simp [column, Pi.single_apply]

theorem sum_column (x : Cx (V d)) : ∑ i, entry x i • column i = x := by
  apply Cx.ext
  intro w
  rw [Cx.sum_apply, x.formula w]
  funext j
  simp [column_apply, Pi.single_apply, entry]

theorem norm_entry_le (x : Cx (V d)) (i : Fin d) : ‖entry x i‖ ≤ 2 * ‖x‖ := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add ((norm_le_pi_norm x.re i).trans x.norm_re_le)
      ((norm_le_pi_norm x.im i).trans x.norm_im_le))

theorem op_norm_le_column {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Cx (V d) →L[ℂ] F} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, ‖A (column i)‖ ≤ r) :
    ‖A‖ ≤ d * (2 * r) := by
  refine A.opNorm_le_bound (by positivity) fun x => ?_
  calc
    _ = ‖∑ i, entry x i • A (column i)‖ := by simp only [← map_smul, ← map_sum, sum_column]
    _ ≤ ∑ _i : Fin d, (2 * ‖x‖) * r := norm_sum_le_of_le _ fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_entry_le x i) (h i) (norm_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]

end

/-! ## Seam response -/

open Stabilization.Branching

open Stabilization SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped Cx Topology

local notation "State" => Phase (Ten ℝ)
local notation "Fields" => Ground (Ten ℝ)

variable {d : ℕ}

/-- A twisted response (no sensor condition yet). -/
def Responds (x : Return SymIx) (a : Emitter d) (z : ℂ)
    (c : Cx (V d)) (u : Cx Fields) : Prop :=
  Cx.Twist x.P z u ∧ ∀ w : ℂ, x.Global 32 (a.send x.P z c w) (u w)

def Regular (x : Return SymIx) (a : Emitter d) (b : Receiver d) (z : ℂ) : Prop :=
  ∀ ⦃c u⦄, Responds x a z c u → Cx.map b.read u = 0 → c = 0 ∧ u = 0

def D (x : Return SymIx) (a : Emitter d) (b : Receiver d) (z : ℂ) :
    Cx (V d) →L[ℂ] Cx (V d) :=
  Classical.epsilon fun l => ∀ c u, Responds x a z c u → l (Cx.map b.read u) = c

def Repairs (x : Return SymIx) (a : Emitter d) (z : ℂ) (y : Cx State) : Prop :=
  ∃ v c, (x.X 32).cx.mem v ∧
    z • v - Cx.map x.A v = Cx.map x.kick (a.send x.P z c) + y

def PBH (x : Return SymIx) (a : Emitter d) (z : ℂ) : Prop :=
  ∀ y, (x.X 32).cx.mem y → Repairs x a z y

/-- Data and spectral range in which we use the border. -/
structure Prepared (x : Return SymIx) (r : ℝ) (a : Emitter d) (b : Receiver d)
    (z : ℂ) : Prop where
  frozen : x.Frozen r
  actor : a.Good
  safe (i : Fin d) (t : ℝ) : x.c.Safe t (a.emit i t)
  sensor : b.Good
  above : Real.exp x.rate ≤ ‖z‖

structure RegularFacts (x : Return SymIx) (r : ℝ) (a : Emitter d) (b : Receiver d)
    (z : ℂ) : Prop where
  pbh : PBH x a z
  response (g : Cx (V d)) :
    ∃ u, Responds x a z (D x a b z g) u ∧ Cx.map b.read u = g
  D_eq {c u} (h : Responds x a z c u) : D x a b z (Cx.map b.read u) = c
  unique {c u v} (h : Responds x a z c u) (g : Responds x a z c v)
      (e : Cx.map b.read u = Cx.map b.read v) : u = v
  D_real (hr : z.im = 0) (g : V d) : (D x a b z (Cx.single g)).im = 0
  diff : DifferentiableAt ℂ (D x a b) z
  persist {y : Hy (Return SymIx)} (hy : x.Limit r y) {w : Hy ℂ} (hw : Near (𝓝 z) w) :
    Ev (Regular y a b w) ∧ ‖D y a b w - D x a b z‖ ≺₀ 1
  avoid (hi : Function.Injective (D x a b z)) : Green.Avoid (x.X 32) x.A z
  semi (hr : z.im = 0) (hz : Real.exp x.rate < ‖z‖)
      (hD : D x a b z = 0)
      (also :
        (Function.Injective ⇑(deriv (D x a b) z) ∧
          ∀ w, Real.exp x.rate ≤ ‖w‖ → w ≠ z → Green.Avoid (x.X 32) x.A w) ∨
        (x.gap ∧ ∃ R : State →ₗ[ℝ] V d, x.Reads R)) :
    x.gap ∧ (∀ v ∈ x.past, x.A v = z.re • v) ∧
      ∃ R : State →ₗ[ℝ] V d, x.Reads R ∧ (∀ t, x.action R t = z.re • t) ∧
        (∀ t, b.read (x.mode R t) = t)

class PencilAPI : Prop where
  pbh_test {d : ℕ} {x : Return SymIx} {r : ℝ} {a : Emitter d} {z : ℂ}
      (hx : x.Frozen r) (hz : Real.exp x.rate ≤ ‖z‖)
      (ht : ∀ (n : ℕ) (L : State →ₗ[ℝ] V n), ((x.X 32).op Gauge.ofNorm).mem L →
        ∀ y, (x.X 32).cx.mem y → ∃ y', (x.X 32).cx.mem y' ∧
          Cx.map L y = Cx.map L y' ∧ Repairs x a z y') :
    PBH x a z
  unbordered {x : Return SymIx} {r : ℝ} {a : Emitter 0} {z : ℂ}
      (hx : x.Frozen r) (hz : Real.exp x.rate ≤ ‖z‖) (hp : PBH x a z) :
    Green.Avoid (x.X 32) x.A z
  regular {d : ℕ} {x : Return SymIx} {r : ℝ} {a : Emitter d} {b : Receiver d}
      {z : ℂ} (h : Prepared x r a b z) (hp : PBH x a z)
      (hall : ∀ i, ∃ c u, Responds x a z c u ∧ Cx.map b.read u = column i) :
    Regular x a b z
  facts {d : ℕ} {x : Return SymIx} {r : ℝ} {a : Emitter d} {b : Receiver d}
      {z : ℂ} (h : Prepared x r a b z) (hr : Regular x a b z) :
    RegularFacts x r a b z

namespace Prepared

export PencilAPI (regular facts)
end Prepared

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
