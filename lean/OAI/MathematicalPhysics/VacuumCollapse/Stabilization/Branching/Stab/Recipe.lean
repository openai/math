module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Station recipes

For station tuning, prescribe data (tape, allocator inputs, knobs) in an affine
family with the right calibrations in the linearised problem. Cf. Hc7.1,
Hp1–2. This is also how we run the ticket calendar (Vp): choose one recipe
(elementary data), play it solving for the coefficients, with the appropriate
output targets, on a whole neighborhood of requests.

Two blocks of variables:

* pure solver wires, solving the I equation including bridge calibrations,
  frame alignment and any auxiliary pins;
* outer solver variables for `Meter` outputs.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open SmoothBranching

/-- Tape × allocator inputs × marking knobs. -/
abbrev Entry := Page × Ha.Slots ℝ × (Hb.Knob → ℝ)

/-- Coordinates indexed by a meter board. -/
abbrev Volts (B : Finset Meter) := B → ℝ

@[ext] structure Recipe where
  seed : Entry
  wires : ℕ → Page
  rods : Meter → Entry
  /-- Auxiliary pin part of rod columns; only needed before stabilization. -/
  bias : Meter → ℕ → ℝ
  deriving Inhabited

/-- Inputs to a station solver (plus target readings). -/
@[ext] structure Feed where
  west : Ha.Setup
  east : Ha.Setup
  rates : Frame.Rates
  k : ℝ
  slip : Code.Node → ℝ
  tilt : Hb.TiltKey → ℝ
  recipe : Recipe
  deriving Inhabited

/-- Schedule and key conventions. -/
structure Entry.Ready (P : ℝ) (east : Ha.Setup) (keys : Finset Hb.Knob) (f : Entry) : Prop where
  valid : east.Valid P f.2.1
  off (k : Hb.Knob) : k ∉ keys → f.2.2 k = 0

namespace Recipe

variable (c : Recipe) {B : Finset Meter} {n : ℕ}

section Columns
variable {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]

/-- Map from its columns. -/
def columns (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun t := ∑ i, t i • v i
  map_add' := by intro; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intro; simp [Finset.smul_sum, smul_smul]

lemma columns_apply (v : ι → E) (t : ι → ℝ) :
    columns v t = ∑ i, t i • v i := rfl

@[simp] lemma columns_single [DecidableEq ι] (v : ι → E) (j : ι) (a : ℝ) :
    columns v (Pi.single j a) = a • v j := by
  simp [columns_apply, Pi.single_apply, ite_smul]

end Columns

def blade (B : Finset Meter) : Volts B →ₗ[ℝ] Entry :=
  columns (fun i => c.rods i)

def blend (z : Volts B) : Entry := c.seed + c.blade B z

def wind (n : ℕ) : V n →ₗ[ℝ] Page :=
  columns (fun i => c.wires i)

def boost (z : Volts B) : ℕ → ℝ :=
  columns (fun i : B => c.bias i) z

def play (z : Volts B) (d : V n) : Entry :=
  let f := c.blend z
  (f.1 + c.wind n d, f.2)

@[simp] lemma blend_zero : c.blend (0 : Volts B) = c.seed := by simp [blend]

@[simp] lemma boost_zero : c.boost (0 : Volts B) = 0 := by simp [boost]

@[simp] lemma play_zero (z : Volts B) : c.play z (0 : V n) = c.blend z := by simp [play]

end Recipe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
