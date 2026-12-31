module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core

/-!
# Pulses for oscillator inversion

Algebra for programming a response to matrix data on a ruling:

* a pointwise part;
* send with a two-component payload;
* emit after receiving a payload along the ruling.

These parts are separately linear; thus for instance one can *tone* a
pulse to account for a phase. One can also switch between different
pulses on different regions, paying attention to the fact that sending
and emission take place at different points.

Here we give pulses for oscillator inversion in boosted coordinates,
from `Pixel` data. The ruling operations themselves are given elsewhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SW
open scoped Matrix

/-- Which response: C to field data or T to density data. -/
inductive Use where
  | C
  | T
deriving DecidableEq, Inhabited

/-- Algebraic parts of a ruling oscillator: planned to evaluate by

`point(f) + emit(STREAM(send(f)))`

where stream would be **negative average** for C and **primitive**
for T.
-/
@[ext]
structure Pulse (R : Type) where
  point : Use → Mat R → Mat R
  send : Use → Mat R → SW.Lane R
  emit : SW.Lane R → Mat R

namespace Pulse

variable {R : Type} [CommRing R]

/-- The parts of the pulse are separately linear responses. -/
structure Linear (p : Pulse R) : Prop where
  point (o) : IsLinearMap R (p.point o)
  send (o) : IsLinearMap R (p.send o)
  emit : IsLinearMap R p.emit

/-- Multiply emission by a phase and sending by the reciprocal
(supplied scalars). -/
def tone (p : Pulse R) (r ir : R) : Pulse R where
  point := p.point
  send := ir • p.send
  emit := r • p.emit

/-- Multiply response. -/
def scale (p : Pulse R) (q : R) : Pulse R where
  point := q • p.point
  send := p.send
  emit := q • p.emit

/-- Multiply all three parts (e.g. a cutoff). -/
def gate (p : Pulse R) (q : R) : Pulse R where
  point := q • p.point
  send := q • p.send
  emit := q • p.emit

def add (p p' : Pulse R) : Pulse R where
  point := p.point + p'.point
  send := p.send + p'.send
  emit := p.emit + p'.emit

instance : Zero (Pulse R) := ⟨⟨0, 0, 0⟩⟩

theorem add_zero (p : Pulse R) : p.add 0 = p :=
  Pulse.ext (_root_.add_zero _) (_root_.add_zero _) (_root_.add_zero _)

theorem zero_add (p : Pulse R) : (0 : Pulse R).add p = p :=
  Pulse.ext (_root_.zero_add _) (_root_.zero_add _) (_root_.zero_add _)

theorem gate_zero (p : Pulse R) : p.gate 0 = 0 :=
  Pulse.ext (zero_smul R _) (zero_smul R _) (zero_smul R _)

theorem gate_one (p : Pulse R) : p.gate 1 = p :=
  Pulse.ext (one_smul R _) (one_smul R _) (one_smul R _)

def pile {ι : Type*} [Fintype ι] (p : ι → Pulse R) : Pulse R where
  point := ∑ i, (p i).point
  send := ∑ i, (p i).send
  emit := ∑ i, (p i).emit

theorem pile_eq_single {ι : Type*} [Fintype ι] (p : ι → Pulse R) (i : ι)
    (h : ∀ j, j ≠ i → p j = 0) : pile p = p i := by
  apply Pulse.ext
  all_goals
    refine Fintype.sum_eq_single i ?_
    intro j hj
    rw [h j hj]; rfl

end Pulse

section
variable {R X Y Z : Type} [CommRing R]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module R X] [Module R Y] [Module R Z]
  {f g : X → Y}

theorem linear_zero : IsLinearMap R (0 : X → Y) :=
  (0 : X →ₗ[R] Y).isLinear

theorem linear_add (hf : IsLinearMap R f) (hg : IsLinearMap R g) :
    IsLinearMap R (f + g) := (hf.mk' _ + hg.mk' _).isLinear

theorem linear_smul (hf : IsLinearMap R f) (c : R) :
    IsLinearMap R (c • f) := (c • hf.mk' _).isLinear

theorem linear_comp {h : Y → Z} (hh : IsLinearMap R h) (hf : IsLinearMap R f) :
    IsLinearMap R (h ∘ f) := ((hh.mk' _).comp (hf.mk' _)).isLinear

theorem linear_sum {ι : Type*} {s : Finset ι} {p : ι → X → Y}
    (hp : ∀ i ∈ s, IsLinearMap R (p i)) : IsLinearMap R (∑ i ∈ s, p i) :=
  Finset.sum_induction _ _ (fun _ _ => linear_add) linear_zero hp

end

namespace Pulse

variable {R : Type} [CommRing R]

theorem Linear.zero : Linear (0 : Pulse R) where
  point _ := linear_zero
  send _ := linear_zero
  emit := linear_zero

theorem Linear.tone {p : Pulse R} (h : p.Linear) (r ir) : (p.tone r ir).Linear where
  point := h.point
  send o := linear_smul (h.send o) ir
  emit := linear_smul h.emit r

theorem Linear.scale {p : Pulse R} (h : p.Linear) (q) : (p.scale q).Linear where
  point o := linear_smul (h.point o) q
  send := h.send
  emit := linear_smul h.emit q

theorem Linear.gate {p : Pulse R} (h : p.Linear) (q) : (p.gate q).Linear where
  point o := linear_smul (h.point o) q
  send o := linear_smul (h.send o) q
  emit := linear_smul h.emit q

theorem Linear.add {p p' : Pulse R} (h : p.Linear) (h' : p'.Linear) : (p.add p').Linear where
  point o := linear_add (h.point o) (h'.point o)
  send o := linear_add (h.send o) (h'.send o)
  emit := linear_add h.emit h'.emit

theorem Linear.pile {ι : Type*} [Fintype ι] {p : ι → Pulse R}
    (h : ∀ i, (p i).Linear) : (pile p).Linear where
  point o := by
    simp only [Pulse.pile, Finset.sum_apply]
    exact linear_sum fun i _ => (h i).point o
  send o := by
    simp only [Pulse.pile, Finset.sum_apply]
    exact linear_sum fun i _ => (h i).send o
  emit := linear_sum fun i _ => (h i).emit

end Pulse

/-- Data to program the pulse for an oscillator inversion.

* Jacobian of the boosting chart; scale of the metric.
* Model for symbol and geometry.
* Polarization tensors, amplitude factor, ray normalization.
* Factor conversion for densities (`factor` = chart determinant divided
  by model volume).
* Frequency factors for transport and principal terms (`n1` usually
  $i/n$ and `n2` usually $1/n^2$, with $n$ the main frequency).
* Reciprocal data (e.g. `iq` inverse of momentum square, for virtual).

Only some fields are needed for any given kind of pulse. We know
everything from the phase separately (via `tone`, for example);
the pulses are for use with the phase stripped.
-/
structure Pixel (R : Type) where
  jac : Mat R
  ijac : Mat R
  scale : R
  iscale : R
  m : Mat R
  u : Mat R
  p : Vec R
  v : Vec R
  iq : R
  h : Fin 2 → Mat R
  amp : R
  iamp : R
  b : R
  factor : R
  n1 : R
  n2 : R

namespace Pixel

variable {R : Type} [CommRing R] [Algebra ℚ R] (p : Pixel R)

/-- Metric input to boosted frame. -/
def Y (y : Mat R) : Mat R :=
  p.scale • (p.jacᵀ * y * p.jac)

/-- Return metric to spacetime frame. -/
def back (y : Mat R) : Mat R :=
  p.iscale • (p.ijacᵀ * y * p.ijac)

/-- Density input to boosted frame, divided by model volume. -/
def load (f : Mat R) : Mat R :=
  p.factor • (p.ijac * f * p.ijacᵀ)

/-- Slice projection. -/
def slice (y : Mat R) : Mat R :=
  p.back (cut p.p p.v (p.Y y))

/-- Virtual response. -/
def invert (f : Mat R) : Mat R :=
  p.n2 • p.back (SW.virtual p.m p.p p.v p.iq (p.load f))

/-- Complementary response. -/
def comp (f : Mat R) : Mat R :=
  p.n2 • p.back (complement p.m p.p p.v (p.load f))

/-- Read TT. -/
def label (y : Mat R) : SW.Lane R :=
  p.iamp • readTT p.u p.h (p.Y y)

/-- Emit TT. -/
def emit (t : SW.Lane R) : Mat R :=
  p.back (p.amp • writeTT p.h t)

/-- Transport RHS. -/
def make (f : Mat R) : SW.Lane R :=
  fun j => p.n1 * EE.half * EE.half * p.iamp * p.b * EE.pair (p.h j) (p.load f)

/-- Local virtual pulse for non-null symbols. -/
def virtual : Pulse R where
  point
    | .C => p.slice
    | .T => p.invert
  send := 0
  emit := 0

/-- Local inverse even in TT, with algebraic socket for transport part. -/
def plugged (socket : R) : Pulse R where
  point
    | .C => p.slice
    | .T => fun f => p.comp f + p.emit (socket • p.make f)
  send := 0
  emit := 0

/-- For secular inversion using ruling propagation. -/
def along : Pulse R where
  point
    | .C => p.slice
    | .T => p.comp
  send
    | .C => p.label
    | .T => p.make
  emit := p.emit

omit [Algebra ℚ R] in section

theorem linear_Y : IsLinearMap R p.Y where
  map_add x y := by simp only [Y, mul_add, add_mul, smul_add]
  map_smul c x := by rw [Y, mul_smul_comm, smul_mul_assoc, smul_comm, Y]

theorem linear_back : IsLinearMap R p.back where
  map_add x y := by simp only [back, mul_add, add_mul, smul_add]
  map_smul c x := by rw [back, mul_smul_comm, smul_mul_assoc, smul_comm, back]

theorem linear_load : IsLinearMap R p.load where
  map_add x y := by simp only [load, mul_add, add_mul, smul_add]
  map_smul c x := by rw [load, mul_smul_comm, smul_mul_assoc, smul_comm, load]

end

theorem linear_slice : IsLinearMap R p.slice :=
  linear_comp p.linear_back (linear_comp (lin_cut p.p p.v) p.linear_Y)

theorem linear_invert : IsLinearMap R p.invert :=
  linear_smul (linear_comp p.linear_back (linear_comp (lin_virtual ..) p.linear_load)) p.n2

theorem linear_compField : IsLinearMap R p.comp :=
  linear_smul (linear_comp p.linear_back (linear_comp (lin_complement ..) p.linear_load)) p.n2

theorem linear_label : IsLinearMap R p.label :=
  linear_smul (linear_comp (lin_readTT ..) p.linear_Y) p.iamp

omit [Algebra ℚ R] in
theorem linear_emit : IsLinearMap R p.emit :=
  linear_comp p.linear_back (linear_smul (lin_writeTT ..) p.amp)

theorem linear_make : IsLinearMap R p.make where
  map_add x y := by
    funext j
    simp only [make, p.linear_load.map_add, Pi.add_apply, (lin_pair _).map_add, mul_add]
  map_smul c x := by
    funext j
    simp only [make, p.linear_load.map_smul, Pi.smul_apply, (lin_pair _).map_smul, mul_smul_comm]

theorem linear_virtual : p.virtual.Linear where
  point
    | .C => p.linear_slice
    | .T => p.linear_invert
  send _ := linear_zero
  emit := linear_zero

theorem linear_plugged (socket : R) : (p.plugged socket).Linear where
  point
    | .C => p.linear_slice
    | .T => linear_add p.linear_compField
      (linear_comp (h := p.emit) p.linear_emit (linear_smul p.linear_make socket))
  send _ := linear_zero
  emit := linear_zero

theorem linear_along : p.along.Linear where
  point
    | .C => p.linear_slice
    | .T => p.linear_compField
  send
    | .C => p.linear_label
    | .T => p.linear_make
  emit := p.linear_emit

end Pixel

namespace Pulse

variable {R : Type} [CommRing R]

/-- Frequency shift: divide the frequency by some factor by multiplying
pointwise density response by the square and the density send response by
the factor. -/
def shift (p : Pulse R) (q : R) : Pulse R where
  point
    | .C => p.point .C
    | .T => (q ^ 2) • p.point .T
  send
    | .C => p.send .C
    | .T => q • p.send .T
  emit := p.emit

theorem Linear.shift {p : Pulse R} (h : p.Linear) (q : R) : (p.shift q).Linear where
  point
    | .C => h.point _
    | .T => linear_smul (h.point .T) _
  send
    | .C => h.send _
    | .T => linear_smul (h.send .T) _
  emit := h.emit

theorem tone_one (p : Pulse R) : p.tone 1 1 = p :=
  Pulse.ext rfl (one_smul R _) (one_smul R _)

end Pulse

namespace Pixel

variable {R : Type} [CommRing R] [Algebra ℚ R]

def shift (p : Pixel R) (q : R) : Pixel R :=
  { p with n1 := q * p.n1, n2 := q ^ 2 * p.n2 }

theorem shift_along (p : Pixel R) (q : R) :
    (p.shift q).along = p.along.shift q := by
  apply Pulse.ext
  · funext o f
    cases o with
    | C => rfl
    | T => exact mul_smul _ _ _
  · funext o f
    cases o with
    | C => rfl
    | T =>
      funext j
      simp only [along, shift, Pulse.shift, make, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
  · rfl

end Pixel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Axis
