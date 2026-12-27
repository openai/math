module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Exp

/-!
# Parameters for unary beads

A bead has a log-frequency specification and a location, the chosen live axis.
We consider only fixed specifications (location may vary), and only intervals
of log length at most log 2. Thicknesses to be used include 1 and 2.

`C.horiz` specifies the bead used for horizontal packing. Its physical interval is
`[1,2)`. Use auxiliary wider intervals for extracting unit retractions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Real

/-- Fixed log-frequency interval of a bead. -/
@[ext]
structure Bead.Spec where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  short : hi ≤ lo + log 2

/-- Bead somewhere in an integral coefficient model. -/
@[ext]
structure Bead (C : Context) extends Bead.Spec where
  x : C.model.axes

namespace Bead

variable {C : Context}

/-- All beads with a given specification `s` have form `s.on C x`. -/
@[instance_reducible]
def Spec.on (s : Spec) (C : Context) (x : C.model.axes) : Bead C := ⟨s,x⟩

@[simp] theorem Spec.on_x (s : Spec) (C : Context) (x : C.model.axes) :
    (s.on C x).x = x := rfl
@[simp] theorem Spec.on_spec (s : Spec) (C : Context) (x : C.model.axes) :
    (s.on C x).toSpec = s := rfl

/-- Leg interval cut out at thickness one. -/
def Spec.leg (s : Spec) : Leg := Leg.band s.lo s.hi

theorem Spec.leg_pos (s : Spec) : 0 < s.leg :=
  Leg.band_pos.mpr s.lt

theorem Spec.charge (s : Spec) : s.leg.charge = exp s.hi - exp s.lo :=
  Leg.charge_band ..

/-- Live support of the bead. In formulas using original full support,
pass to `physical` (see [Physical](../Physical.lean)); live support uses `Support.live`.
-/
def support (B : Bead C) : Set ℝ := C.model.pool B.x

/-- A convenient specification with full log length. -/
def octave (t : ℝ) : Spec :=
  ⟨t, t + log 2, lt_add_of_pos_right _ (log_pos (by norm_num)), le_rfl⟩

@[simp] theorem octave_lo (t : ℝ) : (octave t).lo = t := rfl
@[simp] theorem octave_hi (t : ℝ) : (octave t).hi = t + log 2 := rfl

@[simp] theorem charge_octave (t : ℝ) : (octave t).leg.charge = exp t := by
  rw [Spec.charge, octave_lo, octave_hi, exp_add, exp_log (by norm_num)]
  ring

end Bead

namespace Context

variable (C : Context)

/-- Choice of bead interval for horizontal packing. -/
def horiz (_ : Context) : Bead.Spec := Bead.octave 0

/-- Auxiliary wide interval (not used for horizontal packing). -/
def wide : Bead.Spec := Bead.octave (log (C.R.b + 1))

@[simp] theorem wide_charge : C.wide.leg.charge = C.R.b + 1 := by
  rw [wide, Bead.charge_octave, exp_log (add_pos C.R.b_pos one_pos)]

theorem lt_wide_charge : C.R.b < C.wide.leg.charge := by
  rw [wide_charge]; exact lt_add_of_pos_right _ one_pos

/-- Bead for horizontal packing. -/
abbrev bead (x : C.model.axes) : Bead C := C.horiz.on C x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
