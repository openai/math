module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Prescriptions for limiting readings

Va2, Va3; section “Prescribing the limiting readings”. This file is about
the input for the construction, not computability (there is separately also
a requirement on the computation of the two sequences).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter Topology

/-- Some parameters fixed *before* choosing prescribed values.
`P` period (in units of log two), `bY` governs successive scales of years,
`κ` a limiting rate,
`[lo, hi]` a nondegenerate closed rational interval of allowed tangential
parameters. -/
structure Firmware where
  P : ℕ
  bY : ℕ
  κ : ℚ
  lo : ℚ
  hi : ℚ
  deriving Inhabited

structure Firmware.Valid (f : Firmware) : Prop where
  P_pos : 0 < f.P
  bY_pos : 0 < f.bY
  κ_pos : 0 < f.κ
  κ_lt_two : f.κ < 2
  width : f.lo < f.hi

/-- Two rational sequences encoding the year-to-year variation of
parameters. The first is convergent; its limit bundled here too for
convenience. No assumption on rate of convergence. (Not the “script” of
the fixed-wavelength case.) -/
structure Script where
  a : ℕ → ℚ
  b : ℕ → ℚ
  lim : ℝ
  deriving Inhabited

structure Firmware.Allows (f : Firmware) (s : Script) : Prop where
  a_bound (l : ℕ) : s.a l ∈ Icc f.lo f.hi
  -- Allow up to 3 rather than 2 (thus also a wider interval of targets).
  b_bound (l : ℕ) : s.b l ∈ Icc 1 3
  lim_a : Tendsto (fun l => (s.a l : ℝ)) atTop (𝓝 s.lim)

lemma Firmware.Allows.lim_mem {f : Firmware} {s : Script} (h : f.Allows s) :
    s.lim ∈ Icc (f.lo : ℝ) (f.hi : ℝ) :=
  isClosed_Icc.mem_of_tendsto h.lim_a <|
    .of_forall fun l => ⟨Rat.cast_le.mpr (h.a_bound l).1, Rat.cast_le.mpr (h.a_bound l).2⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
