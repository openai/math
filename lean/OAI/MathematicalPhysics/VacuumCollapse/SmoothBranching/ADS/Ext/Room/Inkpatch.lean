module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair

/-!
# Resetting synthetic metrics near the annulus

Use a smooth transition in annulus level between .5 and .75 times a
fixed small threshold. In renewal, patch both nominations and trial
fields (the trial field is a solver unknown) on the lower-level side
to a common metric — the repaired quiet reference of the stationary
preparation. This secures good estimates between these fields everywhere.
Solve only away from the patch. Compare the through-W nominations
and lower renewal in ADS `rattach`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Silo

variable [Request] [Design] [Block]

def RoomRaw.ramp (h : Hall ℝ) (x : Fin 4 → ℝ) : ℝ :=
  let b := h.d ^ s 630
  Real.smoothTransition ((h.level x - b / 2) / (b / 4))

def RoomRaw.inkpatch (h : Hall ℝ) (wall g : Cloth ℝ) : Cloth ℝ :=
  fun x => wall x + RoomRaw.ramp h x • (g x - wall x)

variable [Zoom]

def ramp (h : Hall K) (x : Fin 4 → K) : K :=
  let b := h.d ^ s 630
  K.smoothTransition ((h.level x - b / 2) / (b / 4))

def inkpatch (h : Hall K) (wall g : Cloth K) : Cloth K :=
  fun x => wall x + ramp h x • (g x - wall x)

/-! ## Agreement -/

variable {h : Hall K} {x : Fin 4 → K}

theorem ramp.bounds : ramp h x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem ramp.inner (hd : 0 ≤ h.d) (hr : h.level x ≤ h.d ^ s 630 / 2) :
    ramp h x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr)
      (div_nonneg (pow_nonneg hd _) (by norm_num)))

theorem ramp.outer (hd : 0 < h.d) (hr : 0.75 * h.d ^ s 630 ≤ h.level x) :
    ramp h x = 1 :=
  K.smoothTransition.one_of_one_le
    ((le_div_iff₀ (div_pos (pow_pos hd _) (by norm_num))).mpr (by linarith only [hr]))

theorem inkpatch.inner (wall g) (hd : 0 ≤ h.d) (hr : h.level x ≤ h.d ^ s 630 / 2) :
    inkpatch h wall g x = wall x := by
  rw [inkpatch, ramp.inner hd hr, zero_smul, add_zero]

theorem inkpatch.outer (wall g) (hd : 0 < h.d) (hr : 0.75 * h.d ^ s 630 ≤ h.level x) :
    inkpatch h wall g x = g x := by
  rw [inkpatch, ramp.outer hd hr, one_smul, add_sub_cancel]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
