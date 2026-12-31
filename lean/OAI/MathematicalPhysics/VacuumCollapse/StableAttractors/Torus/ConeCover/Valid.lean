module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev

-- internal

/-!
# Restriction and support Sobolev scales
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover.Valid

set_option autoImplicit false

variable {d : ℕ} {c : ConeCover d} {s : Set (X d)}

theorem extend_isProj (h : c.Valid s) : (tor d).IsProj (c.extend s) := /-impl-/ by
  exact ⟨fun j => ⟨_, c.extend_op s _ (Nat.le_ceil |j|)⟩,
    fun hu => h.extend_extend hu.slow,
    fun hu => c.conjD_extend s hu.slow⟩

theorem trim_isProj (h : c.Valid s) : (tor d).IsProj (c.trim s) := /-impl-/ by
  refine ⟨fun j => ⟨_, c.trim_op s _ (Nat.le_ceil |j|)⟩,
    fun hu => h.trim_trim hu.slow, ?_⟩
  intro u hu
  change conjD (c.trim s u) = c.trim s (conjD u)
  unfold trim
  rw [← (-c).conjD_extend _ hu.slow]
  exact funext fun _ => map_sub (starRingEnd ℂ) _ _

/-- Restriction scale. Data are represented by fixed extensions. -/
def restr (h : c.Valid s) : HScale (D d) :=
  (tor d).retract _ h.extend_isProj

/-- Supported scale (equivalently vanishing in the outside). -/
def supp (h : c.Valid s) : HScale (D d) :=
  (tor d).retract _ h.trim_isProj

variable (h : c.Valid s) {u : D d} {j B : ℝ}

theorem restr_bd : h.restr.Bd j u B ↔ (tor d).Bd j u B ∧ c.extend s u = u :=
  HScale.retract_bd

theorem restr_has : h.restr.Has j u ↔ (tor d).Has j u ∧ c.extend s u = u :=
  HScale.retract_has

theorem supp_bd : h.supp.Bd j u B ↔ (tor d).Bd j u B ∧ SuppIn u s := /-impl-/ by
  rw [supp, HScale.retract_bd]
  apply and_congr_right
  intro hu
  refine ⟨fun he => ?_, h.trim_eq hu.has.slow⟩
  simpa only [he] using h.suppIn_trim hu.has.slow

theorem supp_has : h.supp.Has j u ↔ (tor d).Has j u ∧ SuppIn u s := by
  simp only [HScale.Has, supp_bd, exists_and_right]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover.Valid
