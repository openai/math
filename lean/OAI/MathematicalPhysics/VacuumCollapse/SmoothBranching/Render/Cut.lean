module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base

/-!
# Also allow the whole cylinder

Using a latitude cutoff larger than `1` declares there is no cap. The equation is then
imposed everywhere, and the cap stress/divergence spaces are trivial.
This version of the rendering argument serves both capped and uncapped constructions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section

open Set Cyl

def IsCut (α : ℝ) : Prop :=
  α ∈ Ioo 0 1 ∨ 1 < α

def SameCutKind (α β : ℝ) : Prop :=
  (α ∈ Ioo 0 1 ∧ β ∈ Ioo 0 1) ∨ (1 < α ∧ 1 < β)

variable {α β : ℝ}

theorem isCut_two : IsCut 2 := Or.inr one_lt_two

theorem IsCut.pos (h : IsCut α) : 0 < α :=
  Or.elim h (·.1) (lt_trans one_pos)

theorem SameCutKind.left (h : SameCutKind α β) : IsCut α :=
  Or.imp And.left And.left h

theorem SameCutKind.right (h : SameCutKind α β) : IsCut β :=
  Or.imp And.right And.right h

theorem lat_lt_full (ha : 1 < α) {x : V 4} (hx : x ≠ 0) : lat x < α := by
  apply lt_of_le_of_lt _ ha
  rw [lat, div_le_iff₀ (rad_pos_iff.mpr hx), one_mul]
  have h : |x 0| ≤ rad x := (norm_le_pi_norm x 0).trans (norm_le_rad _)
  exact (abs_le.mp h).2

theorem region_full (ha : 1 < α) : region α = X := by
  ext
  rw [mem_region]
  exact and_iff_left_of_imp (lat_lt_full ha)

theorem region_two : region 2 = X := region_full one_lt_two

namespace Cap

variable {E : Type*} [Zero E] {f : V 4 → E}

theorem of_full (h : Cap α f) (ha : 1 < α) : Cap β f :=
  fun x hx => h x ⟨hx.1, lat_lt_full ha hx.1⟩

theorem eq_zero_full (h : Cap α f) (ha : 1 < α) (h0 : f 0 = 0) : f = 0 := by
  funext x
  by_cases hx : x = 0
  · subst x; exact h0
  · exact h x (by rw [region_full ha]; exact hx)

theorem eq_zero_two (h : Cap 2 f) (h0 : f 0 = 0) : f = 0 :=
  h.eq_zero_full one_lt_two h0

end Cap

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
