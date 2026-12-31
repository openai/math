module

public import OAI.CategoryTheory.Langlands.Slicing.Prism
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Maximal projection size and retractions
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open NumberTheory.Langlands

open MeasureTheory Set Filter Topology
open scoped Ac

set_option autoImplicit false

variable {G : Ac.{0}} [Abel G] [Measured G] {X Y : G}

local notation "L" => len G

structure Effective (f : Sb X → Sb Y) (P : Prism Y) : Prop where
  pos : 0 < L X
  top : f ⊤ = ⊤
  mono : Monotone f
  sharp (s) (hs : MeasurableSet s) (U) :
    (L).sb ((P.slice s).push (f U)) = min ((L).sb U) (area.real s * L X)

namespace Effective
variable {P : Prism Y} {f : Sb X → Sb Y} (h : Effective f P)

include h

lemma size (U : Sb X) : (L).sb (f U) = (L).sb U := by
  simpa [P.full, min_eq_left ((L).sb_le U)] using h.sharp _ .univ U

lemma law {s} (hs : MeasurableSet s) : (L).rk (P.slice s) = area.real s * L X := by
  have t := h.sharp s hs ⊤
  rw [h.top, Mor.push_top, Length.sb_top,
    min_eq_right (mul_le_of_le_one_left h.pos.le measureReal_le_one)] at t
  exact t

theorem fits (U : Sb X) : P.Fits (f U) ((L).sb U / L X) := by
  have fr : area.real (Iic ((L).sb U / L X)) * L X = (L).sb U := by
    rw [area_line, min_eq_left ((div_le_one h.pos).mpr ((L).sb_le U)),
      max_eq_left (div_nonneg ((L).sb_nonneg _) h.pos.le),
      div_mul_cancel₀ _ h.pos.ne']
  let p := P.slice (Iic ((L).sb U / L X))
  have pushed : (L).sb (p.push (f U)) = (L).sb U := by
    rw [h.sharp _ measurableSet_Iic, fr, min_self]
  apply Prism.Fits.of_push
  · exact (len_faithful G).sb_eq (p.push_le_range _)
      (pushed.trans ((h.law measurableSet_Iic).trans fr).symm)
  · apply (len_faithful G).sb_eq_zero.mp
    have e := (L).sb_push_add p (f U)
    rwa [pushed, h.size U, add_eq_left] at e

/-- The compatible projections. -/
def retract (h : Effective f P) (U : Sb X) : Mor Y Y := (h.fits U).proj

theorem range (U : Sb X) : (h.retract U).range = f U := (h.fits U).range

theorem compat {U V : Sb X} (uv : U ≤ V) :
    h.retract U ≫ₐ h.retract V = h.retract U ∧
    h.retract V ≫ₐ h.retract U = h.retract U :=
  (h.fits U).compat (h.fits V) (h.mono uv)
    (div_le_div_of_nonneg_right ((L).sb_mono uv) h.pos.le)

end Effective

end OAI.CategoryTheory.Langlands.Slicing
