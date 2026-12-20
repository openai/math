module
public import OAI.NumberTheory.EllipticRank.Flux.Menu

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Seat.Rated

variable {a : p.Seat} (h : a.Rated) (d : Menu p)
include h

theorem D_cap : d.D a ⊤ ≤ a.X.dim / 1000 := by
  unfold Menu.D
  rw [div_le_iff₀ d.denom_pos, Menu.denom, ← Scale.sum_mul _ (by legal)]
  exact Scale.sum_mono (by legal) (by legal)
    (fun i => (h.cap _).trans_eq (by ring))

theorem D_mono {U V} (hu : a.Safe U) (hv : a.Safe V) (le : U ≤ V) :
    (d.D a U).val ≤ₐ[feeScale.v] (d.D a V).val := by
  obtain ⟨_,j,_,g⟩ := Menu.page_squeeze fun i => a.price (d i) U - a.price (d i) V
  rw [Scale.sum_sub (by legal) (by legal)] at g
  have g' := div_le_div_of_nonneg_right g d.denom_pos.le
  rw [sub_div] at g'
  unfold Menu.D
  xrtrop only [g',h.mono (d j) hu hv le]

theorem kernel_bound : payScale.Mod (d.testCost a ⊥ / d.denom).val := by
  have c := h.D_cap d
  rw [Menu.D_formula,Menu.testCost_top, zero_div, HX.Obj.Sub.dim_top] at c
  xrtrop only [c,h.mass]

/-- Global one-sided bound. -/
theorem D_upper (U) : payScale.Mod (max (d.D a U) 0).val := by
  rw [Menu.D_formula]
  xrtrop only [h.kernel_bound d,h.mass]

theorem D_mod {U} (hu : a.Safe U) : payScale.Mod (d.D a U).val := by
  have c := h.D_mono d a.safe_bot hu bot_le
  rw [Menu.D_bot] at c
  xrtrop only [c,h.D_upper d U]

theorem test_bound {U} (hu : a.Safe U) : payScale.Mod (d.testCost a U / d.denom).val := by
  have c := h.D_mod d hu
  rw [Menu.D_formula] at c
  xrtrop only [c,h.kernel_bound d,h.mass]

theorem D_floor : (0 : z.G.R).val ≤ₐ[feeScale.v] (d.D a ⊤).val := by
  rw [← Menu.D_bot d a]
  exact h.D_mono d a.safe_bot a.safe_top bot_le

end Seat.Rated
namespace Seat.Safe
variable {a : p.Seat} {U V : a.X.Sub}

theorem lattice (h : a.Safe U) (k : a.Safe V) : a.Safe (U ⊓ V) ∧ a.Safe (U ⊔ V) := by
  xrtrop [score_security.supermod U V]

theorem inf (h : a.Safe U) (k : a.Safe V) : a.Safe (U ⊓ V) := (h.lattice k).1
theorem sup (h : a.Safe U) (k : a.Safe V) : a.Safe (U ⊔ V) := (h.lattice k).2
