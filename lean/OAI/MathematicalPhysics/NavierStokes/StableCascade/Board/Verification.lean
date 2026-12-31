module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Panel.Statement
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import OAI.Analysis.Calculus.JetBounds.VectorCalculus

/-!
# Verified blocks

A legal board provides a good rig and a good panel at each node.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

public section

namespace StableCascade.Board

variable {C : Type}

/-- Kinematic part of the display, in canonical epoch axes. -/
@[expose] def rig (d : ℕ → Panel C) : SlotFrame :=
  ⟨fun i => (d i).knots⟩

namespace Block

variable {p : GeoBudget} {d : ℕ → Panel C} {cs : ℕ → ℕ → C}
  (h : Block p d cs)
include h

theorem first : Year p 0 (fun i => d i 0) (fun i => cs i 0) :=
  h.year 0 p.W.zero_le

theorem good : (rig d).Good p.W p.K p.n p.B where
  n_lb := p.n_lb
  p_lb := p.n_le
  width := p.width
  knot i hi a ha := ((h.year a ha).site i hi).knot
  sync i hi a ha := (h.adjacent i hi a ha).sync
  march i hi a ha := (h.year (a + 1) ha).march (Nat.succ_pos _) i hi
  span := h.first.time rfl

theorem panel {i} (hi : i ≤ p.K) :
    (d i).Good p ((rig d).place p.W i) where
  placed := h.good.column i hi
  ok a ha := (h.year a ha).site i hi
  adjacent := h.adjacent i hi

theorem half (e : Epoch) : ((rig d).next p.W p.K e).f.l ≤ e.f.l / 2 := by
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h.good.half e.f.pos.le

theorem shift (e : Epoch) : dist ((rig d).next p.W p.K e).f.c e.f.c ≤ p.B ^ 3 * e.f.l := by
  simp only [SlotFrame.next, Frame.c_still, Frame.c_comp, Frame.dist_space_center]
  rw [mul_comm _ e.f.l]
  exact mul_le_mul_of_nonneg_left h.good.shift e.f.pos.le

end Block

/-! ## Verified block

Combine these per-column matches with the global trace; lower and upper
estimates in laboratory units.
-/

open Set
open scoped Analysis.VectorCalculus.FastVector

section

variable (p : GeoBudget) (d : ℕ → Panel C) (cs : ℕ → ℕ → C) (ε : ℝ) (life : EReal)
  (v : ℝ → R3 → R3) (e : Epoch)

abbrev Aims (i : ℕ) :=
  (d i).Aimed p ((rig d).place p.W i) (e.rescale v ((rig d).time i))

abbrev model (i : ℕ) :=
  (d i).field p ((rig d).place p.W i)

structure Hit (i : ℕ) : Prop where
  aim : Aims p d v e i
  close : p.toParam.Close (e.rescale v ((rig d).time i)) (model p d i)

@[expose] def Feedback : Prop :=
  ∀ i ≤ p.K, ∀ a ≤ p.W, (d i a).measure ((rig d).u p.W e v i a) = cs i a

structure Verified : Prop extends Block p d cs where
  reached : (e.timeLab ((rig d).time p.K) : EReal) < life
  trace : p.toParam.Trace ε v e ((rig d).time p.K)
  feedback : Feedback p d cs v e
  hit : ∀ i ≤ p.K, Hit p d v e i

end

namespace Block

variable {p : GeoBudget} {d : ℕ → Panel C} {cs : ℕ → ℕ → C}
  {v : ℝ → R3 → R3} {e : Epoch} (h : Block p d cs)
include h

/-- A cabin point with large velocity. -/
theorem peak_of_hit (hit : ∀ i ≤ p.K, Hit p d v e i) :
    ∃ i < p.K, 0 < (d i 0).duration ∧ ∃ x ∈ (d i 0).cabin,
      1 / p.Q ≤ e.f.l * ‖v (e.timeLab ((rig d).time i))
        (e.f.space (((rig d).place p.W i 0).space x))‖ := by
  obtain ⟨i, hi, ht, x, hx, y, hy, big⟩ := h.first.peak rfl
  refine ⟨i, hi, ht, ?_⟩
  let f := (rig d).place p.W i 0
  let ref := -(f.l • transp f.R f.u)
  have r := ((h.panel hi.le).ready (hit i hi.le).close (Nat.zero_le _) ht).1
  by_contra! small
  have bound {y} (hy : y ∈ (d i 0).zone ∩ (d i 0).cabin) :
      dist ref ((d i 0).pred y) ≤ 1 / p.Q + 1 / p.Q := by
    have ry := r y hy
    rw [← dist_eq_norm] at ry
    refine (dist_triangle _ _ _).trans (add_le_add ?_
      ((ry.trans p.fine_le).trans (one_div_le_one_div_of_le p.Q_pos p.Q_le)))
    unfold ref f
    rw [dist_comm, dist_eq_norm, Frame.vel_eq, sub_neg_eq_add, sub_add_cancel,
      Frame.norm_pull, Epoch.rescale, Frame.norm_pull, h.good.len_zero i hi.le, one_mul]
    exact (small y hy.2).le
  rw [← dist_eq_norm] at big
  have := big.trans ((dist_triangle_left ..).trans (add_le_add (bound hx) (bound hy)))
  rw [← add_div, ← add_div, div_le_div_iff_of_pos_right p.Q_pos] at this
  norm_num at this

end Block

namespace Verified

variable {p : GeoBudget} {d : ℕ → Panel C} {cs : ℕ → ℕ → C} {ε : ℝ} {life : EReal}
  {v : ℝ → R3 → R3} {e : Epoch} (h : Verified p d cs ε life v e)
include h

/-- A cabin point with large velocity. -/
theorem peak :
    ∃ i < p.K, 0 < (d i 0).duration ∧ ∃ x ∈ (d i 0).cabin,
      1 / p.Q ≤ e.f.l * ‖v (e.timeLab ((rig d).time i))
        (e.f.space (((rig d).place p.W i 0).space x))‖ :=
  h.toBlock.peak_of_hit h.hit

theorem transfer : GoodStep p life v e ((rig d).next p.W p.K e) := by
  refine ⟨h.trace.nonneg, h.half e, h.shift e, ?_, h.reached, ?_, ?_⟩
  · simp only [SlotFrame.next, Epoch.timeLab, add_sub_cancel_left]
    rw [div_eq_inv_mul, ← one_div]
    exact ⟨mul_le_mul_of_nonneg_right h.good.span.1 (sq_nonneg _),
      mul_le_mul_of_nonneg_right h.good.span.2 (sq_nonneg _)⟩
  · exact fun t ht x => (h.trace.sharp t ⟨h.trace.nonneg.trans ht.1, ht.2⟩ x).norm_le
  · obtain ⟨i, hi, _, x, _, peak⟩ := h.peak
    rw [← div_le_iff₀' e.f.pos, div_div] at peak
    exact ⟨_, e.timeLab_mem (h.good.time_mem hi.le), _, peak⟩

end Verified
end StableCascade.Board

end

end

end OAI.MathematicalPhysics.NavierStokes
