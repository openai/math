module

public import OAI.NumberTheory.Langlands.EN.Socket
public import OAI.NumberTheory.Langlands.WireOps
import OAI.NumberTheory.Langlands.WireRange

/-!
# Reading on socket boxes

Wrappers for convenient use of `readWire` in horizontal contexts.
-/

public section

namespace OAI.NumberTheory.Langlands.EN.Socket

open scoped Ac
open Arrows.Scene.Windows ALab

variable {K : LabelKit} {G : Geo K} (S : Socket G) [Env] [Control G] [Split G]
variable (h : ℝ) {A B : ALab K} (w : S.plan.Wire A) (v : S.plan.Wire B)

theorem view_def (u) :
    S.view h w u = (S.W.lens 0 h).readWire w u := rfl

theorem view_wire (X : S.plan.rows) (u : Sb (S.W.dual h X)) :
    S.view h (S.plan.wire X) u = S.W.read h u :=
  (S.W.lens 0 h).readWire_wire X u

theorem state_view (u) :
    (S.view h w u).state = push w.gate (Em.state (S.W.read h u)) :=
  (S.W.lens 0 h).state_readWire w u

theorem view_le_view {u u'} :
    S.view h w u ≤ S.view h w u' ↔ u ≤ u' :=
  (S.W.lens 0 h).readWire_le_readWire w

theorem view_injective : Function.Injective (S.view h w) :=
  (S.W.lens 0 h).readWire_injective w

theorem view_bot : S.view h w ⊥ = 0 :=
  ((S.W.lens 0 h).readWire_bot w).trans (Em.c_zero ..)

theorem view_top : S.view h w ⊤ = Em.c G A (max 0 h) :=
  (S.W.lens 0 h).readWire_top w

theorem view_inf (u u') :
    S.view h w (u ⊓ u') = S.view h w u ⊓ S.view h w u' :=
  (S.W.lens 0 h).readWire_inf w u u'

theorem view_sup (u u') :
    S.view h w (u ⊔ u') = S.view h w u ⊔ S.view h w u' :=
  (S.W.lens 0 h).readWire_sup w u u'

theorem view_nonneg (u) : 0 ≤ S.view h w u := by
  rw [← S.view_bot h w, S.view_le_view]
  exact bot_le

theorem view_le (u) : S.view h w u ≤ Em.c G A (max 0 h) :=
  (S.W.lens 0 h).readWire_le_c w u

theorem rk_view (u) : rk (S.view h w u) = (len S.W.D).sb u := by
  rw [view_def, Arrows.Scene.Lens.rk_readWire, zero_mul, add_zero]

theorem len_box : len S.W.D (S.W.eval h (S.box w)) = max 0 h * rate G A.lab := by
  simpa only [sub_zero] using! (S.W.lens 0 h).len_wire w

theorem range_view :
    Set.range (S.view h w) = Set.Icc 0 (Em.c G A (max 0 h)) := by
  simpa only [Em.c_zero] using! S.W.range_readWire w 0 h

theorem capture_view (u) : S.capture h w (S.view h w u) = u :=
  Function.leftInverse_invFun (S.view_injective h w) u

theorem view_capture {x : Em G A} (lo : 0 ≤ x) (hi : x ≤ Em.c G A (max 0 h)) :
    S.view h w (S.capture h w x) = x :=
  Function.invFun_eq (show x ∈ Set.range (S.view h w) by rw [range_view]; exact ⟨lo, hi⟩)

theorem view_prodSb (u u') :
    S.view h (w.prod v) ((S.W.dual h).prodSb u u') =
      (S.view h w u).pair (S.view h v u') :=
  (S.W.lens 0 h).readWire_prodSb w v u u'

theorem view_graph_dual (f : Approx S.plan.N A B) :
    S.view h (v.prod w) ((S.W.dual h).graphSb ((S.W.dual h).map (w.dual v f))) =
      ((Em.c G B (max 0 h)).pair (Em.c G A 0)).act S.rates (upperShear f).symm :=
  (S.W.lens 0 h).readWire_graphSb w v f

theorem state_view_graph (f : Approx S.plan.N A B) :
    (S.view h (v.prod w) ((S.W.dual h).graphSb ((S.W.dual h).map (w.dual v f)))).state =
      push (upperShear f).gate.symm
        (anchor G B.lab (max 0 h) ⊗ₑ anchor G A.lab 0) := by
  rw [view_graph_dual]
  rfl

theorem view_graph (f : Approx S.plan.N A B) :
    S.view h (v.prod w) ((S.W.dual h).graphSb ((S.W.eval h).map (S.boxDual w v f))) =
      ((Em.c G B (max 0 h)).pair (Em.c G A 0)).act S.rates (upperShear f).symm := by
  rw [boxDual_def, eval_map_inc]
  exact S.view_graph_dual h w v f

theorem cross_iff_view {a b t : ℝ} {u u'} :
    S.W.Cross (X := w.row) a b t u u' ↔
      S.view a w u ≤ shift (S.view b w u') t := by
  rw [view, view, ← Em.act_shift, Em.act_le_act]
  rfl

theorem view_drop {a b t : ℝ} (q : Step a b t) (u) :
    S.view b w (S.W.drop a b t u) = shift (S.view a w u) (-t) ⊔ 0 := by
  rw [view, view, S.W.read_drop q, Em.act_sup, Em.act_shift, Em.act_zero]

theorem view_trim {a b t : ℝ} (q : Step a b t) (u) :
    S.view a w (S.W.trim a b t u) =
      shift (S.view b w u) t ⊓ Em.c G A (max 0 a) := by
  rw [view, view, S.W.read_trim q, Em.act_inf, Em.act_shift,
    emScene.anchor, Em.act_c]

theorem view_push_gate (e : ApproxGate S.plan.N A B) (u) :
    S.view h w (((S.W.eval h).map (S.boxDual w v e.fwd)).push u) =
      (S.view h v u).act S.rates e.symm := by
  rw [boxDual_def, eval_map_inc]
  exact (S.W.lens 0 h).readWire_push_gate w v e u

theorem view_pull_gate (e : ApproxGate S.plan.N A B) (u) :
    S.view h v (((S.W.eval h).map (S.boxDual w v e.fwd)).pull u) =
      (S.view h w u).act S.rates e := by
  rw [boxDual_def, eval_map_inc]
  exact (S.W.lens 0 h).readWire_pull_gate w v e u

theorem view_push (f : Approx S.plan.N A B) (u) :
    S.view h w (((S.W.eval h).map (S.boxDual w v f)).push u) =
      (S.view h v u).pull S.rates f 0 := by
  rw [boxDual_def, eval_map_inc]
  exact (S.W.lens 0 h).readWire_push w v f u

theorem view_pull (f : Approx S.plan.N A B) (u) :
    S.view h v (((S.W.eval h).map (S.boxDual w v f)).pull u) =
      (S.view h w u).direct S.rates f (max 0 h) := by
  rw [boxDual_def, eval_map_inc]
  exact (S.W.lens 0 h).readWire_pull w v f u

theorem view_push_exact (f : Hom A B) (u) :
    S.view h w (((S.W.eval h).map (S.boxExact w v f)).push u) =
      (S.view h v u).inverse f 0 := by
  rw [boxExact_def, eval_map_inc]
  exact (S.W.lens 0 h).readWire_push_exact w v f u

theorem view_pull_exact (f : Hom A B) (u) :
    S.view h v (((S.W.eval h).map (S.boxExact w v f)).pull u) =
      (S.view h w u).forward f (max 0 h) := by
  rw [boxExact_def, eval_map_inc]
  exact (S.W.lens 0 h).readWire_pull_exact w v f u

end OAI.NumberTheory.Langlands.EN.Socket
