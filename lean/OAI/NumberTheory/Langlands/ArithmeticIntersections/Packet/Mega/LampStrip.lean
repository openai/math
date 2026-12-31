module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Lamp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.RefineryBasic
import OAI.NumberTheory.Langlands.CutWindow

/-!
# Reading lattice lamps for single generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith Arith.Place

variable {R : Arith} {D : Wires R} (M : Mega D) [M.Quality]
  {v : M.S.Place} (s : Specialization v) [s.Good]

theorem lamp_strip (p : M.space.pred Mat.one) (a b) :
    M.lamp v a b (s.strip a b _ (M.repCut p)) =
      (M.window s a b).cut (.place (.single 0) p) := by
  unfold lamp
  rw [Obs.cut_place]
  unfold Specialization.strip
  rw [Lat.peek_grow]
  rfl

theorem window_low (p : M.space.pred Mat.one) {a b c} (h : a ≤ b) (k : b ≤ c) :
    (M.window s a c).cut (.place (.single 0) p) ⊓ M.floor s a c b Cut.unit =
      M.lamp v a c (s.strip a b _ (M.repCut p)) := by
  let U := s.strip a c _ (M.repCut p)
  have r : U.Between a c :=
    ⟨h.trans k, by simpa [min_eq_left (h.trans k)] using
      s.strip_lower a c _ (M.repCut p), s.strip_upper _ _ _ _⟩
  rw [← M.lamp_strip, floor, glow, Obs.cut_unit, Cut.unit_tensor,
    ← M.lamp_inf r (Lat.between_scalar h k), s.strip_inf_scalar h k]

omit [s.Good]
theorem sun_lat [LMS.CompletionTheory.{0}] (p : M.space.pred Mat.one)
    {t} (ht : 0 ≤ t) :
    (M.sun s p t).pt = (s.strip 0 t _ (M.repCut p)).pt := by
  rw [pt_sun, sunPt, max_eq_left ht]

omit [M.Quality] in
theorem strip_between (p : M.space.pred Mat.one) {t} (ht : 0 ≤ t) :
    (s.strip 0 t _ (M.repCut p)).Between 0 t :=
  ⟨ht, by simpa [min_eq_left ht] using s.strip_lower 0 t _ (M.repCut p), s.strip_upper _ _ _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
