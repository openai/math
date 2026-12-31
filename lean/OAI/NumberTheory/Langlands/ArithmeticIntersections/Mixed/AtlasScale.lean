module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScaleDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Glass.GlassBasic

/-!
# Zoom commutes with arithmetic scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith}

theorem Glass.read_comm (g h : Glass) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (f : Profile G) :
    g.read (h.read f) = h.read (g.read f) := by
  ext ⟨x,k⟩
  obtain ⟨x,rfl⟩ := Multiplicative.ofAdd.surjective x
  simp only [read_apply]
  rw [mul_left_comm, sub_right_comm]

theorem Hub.zoom_scale (x : Hub R) (c : ℝ) (Y : R.Bundle)
    (d : {x : ℝ // 0 < x}) :
    (x.zoom c Y).scale d = (x.scale d).zoom c (Y.scale d) := by
  refine congrArg (Hub.mk _) ?_
  funext F f
  exact congrArg (fun p => (tLeft Y.gen).sub (x.slot F p)) (Glass.read_comm _ _ f)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
