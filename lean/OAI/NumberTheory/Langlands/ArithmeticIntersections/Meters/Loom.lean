module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.SceneTariff

/-!
# Loom: center-reinforced copies
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

open Patchwork Measurements Directed
open scoped Ac Classical

variable {D : Ac.{0}} [Tensor D] {good : D → Prop} {N : Type}
variable {p : Scene D (RayStar N) good} {w : Finset (Book N)}
variable {X : Type} [Finite X]

@[implicit_reducible] def back (p : Scene D (RayStar N) good) (s : State p.data X) :
    State p.data X := s ⊔ p.record (0,0) id

@[implicit_reducible] def frame (A : Panel (p.canvas w)) :
    Panel (p.canvas w) := .of _ A.space A.score (back p A.state)

@[implicit_reducible] def prop {A} (x : Patch (p.canvas w) A) :
    Patch (p.canvas w) A := ⟨frame x.lower,frame x.upper,x.fan,x.collect⟩

lemma window (A : Panel (p.canvas w)) :
    p.window (frame A) = p.window A := by
  simp only [Scene.window,frame,Panel.state_of,back,State.val_sup]
  rw [mul_assoc,p.record_mul_score]
  rfl

lemma window' (A : Panel (p.canvas w)) :
    p.window' (frame A) = p.window' A := by
  simp only [Scene.window',frame,Panel.state_of,back,State.val_sup]
  rw [mul_assoc,p.record_mul_score]
  rfl

lemma bill {A B} (x : Patch (p.canvas w) A) (f : Mat A B) (y : Patch (p.canvas w) B)
    (H : ℝ) :
    (p.tariff w).p H ((prop x).connect f (prop y)) = (p.tariff w).p H (x.connect f y) := by
  simp only [Scene.tariff,Scene.bill,prop,Patch.connect,window,window']
  rfl

lemma frame_good {A : Panel (p.canvas w)} (h : A.Good) (c : (0,0) ∈ w) :
    (frame A).Good := by
  refine ⟨h.port, ?_⟩
  simp only [frame,Panel.state_of,back]
  exact h.state.sup (p.mosaic_record c _)

variable (p) in
def Stitch (t : ℕ) (a b : State p.data X) : Prop :=
  ∃ tag : X → Fin t,
    ∀ k {I : Type} [Finite I] (g : I → X), (∀ i, tag (g i) = k) →
      (back p a).pull g = (back p b).pull g

lemma Stitch.symm {t} {a b : State p.data X} (h : Stitch p t a b) : Stitch p t b a := by
  obtain ⟨tag,h⟩ := h
  exact ⟨tag, fun k _ _ g e => (h k g e).symm⟩

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

