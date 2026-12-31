module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SceneFilm

/-!
# Bare patches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Patchwork
open scoped Ac

variable {C : Ac.{0}} {K : Canvas C} {X Y : C}

abbrev single (X : C) : Space C := ⟨.unit,X⟩

lemma panel_good (hx : K.ok X) : (panel K X).Good :=
  (Patch.origin_good (A := single X) hx).lower

lemma single_jump (f : Mor X Y) :
    (fun _ _ => f) = (Mat.jump id f : Mat (single X) (single Y)) := by
  funext x y
  cases x; cases y
  simp [Mat.jump]

namespace Reed

section

variable (K)

@[instance_reducible] def solo (r : Reed X) :=
  r.patch K (single X)

@[instance_reducible] def zero (X : C) : Reed X := ⟨⟨_,aid _⟩, ⟨_,aid _⟩⟩

lemma solo_zero (X : C) :
    (zero X).solo K = Patch.origin K (single X) := by
  let j := Patch.origin K (single X)
  unfold solo patch zero
  exact congrArg (fun m => Patch.mk j.lower j.upper m m) (single_jump (aid _))

lemma solo_fan (r : Reed X) :
    (r.solo K).fan = Mat.jump (A := (r.solo K).lower.space) (B := single X) id r.inlet.f :=
  single_jump _

lemma solo_collect (r : Reed X) :
    (r.solo K).collect = Mat.jump (A := single X) (B := (r.solo K).upper.space) id r.outlet.f :=
  single_jump _

end

lemma solo_good (r : Reed X) (hi : K.ok r.inlet.port) (ho : K.ok r.outlet.port) :
    (r.solo K).Good := ⟨panel_good hi, panel_good ho⟩

open Measurements
variable [Tensor C] {N : Type} {good : C → Prop} {p : Scene C (RayStar N) good}
variable {w : Finset (Book N)}

lemma price_solo (hp : p.ForTariff w) (r t : Reed X) (hi : good r.inlet.port)
    (ho : good t.outlet.port) {H : ℝ} (hH : 0 ≤ H) :
    (p.tariff w).p H ((r.solo _).connect (.id _) (t.solo _)) =
      p.through H (r.inlet.f ≫ₐ t.outlet.f) := by
  have h := p.price_jump (X := .blank (p.canvas w) (single _)) (Y := .blank _ (single _))
    H hH hi ho id (r.inlet.f ≫ₐ t.outlet.f)
  have : Unique ((Panel.blank (p.canvas w) (single r.inlet.port)).space.abc) :=
    inferInstanceAs (Unique Unit)
  rw [Scene.window_blank, Scene.window'_blank, Probe.pull_id, hp.spine_price hH] at h
  rw [Patch.connect, Mat.id_seq, solo_fan, solo_collect, Mat.jump_seq]
  refine h.trans ?_
  simp only [Nat.card_unique, Nat.cast_one, Real.log_one, mul_zero, EReal.coe_zero, add_zero]
  rfl

end Reed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
