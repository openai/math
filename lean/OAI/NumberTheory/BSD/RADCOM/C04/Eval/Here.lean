module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Here

/-!
# Evaluations in arithmetic systems
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

variable [EvalTheory] {W V : Coh} [W.Here] [V.Here]

namespace Map
variable (F : W.Map V) [F.Here] (r : RP)

/-- Restriction of evaluations at rational places. -/
abbrev eval : (V.place r).Ev → (W.place r).Ev :=
  (F.place r).toPlaces.eval

theorem continuous_eval : Continuous (F.eval r) := (F.place r).toPlaces.continuous_eval

theorem measurable_eval : Measurable (F.eval r) := (F.place r).toPlaces.measurable_eval

theorem map_eval : (V.place r).law.map (F.eval r) = (W.place r).law :=
  (F.place r).toPlaces.map_eval

theorem eval_surjective : Function.Surjective (F.eval r) :=
  (F.place r).toPlaces.eval_surjective

theorem len_eval (ω : (V.place r).Ev) {X U} (hx : (W.place r).Local X) (hu : U ≤ X.full) :
    (F.eval r ω).len U = ω.len (F.c.cut U) :=
  (F.place r).toPlaces.len_eval ω hx hu

theorem len_eval_obj (ω : (V.place r).Ev) {X} (hx : (W.place r).Local X) :
    (F.eval r ω).len.obj X = ω.len.obj (F.c.ob X) :=
  (F.place r).toPlaces.len_eval_obj ω hx

end Map
end OAI.NumberTheory.BSD.RADCOM.Coh
