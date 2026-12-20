module
public import OAI.NumberTheory.HeckeWeil.EN.Heat
public import OAI.NumberTheory.HeckeWeil.EN.Caps

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter AR

variable {s : Scale} {G : Geo s} {A B C D : Reg s}
variable {t : ℝ}

lemma heat_act_prod (x : G (A ×ₑ B)) (g : Gate A C) (h : Gate B D) (t : ℝ) :
    heat ((g.prod h).act x) t = (g.prod h).act (heat x t) :=
  (drift_heat ..).unique <| ((drift_heat x t).act _).congr (by simp [reading])

lemma heat_assoc (x : G (A ×ₑ B)) (z : G C) (t : ℝ) :
    heat ((Gate.assoc _ _ _).act (x ⊗ₑ z)) t =
      (Gate.assoc _ _ _).act (heat x t ⊗ₑ z) :=
  (drift_heat ..).unique <|
    (((drift_heat x t).tensor (drift_zero z t)).act _).congr (by simp [reading])

lemma heat_inter (x : G (A ×ₑ B)) (y : G (C ×ₑ D)) (t : ℝ) :
    heat ((Gate.inter _ _ _ _).act (x ⊗ₑ y)) t =
      (Gate.inter _ _ _ _).act (heat x t ⊗ₑ heat y t) :=
  (drift_heat ..).unique <|
    (((drift_heat x t).tensor (drift_heat y t)).act _).congr (by simp [reading])

lemma emit_reading_cold (f : Value (A ×ₑ B) C) (ht : 0 ≤ t) :
    Emit (reading G A B t) f 0 := by
  let p (i : s.idx) (a : A i) :=
    Gate.ctrlProd (fun b : B i => Equiv.addRight (f i (a, b)))
  have e : (Gate.shear f).trans (Gate.assoc _ _ _) =
      (Gate.assoc _ _ _).trans (Gate.ctrl (A := A) (B := B ×ₑ C) (C := B ×ₑ C) p) := rfl
  apply (Gate.assoc A B C).act_injective
  rw [← Gate.act_trans, e, Gate.act_trans, reading, Gate.act_assoc, tensor_zero, ← anchor_zero]
  exact G.control (A := A) (B := B ×ₑ C) p ht

lemma emit_reading_fst (f : Value A C) (t : ℝ) :
    Emit (reading G A B t) (f ∘ₑ Value.fst A B) (anchor t) :=
  (emit_anchor f le_rfl).fst _

lemma emit_reading_hot (f : Value A (B ×ₑ C)) (ht : 0 ≤ t) :
    Emit (anchor t) f (reading G B C t) :=
  Upper.emit ((upper_anchor le_rfl).tensor (upper_zero.mono ht)) f

lemma disp_heat_left (x : G (A ×ₑ B)) (f : Value (A ×ₑ B) C) (y : G C) (t : ℝ) :
    disp (heat x t) f y ≤ disp x f y :=
  (drift_heat x t).disp (drift_zero y t) f
    ((eventually_ge_atTop 0).mono fun _ => emit_reading_cold _)

lemma disp_heat_fst (x : G (A ×ₑ B)) (f : Value A C) (y : G C) (ht : 0 ≤ t) :
    disp (heat x t) (f ∘ₑ Value.fst A B) (shift y t) ≤ disp x (f ∘ₑ Value.fst A B) y :=
  (drift_heat x t).disp (drift_shift y ht) _
    (Eventually.of_forall (emit_reading_fst f))

lemma disp_heat_right (x : G A) (f : Value A (B ×ₑ C)) (y : G (B ×ₑ C)) (ht : 0 ≤ t) :
    disp (shift x t) f (heat y t) ≤ disp x f y :=
  (drift_shift x ht).disp (drift_heat y t) f
    ((eventually_ge_atTop 0).mono fun _ => emit_reading_hot _)

lemma disp_heat_inr (x : G A) (f : Value A C) (y : G (B ×ₑ C)) (t : ℝ) :
    disp x (Value.inr B C ∘ₑ f) (heat y t) ≤ disp x (Value.inr B C ∘ₑ f) y :=
  (drift_zero x t).disp (drift_heat y t) _
    (Eventually.of_forall (fun _ => (emit_origin f).inr _))

/-- Triangular test: quotient depends only on quotient; can heat both. -/
lemma disp_heat_both (x : G (A ×ₑ B)) (f : Value A C) (g : Value (A ×ₑ B) D)
    (y : G (C ×ₑ D)) (t : ℝ) :
    disp (heat x t) ((f ∘ₑ Value.fst A B).pair g) (heat y t) ≤
      disp x ((f ∘ₑ Value.fst A B).pair g) y :=
  (drift_heat x t).disp (drift_heat y t) _
    ((eventually_ge_atTop 0).mono fun d hd =>
      (emit_reading_fst f d).pair (emit_reading_cold g hd))

lemma Emit.heat_left {x : G (A ×ₑ B)} {f : Value (A ×ₑ B) C} {y : G C}
    (h : Emit x f y) (t : ℝ) :
    Emit (heat x t) f y :=
  (disp_nonpos ..).mp ((disp_heat_left ..).trans h.disp.le)

lemma Emit.heat_right {x : G A} {f : Value A (B ×ₑ C)} {y : G (B ×ₑ C)}
    (h : Emit x f y) (ht : 0 ≤ t) :
    Emit (AR.shift x t) f (heat y t) :=
  (disp_nonpos ..).mp ((disp_heat_right _ _ _ ht).trans h.disp.le)

lemma Emit.heat_id {x y : G (A ×ₑ B)} (h : Emit x (Value.id _) y) (t : ℝ) :
    Emit (heat x t) (Value.id _) (heat y t) :=
  (disp_nonpos ..).mp ((disp_heat_both x (Value.id A) (Value.snd A B) y t).trans h.disp.le)

lemma Lower.heat {x : G (A ×ₑ B)} {a} (h : Lower x a) (t : ℝ) :
    Lower (heat x t) a :=
  h.arrow.heat_left t

lemma Upper.heat {x : G (A ×ₑ B)} {a} (h : Upper x a) (ht : 0 ≤ t) :
    Upper (heat x t) (a + t) := by
  simpa only [Upper, shift_anchor] using h.arrow.heat_right ht

lemma heat_anchor (a : ℝ) (ht : 0 ≤ t) :
    heat (anch G (A ×ₑ B) a) t = anchor (a + t) ⊗ₑ anchor a := by
  rw [anch, ← tensor_anchor, heat_tensor _ _ ht, shift_anchor]

end OAI.NumberTheory.HeckeWeil.Ent
