module

public import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Gate bookkeeping

`Carries g x y` wraps the equation `push g x = y`. This is for constructing
gate words; use e.g. `(h₁.prod h₂).trans h₃`, `.symm`, `.congr`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B C D : Lab K}

/-- The gate takes `x` to `y`. -/
def Carries (e : Gate A B) (x : State G A) (y : State G B) : Prop :=
  push e x = y

variable {e : Gate A B} {x : State G A} {y : State G B}

theorem carries (h : push e x = y) : Carries e x y := h

namespace Carries

theorem eq (h : Carries e x y) : push e x = y := h

theorem congr (h : Carries e x y) {f : Gate A B} (hf : ∀ a, e a = f a) :
    Carries f x y := (Gate.ext hf) ▸ h

theorem refl (x : State G A) : Carries (.refl _) x x := push_refl x

theorem trans {f : Gate B C} {z : State G C}
    (h : Carries e x y) (k : Carries f y z) : Carries (e.trans f) x z := by
  rw [Carries, push_trans, h.eq, k.eq]

theorem symm (h : Carries e x y) : Carries e.symm y x := ((push_eq_iff e).mp h.eq).symm

theorem of_push (e : Gate A B) (x : State G A) : Carries e x (push e x) := rfl

theorem dist_eq {x' : State G A} {y' : State G B}
    (h : Carries e x y) (k : Carries e x' y') : dist x x' = dist y y' := by
  rw [← h.eq, ← k.eq, dist_push]

theorem prod {f : Gate C D} {u : State G C} {v : State G D}
    (h : Carries e x y) (k : Carries f u v) :
    Carries (e.prod f) (x ⊗ₑ u) (y ⊗ₑ v) := by
  rw [Carries, push_prod, h.eq, k.eq]

theorem prod_iff {f : Gate C D} {u : State G C} {v : State G D} :
    Carries (e.prod f) (x ⊗ₑ u) (y ⊗ₑ v) ↔ Carries e x y ∧ Carries f u v := by
  unfold Carries
  rw [push_prod, tens_inj]

theorem assoc (x : State G A) (y : State G B) (z : State G C) :
    Carries (.assoc ..) ((x ⊗ₑ y) ⊗ₑ z) (x ⊗ₑ y ⊗ₑ z) :=
  push_assoc x y z

theorem swap (x : State G A) (y : State G B) :
    Carries (.swap ..) (x ⊗ₑ y) (y ⊗ₑ x) :=
  push_swap x y

theorem prodUnit (x : State G A) : Carries (.prodUnit _) (x ⊗ₑ 0) x :=
  push_prodUnit x

theorem unitProd (x : State G A) : Carries (.unitProd _) (0 ⊗ₑ x) x :=
  push_unitProd x

theorem warm_iff (t : ℝ) : Carries e (warm x t) (warm y t) ↔ Carries e x y := by
  unfold Carries
  rw [push_warm, warm_inj]

/-- Change coordinates on both sides of a gate. -/
theorem transport {f : Gate A C} {g : Gate B D} {e' : Gate C D}
    {u : State G C} {v : State G D} (h : Carries e x y)
    (hu : Carries f x u) (hv : Carries g y v)
    (hc : ∀ a, g (e a) = e' (f a)) :
    Carries e' u v := by
  refine (hu.symm.trans (h.trans hv)).congr fun a => ?_
  simp only [Gate.trans_apply, hc, Gate.apply_symm_apply]

/-- Transport a fixedness equation. -/
theorem transfer {g : Gate A A} {f : Gate B B}
    (h : Carries g x x) (hy : Carries e x y) (hc : ∀ a, e (g a) = f (e a)) :
    Carries f y y :=
  h.transport hy hy hc

theorem warm (h : Carries e x y) (t : ℝ) : Carries e (warm x t) (warm y t) :=
  (warm_iff t).mpr h

end Carries

end OAI.NumberTheory.Langlands.EN
