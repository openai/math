module

public import OAI.NumberTheory.Langlands.EN.Carries
public import OAI.NumberTheory.Langlands.EN.CapDefs
import Mathlib.Tactic.Abel

/-!
# Basic displacement and caps

No `Control` needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A : Lab K}

section Displacement

variable {B : Lab K}

theorem displacement_nonneg (g : Gate A A) (x : State G A) : 0 ≤ displacement g x :=
  dist_nonneg

@[simp]
theorem displacement_eq_zero {g : Gate A A} {x : State G A} :
    displacement g x = 0 ↔ push g x = x :=
  dist_eq_zero

theorem displacement_trans_le (g h : Gate A A) (x : State G A) :
    displacement (g.trans h) x ≤ displacement g x + displacement h x := by
  unfold displacement
  rw [push_trans, ← dist_push h (push g x) x]
  exact dist_triangle ..

@[simp]
theorem displacement_symm (g : Gate A A) (x : State G A) :
    displacement g.symm x = displacement g x := by
  unfold displacement
  rw [← dist_push g (push g.symm x), push_push_symm, dist_comm]

theorem displacement_prod_refl (g : Gate A A) (x : State G A) (y : State G B) :
    displacement (g.prod (.refl B)) (x ⊗ₑ y) = displacement g x := by
  unfold displacement
  rw [push_prod, push_refl, dist_tens_tens_right]

theorem displacement_refl_prod (g : Gate B B) (x : State G A) (y : State G B) :
    displacement ((Gate.refl A).prod g) (x ⊗ₑ y) = displacement g y := by
  unfold displacement
  rw [push_prod, push_refl, dist_tens_tens_left]

theorem Carries.displacement_eq {e : Gate A B} {x : State G A} {y : State G B}
    (h : Carries e x y) {g : Gate A A} {f : Gate B B} (hc : ∀ a, e (g a) = f (e a)) :
    displacement g x = displacement f y := by
  have he : g.trans e = e.trans f := Gate.ext hc
  unfold displacement
  rw [← dist_push e, ← push_trans, he, push_trans, h.eq]

@[simp]
theorem displacement_warm (g : Gate A A) (x : State G A) (t : ℝ) :
    displacement g (warm x t) = displacement g x := by
  unfold displacement
  rw [push_warm, dist_warm]

end Displacement

variable {B : ALab K}

section Emission

theorem disp_nonneg (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State G B.lab) :
    0 ≤ disp B f x y :=
  displacement_nonneg ..

variable {f : Map A B.lab} {x : State G A} {y : State G B.lab}

@[simp]
theorem disp_eq_zero : disp B f x y = 0 ↔ Emit B f x y :=
  displacement_eq_zero

theorem disp_warm (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State G B.lab)
    (t : ℝ) :
    disp B f (warm x t) (warm y t) = disp B f x y := by
  unfold disp
  rw [← warm_tens, displacement_warm]

theorem emit_warm_iff (t : ℝ) : Emit B f (warm x t) (warm y t) ↔ Emit B f x y := by
  rw [← disp_eq_zero, disp_warm, disp_eq_zero]

theorem Emit.disp_zero (h : Emit B f x y) : disp B f x y = 0 :=
  disp_eq_zero.mpr h

theorem Emit.eq (h : Emit B f x y) : push (shear B f) (x ⊗ₑ y) = x ⊗ₑ y := h

theorem Emit.carries (h : Emit B f x y) : Carries (shear B f) (x ⊗ₑ y) (x ⊗ₑ y) := h

theorem Emit.warm (h : Emit B f x y) (t : ℝ) : Emit B f (warm x t) (warm y t) :=
  (emit_warm_iff t).mpr h

theorem emit_anchor (G : Geo K) (B : ALab K) (f : Map A B.lab) {s t : ℝ} (h : t ≤ s) :
    Emit B f (anchor G A s) (anchor G B.lab t) :=
  push_anchor_control G (shear B f) (fun _ => rfl) h

theorem emits_anchor (G : Geo K) (B : ALab K) {s t : ℝ} (h : t ≤ s) :
    Emits B (anchor G B.lab s) (anchor G B.lab t) :=
  emit_anchor G B (.id _) h

theorem emits_zero (G : Geo K) (B : ALab K) : Emits B (G := G) 0 0 := by
  simpa only [anchor_zero] using emits_anchor G B (le_refl 0)

end Emission

section Single

variable {f : Map A B.lab} {x : State G A} {l u : ℝ} {s : Shift A B}

theorem low_warm_iff (t : ℝ) : Low B f (warm x t) (l+t) ↔ Low B f x l := by
  unfold Low
  rw [← warm_anchor, emit_warm_iff]

theorem Low.emit (h : Low B f x l) : Emit B f x (anchor G B.lab l) := h

theorem Low.warm (h : Low B f x l) (t : ℝ) : Low B f (warm x t) (l+t) :=
  (low_warm_iff t).mpr h

theorem high_warm_iff (t : ℝ) : High s (warm x t) (u+t) ↔ High s x u := by
  unfold High
  rw [← warm_anchor, ← warm_tens, push_warm, warm_inj]

theorem High.eq (h : High s x u) :
    push s.gate (anchor G B.lab u ⊗ₑ x) = anchor G B.lab u ⊗ₑ x := h

theorem High.carries (h : High s x u) :
    Carries s.gate (anchor G B.lab u ⊗ₑ x) (anchor G B.lab u ⊗ₑ x) := h

theorem High.warm (h : High s x u) (t : ℝ) : High s (warm x t) (u+t) :=
  (high_warm_iff t).mpr h

theorem low_anchor (G : Geo K) (B : ALab K) (f : Map A B.lab) {t : ℝ} (h : l ≤ t) :
    Low B f (anchor G A t) l :=
  emit_anchor G B f h

theorem high_anchor (G : Geo K) (s : Shift A B) {t : ℝ} (h : t ≤ u) :
    High s (anchor G A t) u :=
  push_anchor_control G s.gate (fun _ => rfl) h

end Single

section Caps

variable {x : State G B.lab} {l u : ℝ}

theorem High.emit (h : High (.reg B) x u) : Emits B (anchor G B.lab u) x := h

theorem Caps.capped (h : Caps B x l u) : Capped B x := ⟨_, _, h⟩

theorem caps_anchor (G : Geo K) (B : ALab K) (t : ℝ) :
    Caps B (anchor G B.lab t) t t :=
  ⟨le_rfl, low_anchor G B _ le_rfl, high_anchor G _ le_rfl⟩

theorem caps_zero (G : Geo K) (B : ALab K) : Caps B (G := G) 0 0 0 := by
  simpa only [anchor_zero] using caps_anchor G B 0

theorem Caps.warm (h : Caps B x l u) (t : ℝ) : Caps B (warm x t) (l+t) (u+t) :=
  ⟨add_le_add_left h.le _, h.low.warm t, h.high.warm t⟩

theorem Capped.warm (h : Capped B x) (t : ℝ) : Capped B (warm x t) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.warm t).capped

theorem IsEven.eq (h : IsEven B x) : push (negGate B) x = x := h

theorem IsEven.carries (h : IsEven B x) : Carries (negGate B) x x := h

theorem IsEven.warm (h : IsEven B x) (t : ℝ) : IsEven B (warm x t) :=
  h.carries.warm t

theorem isEven_anchor (G : Geo K) (B : ALab K) (t : ℝ) :
    IsEven B (anchor G B.lab t) :=
  push_anchor G _ t

end Caps

/-- Change coordinates, possibly differently on the two sides, if both
gates identify the same states. -/
theorem displacement_eq_of_square {C : Lab K} {e e' : Gate A C} {x : State G A}
    {y : State G C} (h : Carries e x y) (h' : Carries e' x y)
    {g : Gate A A} {g' : Gate C C} (hc : ∀ a, e' (g a) = g' (e a)) :
    displacement g x = displacement g' y := by
  have he : g.trans e' = e.trans g' := Gate.ext hc
  unfold displacement
  rw [← dist_push e', ← push_trans, he, push_trans, h.eq, h'.eq]

section Signed

variable {x y : State G B.lab}

/-- Signed-interchange identity on an arrow. -/
theorem Emits.signed (h : Emits B x y) :
    dist (push (negGate B) y ⊗ₑ x) (x ⊗ₑ y) = disp B (.id _) y x := by
  let g := (Gate.swap B.lab B.lab).trans ((negGate B).prod (.refl _))
  have hg : push g (x ⊗ₑ y) = push (negGate B) y ⊗ₑ x := by
    unfold g
    rw [push_trans, push_swap, push_prod, push_refl]
  rw [← hg, ← displacement, disp, ← displacement_symm (shear ..)]
  apply displacement_eq_of_square
    (h.carries.trans (.swap ..)) (h.carries.symm.trans (.swap ..))
  intro a
  simp only [g, Gate.trans_apply, Gate.prod_apply, Gate.swap_apply, Gate.refl_apply,
    negGate_apply, shear_apply, shear_symm_apply, Map.id_apply]
  apply Prod.ext
  · show (a.1 : B) - -(a.2 : B) = (a.2 : B) + (a.1 : B)
    abel
  · show -(a.2 : B) = (a.1 : B) - ((a.2 : B) + (a.1 : B))
    abel

theorem Emits.antisymm (h : Emits B x y) (h' : Emits B y x) : x = y :=
  (tens_inj.mp (dist_eq_zero.mp (h.signed.trans h'.disp_zero))).2

theorem Emits.isEven (h : Emits B x x) : IsEven B x :=
  (tens_inj.mp (dist_eq_zero.mp (h.signed.trans h.disp_zero))).1

end Signed

/-- Word bound for a commutator. -/
theorem displacement_commutator_le (g h : Gate A A) (x : State G A) :
    displacement ((g.trans h).trans (g.symm.trans h.symm)) x ≤
    2 * (displacement g x + displacement h x) := by
  rw [two_mul]
  apply (displacement_trans_le ..).trans (add_le_add (displacement_trans_le ..) ?_)
  simpa only [displacement_symm] using displacement_trans_le g.symm h.symm x

section Trans

/-- Transitivity bound, using the commutator on three registers. -/
theorem disp_comp_le (B C : ALab K) (f : Map A B.lab) (g : B.Hom C)
    (x : State G A) (y : State G B.lab) (z : State G C.lab) :
    disp C (g.toMap.comp f) x z ≤ 2 * (disp B f x y + disp C g.toMap y z) := by
  let w := x ⊗ₑ y ⊗ₑ z
  let a := Gate.assoc A B.lab C.lab
  let u := a.symm.trans (((shear B f).prod (.refl C.lab)).trans a)
  let v := (Gate.refl A).prod (shear C g.toMap)
  have hu : displacement u w = disp B f x y := by
    rw [disp, ← displacement_prod_refl (shear B f) _ z]
    apply (Carries.assoc x y z).symm.displacement_eq
    intro; rfl
  have hv : displacement v w = disp C g.toMap y z := displacement_refl_prod ..
  rw [← hu, ← hv]
  apply le_of_eq_of_le _ (displacement_commutator_le u v w)
  rw [disp, ← displacement_refl_prod _ y]
  apply (carries (push_swap12 y x z)).displacement_eq
  rintro ⟨b,a',c⟩
  change (a', (b : B), (c : C) + g (f a')) =
    (a', (b : B) + (f a' : B) + -(f a' : B),
      (c : C) + g ((b : B) + (f a' : B)) + - g ((b : B) + (f a' : B) + -(f a' : B)))
  rw [add_neg_cancel_right, map_add]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  abel

theorem Emit.trans {C : ALab K} {f : Map A B.lab} {g : B.Hom C}
    {x : State G A} {y : State G B.lab} {z : State G C.lab}
    (h : Emit B f x y) (k : Emit C g.toMap y z) :
    Emit C (g.toMap.comp f) x z := by
  rw [← disp_eq_zero]
  have d := disp_comp_le B C f g x y z
  rw [h.disp_zero, k.disp_zero, add_zero, mul_zero] at d
  exact le_antisymm d (disp_nonneg ..)

theorem Emit.trans_id {f : Map A B.lab} {x : State G A} {y z : State G B.lab}
    (h : Emit B f x y) (k : Emits B y z) : Emit B f x z :=
  h.trans (g := .id B) k

theorem Emits.trans {x y z : State G B.lab}
    (h : Emits B x y) (k : Emits B y z) : Emits B x z :=
  h.trans_id k

end Trans

theorem Low.mono {f : Map A B.lab} {x : State G A} {l l' : ℝ}
    (h : Low B f x l) (hl : l' ≤ l) : Low B f x l' :=
  h.emit.trans_id (emits_anchor G B hl)

theorem High.reg_mono {x : State G B.lab} {u u' : ℝ}
    (h : High (.reg B) x u) (hu : u ≤ u') : High (.reg B) x u' :=
  (emits_anchor G B hu).trans h.emit

theorem Caps.mono {x : State G B.lab} {l u l' u' : ℝ}
    (h : Caps B x l u) (hl : l' ≤ l) (hu : u ≤ u') : Caps B x l' u' :=
  ⟨hl.trans (h.le.trans hu), h.low.mono hl, h.high.reg_mono hu⟩

end OAI.NumberTheory.Langlands.EN
