module
public import OAI.NumberTheory.HeckeWeil.EN.Shear

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open OAI.NumberTheory.Transcendence.Schanuel.CAT AR
open scoped unitInterval

variable {s : Scale} {G : Geo s} {A B C D : Reg s}

/-- Midpoint-convex, bounded on a ray ⇒ value never increases above the vertex. -/
lemma ray_anti (d : ℝ → ℝ) (h : ∀ t, 0 ≤ t → d t ≤ (d 0 + d (2 * t)) / 2)
    (b : ℝ) (hb : ∀ t, 0 ≤ t → d t ≤ b) {t : ℝ} (ht : 0 ≤ t) : d t ≤ d 0 := by
  let S := d '' Set.Ici 0
  have hd : BddAbove S := ⟨b, by rintro _ ⟨t, ht, rfl⟩; exact hb t ht⟩
  have ub {t} (ht : 0 ≤ t) : d t ≤ sSup S := le_csSup hd ⟨t, ht, rfl⟩
  apply (ub ht).trans
  have : sSup S ≤ (d 0 + sSup S) / 2 := by
    refine csSup_le ⟨_, 0, Set.self_mem_Ici, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have := ub (t := 2 * u) (mul_nonneg (by norm_num) hu)
    linarith [h u hu]
  linarith

variable {x : G A} {y : G B} {f : Value A B} {t u : ℝ}

/-- Heating the source (overall shift) doesn't increase displacement;
no caps needed, compare to anchors for boundedness in `ray_anti`. -/
lemma disp_heat (x : G A) (f : Value A B) (y : G B) (ht : 0 ≤ t) :
    disp (shift x t) f y ≤ disp x f y := by
  nth_rw 2 [← shift_zero x]
  apply ray_anti (fun t => disp (shift x t) f y) _ (2 * (size x + size y)) _ ht
  · intro u _
    have h := disp_chord (shift x 0) f y (shift x (2 * u)) y halfTime
    rw [chord_shift, chord_same, chord_same, coe_halfTime,
      show (1 - 1 / 2) * 0 + 1 / 2 * (2 * u) = u from by ring] at h
    linarith
  · intro u hu
    apply (disp_le _ _ _ (anchor u) (anchor 0)).trans
    rw [(emit_anchor f hu).disp, zero_add, anchor_zero, anchor, dist_shift]
    exact le_refl _

lemma disp_shift_le (x : G A) (f : Value A B) (y : G B) (h : u ≤ t) :
    disp (shift x t) f (shift y u) ≤ disp x f y := by
  rw [← sub_add_cancel t u, shift_add, disp_shift]
  exact disp_heat _ _ _ (sub_nonneg.mpr h)

lemma Emit.shift_of_le (e : Emit x f y) (h : u ≤ t) :
    Emit (AR.shift x t) f (AR.shift y u) :=
  (disp_nonpos ..).mp ((disp_shift_le _ _ _ h).trans e.disp.le)

lemma lower_anchor (h : u ≤ t) : Lower (anch G A t) u :=
  emit_anchor _ h

@[simp] lemma lower_anchor_self (t : ℝ) : Lower (anch G A t) t :=
  lower_anchor le_rfl

@[simp] lemma lower_zero : Lower (0 : G A) 0 := by
  simpa using lower_anchor_self (G := G) (A := A) 0

lemma isClosed_lower : IsClosed {x : G A | Lower x t} :=
  (isClosed_emit (Value.id A)).preimage (f := fun x => (x, anchor t)) (by fun_prop)

namespace Lower
variable (h : Lower x t)
include h

lemma arrow : Emit x (Value.id _) (anchor t) := h

lemma mono (e : u ≤ t) : Lower x u :=
  h.arrow.trans (emit_anchor _ e)

lemma tensor (h' : Lower y t) : Lower (x ⊗ₑ y) t := by
  rw [Lower, ← tensor_anchor]
  exact h.arrow.prod h'.arrow

lemma shift (r : ℝ) : Lower (shift x r) (t + r) := by
  rw [Lower, ← shift_anchor]; exact h.arrow.shift r

lemma interpolate {x' : G A} (h' : Lower x' u) (r : I) :
    Lower (chord x x' r) ((1 - (r : ℝ)) * t + r * u) := by
  rw [Lower, ← chord_anchor]; exact h.arrow.chord h'.arrow r

lemma chord {x' : G A} (h' : Lower x' t) (r : I) :
    Lower (chord x x' r) t := by
  simpa only [show (1 - (r : ℝ)) * t + r * t = t from by ring] using h.interpolate h' r

lemma halfChord {x' : G A} (h' : Lower x' t) : Lower (halfChord x x') t :=
  h.chord h' _

lemma dil [Conical G] {r : ℝ} (hr : 0 ≤ r) : Lower (dil r x) (r * t) := by
  rw [Lower, ← dil_anchor hr]; exact h.arrow.dil r

end Lower

lemma upper_anchor (h : t ≤ u) : Upper (anch G A t) u :=
  emit_anchor _ h

@[simp] lemma upper_anchor_self (t : ℝ) : Upper (anch G A t) t :=
  upper_anchor le_rfl

@[simp] lemma upper_zero : Upper (0 : G A) 0 := by
  simpa using upper_anchor_self (G := G) (A := A) 0

lemma isClosed_upper : IsClosed {x : G A | Upper x t} :=
  (isClosed_emit (Value.id A)).preimage (f := fun x => (anchor t, x)) (by fun_prop)

namespace Upper
variable (h : Upper x t)
include h

lemma arrow : Emit (anchor t) (Value.id _) x := h

lemma mono (e : t ≤ u) : Upper x u :=
  (emit_anchor _ e).trans h

lemma tensor (h' : Upper y t) : Upper (x ⊗ₑ y) t := by
  rw [Upper, ← tensor_anchor]
  exact h.arrow.prod h'.arrow

lemma shift (r : ℝ) : Upper (shift x r) (t + r) := by
  rw [Upper, ← shift_anchor]; exact h.arrow.shift r

lemma interpolate {x' : G A} (h' : Upper x' u) (r : I) :
    Upper (chord x x' r) ((1 - (r : ℝ)) * t + r * u) := by
  rw [Upper, ← chord_anchor]; exact h.arrow.chord h'.arrow r

lemma chord {x' : G A} (h' : Upper x' t) (r : I) :
    Upper (chord x x' r) t := by
  simpa only [show (1 - (r : ℝ)) * t + r * t = t from by ring] using h.interpolate h' r

lemma halfChord {x' : G A} (h' : Upper x' t) : Upper (halfChord x x') t :=
  h.chord h' _

lemma dil [Conical G] {r : ℝ} (hr : 0 ≤ r) : Upper (dil r x) (r * t) := by
  rw [Upper, ← dil_anchor hr]; exact h.arrow.dil r

end Upper

lemma Upper.emit (h : Upper y t) (f : Value A B) : Emit (anchor t) f y :=
  (emit_anchor f le_rfl).trans h

/-- Fiber coordinate change on padding by an anchor.

If `x` allows controlled permutations on a spectator, we can naturally
transport both it and the spectator through any fiber coordinate change. -/
lemma Gate.pad_of_ctrl
    (ctrl : ∀ q : ∀ i, A i → (B i ≃ B i),
      (Gate.ctrl q).act (x ⊗ₑ anchor t) = x ⊗ₑ anchor t)
    (p : Gate (A ×ₑ B) (C ×ₑ D)) (g : Gate A C)
    (hp : ∀ i a, (p i a).1 = g i a.1) :
    p.act (x ⊗ₑ anchor t) = g.act x ⊗ₑ anchor t := by
  have hi (i) (b) : ((p i).symm b).1 = (g i).symm b.1 := by
    apply (g i).injective
    rw [← hp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let r (i) (a : A i) : B i ≃ D i := {
    toFun := fun b => (p i (a, b)).2
    invFun := fun d => ((p i).symm (g i a, d)).2
    left_inv b := by
      have e : (g i a, (p i (a, b)).2) = p i (a, b) := Prod.ext (hp i (a, b)).symm rfl
      dsimp; rw [e, Equiv.symm_apply_apply]
    right_inv d := by
      have e : (a, ((p i).symm (g i a, d)).2) = (p i).symm (g i a, d) :=
        Prod.ext (by simp [hi]) rfl
      dsimp; rw [e, Equiv.apply_symm_apply]
  }
  let h : Gate B D := fun i => r i 0
  let q (i) (a) := (r i a).trans (h i).symm
  have e : p = (Gate.ctrl q).trans (g.prod h) := by
    apply Gate.ext; intro i z
    change p i z = (g i _, h i ((h i).symm _))
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (hp ..) rfl
  rw [e, Gate.act_trans, ctrl, Gate.act_prod, Gate.act_anchor]

variable [EA G]

lemma Emit.ctrl (h : Emit x f (anch G B t)) (p : ∀ i, B i → (C i ≃ C i)) :
    (Gate.ctrl (fun i a => p i (f i a))).act (x ⊗ₑ anchor t) = x ⊗ₑ anchor t := by
  have e := EA.bound x f p t
  rw [h.disp, mul_zero] at e
  exact (Gate.disp_eq_zero ..).mp (e.antisymm (Gate.disp_nonneg ..))

lemma Emit.map_val (h : Emit x f (anch G B t)) (g : Value B C) :
    Emit x (g ∘ₑ f) (anchor t) :=
  h.ctrl (fun i b => Equiv.addRight (g i b))

namespace Lower
variable (h : Lower x t)
include h

lemma ctrl (p : ∀ i, A i → (C i ≃ C i)) :
    (Gate.ctrl p).act (x ⊗ₑ anchor t) = x ⊗ₑ anchor t :=
  h.arrow.ctrl p

lemma emit_anchor (f : Value A B) : Emit x f (anchor t) :=
  h.arrow.map_val f

lemma emit (f : Value A B) (h' : Upper y t) : Emit x f y :=
  (h.emit_anchor f).trans h'

lemma act (p : Gate A B) : Lower (p.act x) t :=
  (emit_act_iff ..).mpr (h.emit_anchor _)

lemma pad_act (g : Gate A D)
    (p : Gate (A ×ₑ B) (D ×ₑ C)) (hp : ∀ i a, (p i a).1 = g i a.1) :
    p.act (x ⊗ₑ anchor t) = g.act x ⊗ₑ anchor t :=
  p.pad_of_ctrl h.ctrl g hp

/-- Pad on the right: any gate changing only the spectator is allowed. -/
lemma pad (p : Gate (A ×ₑ B) (A ×ₑ C)) (hp : ∀ i a, (p i a).1 = a.1) :
    p.act (x ⊗ₑ anchor t) = x ⊗ₑ anchor t := by
  rw [h.pad_act (.refl _) p hp, Gate.act_refl]

end Lower

@[simp] lemma lower_act_iff (p : Gate A B) : Lower (p.act x) t ↔ Lower x t :=
  ⟨fun h => p.symm_act_act x ▸ h.act p.symm, fun h => h.act _⟩

end OAI.NumberTheory.HeckeWeil.Ent
