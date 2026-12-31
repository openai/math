module

public import OAI.NumberTheory.Langlands.Charts.Witness

/-!
# Rectangle inequality and triangle inequality for priced seams
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Charts.Price.Good
open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C} {P : H.Price} {A B D E : Row C}

/-- Price has increasing differences for enlargement of either chart by witnesses.
Compare connectors resulting from a fixed large connector `u`. -/
theorem rectangle (p : P.Good) {x : H A} {x' : H B} {y : H D} {y' : H E}
    {f : Mor A.obj B.obj} {g : Mor E.obj D.obj}
    (h : A.Same B) (k : D.Same E) (l : A.Same D)
    (wx : P.Left x f x') (wy : P.Right y' g y)
    (u : Mor B.obj E.obj) {J : ℝ} (hJ : 0 < J) :
    P x (f ≫ₐ u) y' J + P x' (u ≫ₐ g) y J ≤
      P x (f ≫ₐ u ≫ₐ g) y J + P x' u y' J := by
  have L := p.theoryLeft
  have R := p.theoryRight
  let a := bip.desc (-bip.inl + f ≫ₐ bip.inr) (bip.inr (X := A.obj))
  let b := bip.lift bip.snd (bip.fst + bip.snd ≫ₐ g)
  let d := bip.map (f ≫ₐ u ≫ₐ g) u
  have wa : P.Left (H.sum h x x') a (H.sum h x x') :=
    L.desc h h.left
      (L.add h.left (L.neg h.left (L.inl ..)) (L.seq h h.right wx (L.inr ..)))
      (L.inr ..)
  have wb : P.Right (H.sum k y y') b (H.sum k.symm y' y) :=
    R.lift k.symm k.right.symm (R.snd ..)
      (R.add k.left.symm (R.fst ..) (R.seq k.right.symm k.symm (R.snd ..) wy))
  have h₁ := h.left.symm.trans l
  have h₂ := k.left.symm.trans k.symm.right
  rw [← p.sum h k l x x' (f ≫ₐ u ≫ₐ g) u y y' hJ]
  refine le_trans ?_ (P.okRight.mono h₂ (h₁.trans k.left) wb d _ hJ)
  refine le_trans ?_ (P.okLeft.mono .rfl (h₁.trans k.symm.right) wa (d ≫ₐ b) _ hJ)
  refine le_trans (le_of_eq ?_) (p.face h k.symm (l.trans k) x x' (a ≫ₐ d ≫ₐ b) y' y (.inr ?_) hJ)
  all_goals simp [a, b, d, Mor.add_seq, Mor.seq_add]

theorem Q_rectangle (p : P.Good) {x x' y y' : H A}
    (wx : P.Left x (aid _) x') (wy : P.Right y' (aid _) y) {J : ℝ} (hJ : 0 < J) :
    P.Q x y' J + P.Q x' y J ≤ P.Q x y J + P.Q x' y' J := by
  unfold Q
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ A.dim_pos.le
  simpa using p.rectangle .rfl .rfl .rfl wx wy (aid _) hJ

theorem desc_le (p : P.Good) (h : A.Same B) (k : A.Same D)
    (x : H A) (y : H B) (f : Mor A.obj D.obj) (g : Mor B.obj D.obj)
    (z : H D) {J : ℝ} (hJ : 0 < J) :
    P (H.sum h x y) (bip.desc f g) z J ≤ P x f z J + P y g z J := by
  have m := (Row.Same.refl D).left
  have e : bip.desc f g = bip.map f g ≫ₐ (bip.fst + bip.snd) := by
    apply bip.ext_out <;> simp [Mor.seq_add]
  rw [e, ← p.sum h .rfl k x y f g z z hJ]
  exact P.okRight.mono m.symm (h.left.symm.trans (k.trans m)) (p.upper.codiag z) _ _ hJ

theorem lift_le (p : P.Good) (h : A.Same B) (k : D.Same A)
    (x : H A) (y : H B) (f : Mor D.obj A.obj) (g : Mor D.obj B.obj)
    (z : H D) {J : ℝ} (hJ : 0 < J) :
    P z (bip.lift f g) (H.sum h x y) J ≤ P z f x J + P z g y J := by
  have m := (Row.Same.refl D).left
  have e : bip.lift f g = (bip.inl + bip.inr) ≫ₐ bip.map f g := by
    apply bip.ext_in <;> simp [Mor.add_seq]
  rw [e, ← p.sum .rfl h k z z f g x y hJ]
  exact P.okLeft.mono m (m.symm.trans (k.trans h.left)) (p.lower.diag z) _ _ hJ

theorem triangle (p : P.Good) (h : A.Same B)
    (x : H A) (y : H B) (f g : Mor A.obj B.obj) {J : ℝ} (hJ : 0 < J) :
    P x (f + g) y J ≤ P x f y J + P x g y J := by
  have m := (Row.Same.refl A).left
  have e : f + g = (bip.inl + bip.inr) ≫ₐ bip.desc f g := by simp [Mor.add_seq]
  rw [e]
  refine le_trans ?_ (p.desc_le .rfl h x x f g y hJ)
  exact P.okLeft.mono m (m.symm.trans h) (p.lower.diag x) _ _ hJ

end OAI.NumberTheory.Langlands.Charts.Price.Good
