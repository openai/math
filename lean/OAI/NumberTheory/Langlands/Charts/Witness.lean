module

public import OAI.NumberTheory.Langlands.SeamVolume

/-!
# Witness calculus

A stable, structural witness relation closed under identities and composition
is automatically additive. The broadest lower (resp. upper) witness relation
in a priced seam has these properties.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Charts
open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] {H : Charts C}

namespace Rel
variable {R : H.Rel} {A B D E : Row C}

theorem Iso.symm {x : H A} {y : H B} {e : A.Iso B} (w : R.Iso x e y) : R.Iso y e.symm x :=
  ⟨w.2, w.1⟩

namespace Theory
variable (r : R.Theory)
include r

theorem iso_refl (x : H A) : R.Iso x (.refl A) x := ⟨r.aid x, r.aid x⟩

theorem iso_trans {x : H A} {y : H B} {z : H D} {e : A.Iso B} {f : B.Iso D}
    (w : R.Iso x e y) (w' : R.Iso y f z) : R.Iso x (e.trans f) z :=
  ⟨r.seq e.same f.same w.1 w'.1, r.seq f.same.symm e.same.symm w'.2 w.2⟩

theorem seq_eq (h : A.Same B) (k : B.Same D) {x : H A} {y : H B} {z : H D} {f g}
    {u : Mor A.obj D.obj} (w : R x f y) (w' : R y g z) (he : f ≫ₐ g = u) : R x u z :=
  he ▸ r.seq h k w w'

theorem zero (h : A.Same B) (x : H A) (y : H B) : R x 0 y :=
  r.seq_eq h.left h.right.symm (r.inl h x y) (r.snd h x y) (bip.inl_snd ..)

theorem sum {x : H A} {y : H D} {x' : H B} {y' : H E} {f g}
    (h : A.Same B) (k : D.Same E) (l : A.Same D)
    (w : R x f y) (w' : R x' g y') :
    R (H.sum h x x') (bip.map f g) (H.sum k y y') := by
  have i := l.symm.trans h
  apply r.seq_eq (h.right.symm.trans i.right) (i.left.symm.trans k.left)
    (r.sum_left h i x' w) (r.sum_right i k y w')
  rw [bip.map_seq_map, Mor.seq_aid, Mor.aid_seq]

theorem desc {x : H A} {x' : H B} {y : H D} {f g} (h : A.Same B) (k : A.Same D)
    (w : R x f y) (w' : R x' g y) :
    R (H.sum h x x') (bip.desc f g) y := by
  have l := (Row.Same.refl D).left
  apply r.seq_eq (h.left.symm.trans (k.trans l)) l.symm (r.sum h .rfl k w w') (r.codiag y)
  apply bip.ext_out <;> simp [Mor.seq_add]

theorem lift {x : H D} {y : H A} {y' : H B} {f g} (h : A.Same B) (k : D.Same A)
    (w : R x f y) (w' : R x g y') :
    R x (bip.lift f g) (H.sum h y y') := by
  have l := (Row.Same.refl D).left
  apply r.seq_eq l (l.symm.trans (k.trans h.left)) (r.diag x) (r.sum .rfl h k w w')
  apply bip.ext_in <;> simp [Mor.add_seq]

theorem add {x : H A} {y : H B} {f g} (h : A.Same B) (w : R x f y) (w' : R x g y) :
    R x (f + g) y := by
  have l := (Row.Same.refl A).left
  apply r.seq_eq l (l.symm.trans h) (r.diag x) (r.desc .rfl h w w')
  simp [Mor.add_seq]

theorem neg_aid (x : H A) : R x (- Langlands.aid _) x := by
  let e := Row.Iso.mulOne A
  obtain ⟨u, v⟩ := r.mul_one x
  have n := r.mul_right .rfl x (r.origin (Row.Same.refl 1) (- Langlands.aid _))
  apply r.seq_eq e.same.symm e.same v (r.seq .rfl e.same n u)
  have hn : Langlands.aid A.obj ⊗ₐ (- Langlands.aid (1 : Row C).obj) = - Langlands.aid _ := by
    change (tLeft A.obj).map _ = _
    simp; rfl
  erw [hn, Mor.neg_seq, Mor.aid_seq, Mor.seq_neg, e.inv_hom]

theorem neg {x : H A} {y : H B} {f} (h : A.Same B) (w : R x f y) : R x (- f) y := by
  apply r.seq_eq .rfl h (r.neg_aid x) w
  rw [Mor.neg_seq, Mor.aid_seq]

theorem from_sum {x : H A} {x' : H B} {y : H D} {h : A.Same B} {f : Mor h.sum.obj D.obj}
    (k : A.Same D) (h₁ : R x (bip.inl ≫ₐ f) y) (h₂ : R x' (bip.inr ≫ₐ f) y) :
    R (H.sum h x x') f y := by
  convert r.desc h k h₁ h₂ using 2
  apply bip.ext_out <;> simp

theorem to_sum {x : H A} {y : H B} {z : H D} {h : B.Same D} {f : Mor A.obj h.sum.obj}
    (k : A.Same B) (h₁ : R x (f ≫ₐ bip.fst) y) (h₂ : R x (f ≫ₐ bip.snd) z) :
    R x f (H.sum h y z) := by
  convert r.lift h k h₁ h₂ using 2
  apply bip.ext_in <;> simp

theorem sum_origin (h : A.Same B) :
    R.Iso (H.sum h (H.origin A) (H.origin B)) (.refl _) (H.origin _) :=
  ⟨r.from_sum h.left (r.origin h.left _) (r.origin h.right _),
   r.to_sum h.left.symm (r.origin h.left.symm _) (r.origin h.right.symm _)⟩

theorem mul {x : H A} {x' : H B} {y : H D} {y' : H E} {f g} (h : A.Same D) (k : B.Same E)
    (w : R x f y) (w' : R x' g y') : R (H.mul x x') (f ⊗ₐ g) (H.mul y y') := by
  apply r.seq_eq (h.mul .rfl) ((Row.Same.refl _).mul k)
    (r.mul_left h x' w) (r.mul_right k y w')
  erw [tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]

end Theory

/-- Composition of witnesses. -/
private def comp (R : H.Rel) : H.Rel where
  holds {A D} x u z := ∃ (B : Row C) (_h : A.Same B) (_k : B.Same D), ∃ y f g,
    R x f (y : H B) ∧ R y g z ∧ f ≫ₐ g = u

private theorem comp_stable (r : R.Stable) : (comp R).Stable where
  sum_left h k z := by
    rintro ⟨B, h₁, h₂, y, f, g, w, w', rfl⟩
    have l := h₁.symm.trans h
    refine ⟨_, h.right.symm.trans l.right, l.right.symm.trans k.right, _, _, _,
      r.sum_left h l z w, r.sum_left l k z w', ?_⟩
    rw [bip.map_seq_map, Mor.aid_seq]
  sum_right h k z := by
    rintro ⟨B, h₁, h₂, y, f, g, w, w', rfl⟩
    have l := h.trans h₁
    refine ⟨_, h.left.symm.trans l.left, l.left.symm.trans k.left, _, _, _,
      r.sum_right h l z w, r.sum_right l k z w', ?_⟩
    rw [bip.map_seq_map, Mor.aid_seq]
  mul_left _ z := by
    rintro ⟨B, h₁, h₂, y, f, g, w, w', rfl⟩
    refine ⟨_, h₁.mul .rfl, h₂.mul .rfl, _, _, _, r.mul_left h₁ z w, r.mul_left h₂ z w', ?_⟩
    erw [tMap_seq_tMap, Mor.aid_seq]
  mul_right _ z := by
    rintro ⟨B, h₁, h₂, y, f, g, w, w', rfl⟩
    refine ⟨_, (Row.Same.refl _).mul h₁, (Row.Same.refl _).mul h₂, _, _, _,
      r.mul_right h₁ z w, r.mul_right h₂ z w', ?_⟩
    erw [tMap_seq_tMap, Mor.aid_seq]
  shift _ t := by
    rintro ⟨B, h₁, h₂, y, f, g, w, w', rfl⟩
    exact ⟨_, h₁, h₂, _, _, _, r.shift h₁ t w, r.shift h₂ t w', rfl⟩

private theorem theory (st : R.Stable) (str : R.Structural)
    (cmp : ∀ {A B} {x : H A} {y : H B} {f}, comp R x f y → R x f y) :
    R.Theory where
  toStable := st
  toStructural := str
  seq h k := fun w w' => cmp ⟨_, h, k, _, _, _, w, w', rfl⟩
  aid x := by
    obtain ⟨w, w'⟩ := str.shift_zero x
    exact cmp ⟨_, .rfl, .rfl, _, _, _, w', w, Mor.aid_seq _⟩

end Rel

namespace Price
variable (P : H.Price)

theorem okLeft : P.LeftOK P.Left where
  sum_left h k z := fun ⟨R, r, w⟩ => ⟨R, r, r.sum_left h k z w⟩
  sum_right h k z := fun ⟨R, r, w⟩ => ⟨R, r, r.sum_right h k z w⟩
  mul_left h z := fun ⟨R, r, w⟩ => ⟨R, r, r.mul_left h z w⟩
  mul_right h z := fun ⟨R, r, w⟩ => ⟨R, r, r.mul_right h z w⟩
  shift h t := fun ⟨R, r, w⟩ => ⟨R, r, r.shift h t w⟩
  mono h k := fun ⟨_, r, w⟩ => r.mono h k w

theorem okRight : P.RightOK P.Right where
  sum_left h k z := fun ⟨R, r, w⟩ => ⟨R, r, r.sum_left h k z w⟩
  sum_right h k z := fun ⟨R, r, w⟩ => ⟨R, r, r.sum_right h k z w⟩
  mul_left h z := fun ⟨R, r, w⟩ => ⟨R, r, r.mul_left h z w⟩
  mul_right h z := fun ⟨R, r, w⟩ => ⟨R, r, r.mul_right h z w⟩
  shift h t := fun ⟨R, r, w⟩ => ⟨R, r, r.shift h t w⟩
  mono h k := fun ⟨_, r, w⟩ => r.mono h k w

variable {P}

theorem Good.theoryLeft (hp : P.Good) : P.Left.Theory := by
  have o := P.okLeft
  have c : P.LeftOK (Rel.comp P.Left) := {
    toStable := Rel.comp_stable o.toStable
    mono _ k := by
      rintro _ _ _ ⟨_, h₁, h₂, _, _, _, w, w', rfl⟩ g z J hJ
      rw [Mor.seq_assoc]
      exact (o.mono h₁ (h₂.trans k) w _ _ hJ).trans (o.mono h₂ k w' g z hJ)
  }
  exact Rel.theory o.toStable hp.lower (fun w => ⟨_, c, w⟩)

theorem Good.theoryRight (hp : P.Good) : P.Right.Theory := by
  have o := P.okRight
  have c : P.RightOK (Rel.comp P.Right) := {
    toStable := Rel.comp_stable o.toStable
    mono _ k := by
      rintro _ _ _ ⟨_, h₁, h₂, _, _, _, w, w', rfl⟩ g z J hJ
      rw [← Mor.seq_assoc]
      exact (o.mono h₂ (k.trans h₁) w' _ _ hJ).trans (o.mono h₁ k w g z hJ)
  }
  exact Rel.theory o.toStable hp.upper (fun w => ⟨_, c, w⟩)

end Price
end OAI.NumberTheory.Langlands.Charts
