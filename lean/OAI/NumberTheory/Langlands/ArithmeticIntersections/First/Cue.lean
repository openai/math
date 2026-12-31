module

public import OAI.NumberTheory.Langlands.LMS.RestrictSlot.RestrictSlot

/-! # Passing a finite order comparison with spectators

Here "cue" is just a finite test data set on the points, with
the shifts **already fixed**. The desired order is
center ≥ meet of terminals, also for words (tensor products).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

structure Cue (Ω : Type) where
  center : Ω
  term : Finset Ω
  nonempty : term.Nonempty
  g : Ω → ℝ
  low : ∃ i ∈ term, g i ≤ g center

namespace Cue

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
   {A B D : Row C} {Ω : Type} (t : Cue Ω)

def bar (x : Ω → S A) : S A :=
  t.term.inf' t.nonempty fun i => shift (x i) (t.g i)

def Pass (x : Ω → S A) : Prop :=
  t.bar x ≤ shift (x t.center) (t.g t.center)

/-- Pointwise tensor. -/
def mul (x : Ω → S A) (y : Ω → S B) := fun i => S.mul (x i) (y i)

variable {x : Ω → S A} {y : Ω → S B} {z : Ω → S D}

lemma le {i} (hi : i ∈ t.term) : t.bar x ≤ shift (x i) (t.g i) :=
  Finset.inf'_le _ hi

lemma bar_rel (r : S A → S B → Prop)
    (meet : ∀ ⦃a a' b b'⦄, r a b → r a' b' → r (a ⊓ a') (b ⊓ b'))
    (h : ∀ i, r (shift (x i) (t.g i)) (shift (y i) (t.g i))) :
    r (t.bar x) (t.bar y) := by
  classical
  unfold bar
  generalize t.nonempty = e
  generalize t.term = s at *
  induction s using Finset.induction_on with
  | empty => simp at e
  | @insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with h0 | he
    · subst s; simpa using h i
    rw [Finset.inf'_insert he,Finset.inf'_insert he]
    exact meet (h i) (ih he)

lemma static (a : S A) : t.Pass (fun _ => a) := by
  obtain ⟨i,hi,h⟩ := t.low
  exact (t.le hi).trans (shift_mono le_rfl h)

lemma map (f : S A → S B)
    (mi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (ms : ∀ a u, f (shift a u) = shift (f a) u)
    (ml : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (h : ∀ i, f (x i) = y i) : t.Pass x ↔ t.Pass y := by
  have eq := t.bar_rel (x := x) (y := y) (fun a b => f a = b)
    (by rintro _ _ _ _ rfl rfl; apply mi) (fun i => by rw [ms,h])
  rw [Pass,Pass,← eq, ← h, ← ms,ml]

lemma iso (e : A.Iso B) (h : ∀ i, S.act e (x i) = y i) : t.Pass x ↔ t.Pass y :=
  t.map _ (S.act_inf _) (S.act_shift _) (fun _ _ => S.act_le_act _) h

lemma comm : t.Pass (mul x y) ↔ t.Pass (mul y x) :=
  t.iso (.mulComm ..) (fun _ => S.act_mulComm ..)

lemma assoc : t.Pass (mul (mul x y) z) ↔ t.Pass (mul x (mul y z)) :=
  t.iso (.mulAssoc ..) (fun _ => S.act_mulAssoc ..)

lemma static_left (a : S A) : t.Pass (mul (fun _ => a) y) ↔ t.Pass y :=
  (t.map (S.mul a) (S.mul_inf_right a) (S.mul_shift a)
    (fun _ _ => S.mul_le_mul_right_iff _) (fun _ => rfl)).symm

lemma exchange : t.Pass (mul x (mul y z)) ↔ t.Pass (mul y (mul x z)) := by
  rw [← t.assoc,← t.assoc]
  refine t.iso (.mul (.mulComm ..) (.refl _)) ?_
  intro i
  unfold mul
  rw [LMS.act_mul,LMS.act_mulComm,LMS.act_refl]

variable {x' : Ω → S A}

lemma meet (h : t.Pass (mul x z)) (h' : t.Pass (mul x' z)) :
    t.Pass (mul (fun i => x i ⊓ x' i) z) := by
  let p := t.bar (mul (fun i => x i ⊓ x' i) z)
  have both (i) (hi : i ∈ t.term) :
      p ≤ shift (S.mul (x i) (z i)) (t.g i) ⊓ shift (S.mul (x' i) (z i)) (t.g i) := by
    rw [← shift_inf,← S.mul_inf_left]
    exact t.le hi
  change p ≤ shift (S.mul _ _) _
  rw [S.mul_inf_left,shift_inf]
  exact le_inf ((Finset.le_inf'_iff .. |>.mpr (fun i hi => (both i hi).trans inf_le_left)).trans h)
    ((Finset.le_inf'_iff .. |>.mpr (fun i hi => (both i hi).trans inf_le_right)).trans h')

/-- One restricted input, all other factors passive. The shear sees
the joint comparison; terminal invariance passes to the meet. -/
lemma restrict {s : A.Same B} {σ : s.sum.Iso s.sum}
    (h : ∀ i, LMS.RestrictSlot s σ (y i) (x i))
    (hy : t.Pass (mul y z)) : t.Pass (mul x z) := by
  let f := S.sum (s.mul (.refl D))
  let ρ := LMS.RestrictSlot.passive σ D
  have k := t.bar_rel (x := mul x z) (y := mul y z) (fun a b => S.act ρ (f a b) = f a b)
    (by
      intro _ _ _ _ h h'
      unfold f at *
      rw [S.sum_inf,S.act_inf,h,h'])
    (by
      intro i
      dsimp only [mul]
      rw [← S.mul_shift,← S.mul_shift]
      exact (h i).fix_mul _)
  change t.bar _ ≤ shift (S.mul _ _) _
  rw [← S.mul_shift]
  exact (h t.center).le_mul _ k (by rw [S.mul_shift]; exact hy)

end Cue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
