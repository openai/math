module

public import OAI.NumberTheory.Langlands.AR.Hom.HomStationary

/-!
# Passive cylinders

Input for making passive transitions *before* forming the projectors.
Think tensoring with a unit-rank register P. `left` tensors rows and
subobjects with P. In addition one has the `right` action sending
subobjects on P to their cylinders, this time tensoring by one row
on the left.

Impose rectangle laws and compatibility with gates (automorphisms of P).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ} {T : AR n}

structure Cylinder (P : T.C) (R S : AR n) where
  left : Hom R S
  right : (X : R.C) → Sb (T.gen P) → Sb (S.gen (left.row X))
  rightWin : (v : I) → (X : R.C) →
    ∀ {a b}, Sb (T.win v P a b) → Sb (S.win v (left.row X) a b)
  gate : IsoA P P → left.Cell left

namespace Cylinder

variable {P : T.C} {R S B : AR n}

structure Valid (c : Cylinder P R S) : Prop where
  unit : len _ (T.gen P) = 1
  scales : c.left.Scales 1

  right_inf X U V : c.right X (U ⊓ V) = c.right X U ⊓ c.right X V
  rightWin_inf v X {a b} (U V : Sb (T.win v P a b)) :
    c.rightWin v X (U ⊓ V) = c.rightWin v X U ⊓ c.rightWin v X V
  sb_right X U : (len _).sb (c.right X U) = len _ (R.gen X) * (len _).sb U
  sb_rightWin v X {a b} (U : Sb (T.win v P a b)) :
    (len _).sb (c.rightWin v X U) = len _ (R.gen X) * (len _).sb U
  right_naturality {X Y} (f : Mor X Y) U :
    (S.gen.map (c.left.row.map f)).push (c.right X U) ≤ c.right Y U
  rightWin_sp v X U a b :
    c.rightWin v X (T.sp v U a b) = S.sp v (c.right X U) a b
  rightWin_push v X {a b a' b'} (ha : a ≤ a') (hb : b ≤ b') U :
    c.rightWin v X (((T.win v P).ch a b a' b').push U) =
      ((S.win v (c.left.row X)).ch a b a' b').push (c.rightWin v X U)
  rightWin_pull v X {a b a' b'} (ha : a ≤ a') (hb : b ≤ b') U :
    c.rightWin v X (((T.win v P).ch a b a' b').pull U) =
      ((S.win v (c.left.row X)).ch a b a' b').pull (c.rightWin v X U)

  rect {X} (U : Sb (R.gen X)) V :
    (len _).sb (c.left.genSub U ⊓ c.right X V) = (len _).sb U * (len _).sb V
  rect_left v {X} (U : Sb (R.gen X)) {a b} V :
    (len _).sb (c.left.winSub v (R.sp v U a b) ⊓ c.rightWin v X V)
      = (len _).sb U * (len _).sb V
  rect_right v {X a b} (U : Sb (R.win v X a b)) V :
    (len _).sb (c.left.winSub v U ⊓ c.rightWin v X (T.sp v V a b))
      = (len _).sb U * (len _).sb V
  d_rect {X} (U : Sb (R.gen X)) {V} (h : T.d P V = 0) :
    R.d X U * (len _).sb V ≤ S.d _ (c.left.genSub U ⊓ c.right X V)

  gate_refl X : (c.gate (.refl _)).row.app X = aid _
  gate_trans e f X : (c.gate (e.trans f)).row.app X =
    (c.gate e).row.app X ≫ₐ (c.gate f).row.app X
  gate_right e X V :
    (S.gen.map ((c.gate e).row.app X)).push (c.right X V) =
      c.right X ((T.gen.map e.hom).push V)
  gate_rightWin e v X a b V :
    (((S.win v).map ((c.gate e).row.app X)).seg a b).push (c.rightWin v X V) =
      c.rightWin v X ((((T.win v).map e.hom).seg a b).push V)

structure Clocked (c : Cylinder P R S) (t : T.Stationary)
    (r : R.Stationary) (s : S.Stationary) : Prop where
  left : c.left.Clocks r s
  right v X z {a b} (U : Sb (T.win v P a b)) :
    c.rightWin v X ((t.clock v P).move z U) =
      (s.clock v (c.left.row X)).move z (c.rightWin v X U)

/-- Interchange of the two cylinders. -/
def CanSwap (c : Cylinder P R S) (d : Cylinder P S B) : Prop :=
  ∃ s : (c.left.seq d.left).Cell (c.left.seq d.left),
    s.IsIso ∧
    (∀ X U, (B.gen.map (s.row.app X)).push (d.left.genSub (c.right X U))
      = d.right (c.left.row X) U) ∧
    (∀ X e, d.left.row.map ((c.gate e).row.app X) ≫ₐ s.row.app X =
      s.row.app X ≫ₐ (d.gate e).row.app (c.left.row X))

end Cylinder

end OAI.NumberTheory.Langlands.AR
