module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.More
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WireData

/-!
# The cap tuned to a band

Physical cap at which the scalar rectangle section has root width
the length of a desired band. After subtracting the marker it has
width zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open P2

variable (X : Ribbon) (v : Place ℚ) (k l : ℝ)

/-- Cap for identifying a scalar pane band with rectangle sections. -/
def frameCap : Wide.Pole (Place ℚ) :=
  Finsupp.single v (-k) + Finsupp.single v.spare (max l k - X.width X.star.root)

@[simp] lemma frameCap_apply : X.frameCap v k l v = -k := by
  simp [frameCap, Finsupp.single_eq_of_ne v.spare_ne.symm]

lemma frameCap_low :
    X.frameCap v k l - Finsupp.single v (max (l-k) 0) =
      X.frameCap v (max l k) l := by
  unfold frameCap
  rw [add_sub_right_comm, ← Finsupp.single_sub, sup_left_idem]
  rw [← sub_self k, ← sup_sub]
  congr 2
  abel

lemma frameRoot_eq :
    X.frameRoot v k l = X.base X.star.root + Pole.uniform (X.frameCap v k l) := by
  rw [frameRoot,frameCap,Pole.uniform_add,Pole.uniform_single,Pole.uniform_single,
    ← add_assoc, ← sub_self k, ← sup_sub, sub_add_cancel]

variable {X} {C : Context}

lemma Valid.frameCap (hx : X.Valid C) (he : X.leaves = ∅) (hs : X.coeff = 1)
    (v k l) :
    (X.wireData C).cellE (X.frameCap v k l) = C.plainCell (X.frameRect C v k l) := by
  refine TCell.ext ?_ ?_ ?_
  · change X.word = 1
    simp [word, hs]
  · change X.cuts = 0
    simp [cuts, he]
  · let a := Pole.uniform (X.frameCap v k l)
    change LegTwist.rectangle X.base + LegTwist.unary X.star.root a =
        (LegTwist.rectangle (X.frameRect C v k l) : TT ℝ)
    refine LegTwist.ext (Twist.ext (funext fun i => ?_) (add_zero _)) (add_zero _)
    by_cases e : i = X.star.root
    · simp [e, Twist.unary, frameRoot_eq, a]
    · simp [Twist.unary, e, hx.frameRect_ne _ _ _ e]

lemma More.frameCap {D : C.R.Rect} {Y} (h : More C X D Y) (v k l) :
    Y.frameCap v k l = X.frameCap v k l := by
  rw [Ribbon.frameCap,Ribbon.frameCap,h.width_root]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
