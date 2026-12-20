module
public import OAI.NumberTheory.EllipticRank.HX.MatrixZ
public import OAI.NumberTheory.EllipticRank.HX.Scalar
public import OAI.NumberTheory.EllipticRank.HX.Matrix

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

open Scale

namespace Hom

variable {D : Scale} (h : D ≤ G) (X : C.Obj)
variable [G.Small I] [G.Small J] [G.Small K] [D.Small I] [D.Small J] [D.Small K]

/-- Integer matrix action on powers. The matrix can come from a coarser scale than
  the ambient one; `actZ_comp` etc. are exact. -/
def actZ (A : D.MatZ I J) : X.pow J ⟶ₕ X.pow I :=
  matrix fun i j => scalar X ((A i j).widen h)

@[legal] theorem legal_actZ : Legal (fun I J h X => @actZ G kx C I J D h X) := by unfold actZ; legal

@[simp] theorem entry_actZ (A : D.MatZ I J) (i j) :
    (actZ h X A).entry i j = scalar X ((A i j).widen h) := entry_matrix ..

@[simp] theorem actZ_zero : actZ h X (0 : D.MatZ I J) = 0 := by
  refine entry_ext fun i j => ?_
  rw [entry_actZ,entry_zero,←scalar_zero X]; rfl

@[simp] theorem actZ_add (A B : D.MatZ I J) :
    actZ h X (A + B) = actZ h X A + actZ h X B := by
  refine entry_ext fun i j => ?_
  rw [entry_actZ,entry_add,entry_actZ,entry_actZ,←scalar_add]; rfl

@[simp] theorem actZ_sub (A B : D.MatZ I J) :
    actZ h X (A - B) = actZ h X A - actZ h X B := by
  refine entry_ext fun i j => ?_
  rw [entry_actZ,entry_sub,entry_actZ,entry_actZ,←scalar_sub,MatZ.sub_entry]; rfl

@[simp] theorem actZ_neg (A : D.MatZ I J) : actZ h X (-A) = -(actZ h X A) := by
  rw [←zero_sub A,actZ_sub,actZ_zero,zero_sub]

@[simp] theorem actZ_comp (A : D.MatZ I J) (B : D.MatZ J K) :
    actZ h X (A.comp B) = (actZ h X A).comp (actZ h X B) := by
  refine entry_ext fun i k => ?_
  rw [entry_actZ,entry_comp,MatZ.comp_entry,scalar_widen_sum]
  refine sum_congr fun j => ?_
  rw [entry_actZ,entry_actZ,←scalar_mul]; rfl

theorem actZ_natural {X Y : C.Obj} (f : X ⟶ₕ Y) (A : D.MatZ I J) :
    (f.pow I).comp (actZ h X A) = (actZ h Y A).comp (f.pow J) := by
  refine entry_ext fun i j => ?_
  rw [entry_pow_comp,entry_comp_pow,entry_actZ,entry_actZ,scalar_natural]

@[simp] theorem eval_actZ_pick_comp (p : I → J) (hp : Legal p) (i : I) :
    (eval _ i).comp (actZ h X (MatZ.pick D p hp)) = eval _ (p i) := by
  refine pi_left_ext fun j => ?_
  rw [comp_assoc]
  change entry _ _ _ = _
  rw [entry_actZ,MatZ.pick_entry]
  classical
  ext
  simp (disch := licit) [eval_single]
  split <;> simp [show Integer.widen h 0 = 0 from rfl,show Integer.widen h 1 = 1 from rfl]

@[simp] theorem eval_actZ_pick (p : I → J) (hp : Legal p) (x : (X.pow J).El s) (i : I) :
    (actZ h X (MatZ.pick D p hp) x).eval i = x.eval (p i) := by
  have e := eval_actZ_pick_comp h X p hp i
  simpa [-eval_actZ_pick_comp] using congrArg (fun a : _ ⟶ₕ X => a x) e

@[simp] theorem actZ_id : actZ h X (MatZ.id D I) = id _ := by ext; simp [MatZ.id]

theorem eval_actZ [s.q.Small J] (A : D.MatZ I J) (x : (X.pow J).El s) (i : I) :
    (actZ h X A x).eval i = ∑ₑ j, scalar X ((A i j).widen h) (x.eval j) := eval_matrix ..

end Hom
end OAI.NumberTheory.RankCircuits.HX
