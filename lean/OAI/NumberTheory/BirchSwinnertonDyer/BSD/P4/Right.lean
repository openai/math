module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpSingle

/-!
# Optional background word on the right

Helpful for using common signatures for standalone insertions and
insertions against arbitrary background.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

namespace WW

variable {L : Type}

@[instance_reducible]
def onRight (x : WW L) : Option (WW L) → WW L
  | none => x
  | some w => x * w

def pairRight (x : WW L) : ∀ bg : Option (WW L), x.ι × (bg.getD 1).ι ≃ (x.onRight bg).ι
  | none => Equiv.prodPUnit _
  | some _ => Equiv.refl _

section
variable (x w : WW L)
@[simp] lemma onRight_none : x.onRight none = x := rfl
@[simp] lemma onRight_some : x.onRight (some w) = x * w := rfl

lemma pairRight_none : x.pairRight none = Equiv.prodPUnit _ := rfl
lemma pairRight_some : x.pairRight (some w) = Equiv.refl _ := rfl

@[simp] lemma pairRight_none_apply (i) : x.pairRight none i = i.1 := rfl
@[simp] lemma pairRight_some_apply (i) : x.pairRight (some w) i = i := rfl
@[simp] lemma symm_pairRight_none_apply (i) : (x.pairRight none).symm i = (i, ()) := rfl
@[simp] lemma symm_pairRight_some_apply (i) : (x.pairRight (some w)).symm i = i := rfl
end

section
variable {R : Type*} [Semiring R]
open scoped Kronecker

def rightMat (x y : WW L) (bg : Option (WW L)) (M : Matrix y.ι x.ι R) :
    Matrix (y.onRight bg).ι (x.onRight bg).ι R :=
  match bg with
  | none => M
  | some w => M ⊗ₖ (1 : Matrix w.ι w.ι R)

variable (x y : WW L) (bg : Option (WW L)) (w : WW L) (M : Matrix y.ι x.ι R)
@[simp] lemma rightMat_none : rightMat x y none M = M := rfl
@[simp] lemma rightMat_some :
    rightMat x y (some w) M = M ⊗ₖ (1 : Matrix w.ι w.ι R) := rfl

@[simp] lemma rightMat_apply (i j) :
    rightMat x y bg M (y.pairRight bg i) (x.pairRight bg j) =
      if i.2 = j.2 then M i.1 j.1 else 0 := by
  cases bg
  · rw [_root_.ite_eq_left (by rfl)]; rfl
  · rw [pairRight_some_apply,pairRight_some_apply]; simp [Matrix.one_apply]

end

end WW

open P2
variable {I : Type} {x y z : Wrd I}

namespace WAtom

@[instance_reducible]
def onRight (a : WAtom x y) :
    ∀ bg : Option (Wrd I), WAtom (x.onRight bg) (y.onRight bg)
  | none => a
  | some w => a.right w

variable (a : WAtom x y) (bg : Option (Wrd I)) (w : Wrd I)
@[simp] lemma onRight_none : a.onRight none = a := rfl
@[simp] lemma onRight_some : a.onRight (some w) = a.right w := rfl
@[simp] lemma key_onRight : (a.onRight bg).key = a.key := by cases bg <;> rfl
@[simp] lemma fee_onRight : (a.onRight bg).fee = a.fee := by cases bg <;> rfl
@[simp] lemma mat_onRight (p) (g) :
    (a.onRight bg).mat p g = WW.rightMat x y bg (a.mat p g) := by cases bg <;> rfl

end WAtom

namespace WOp

@[instance_reducible]
def onRight (f : WOp x y) :
    ∀ bg : Option (Wrd I), WOp (x.onRight bg) (y.onRight bg)
  | none => f
  | some w => f.right w

variable (f : WOp x y) (bg : Option (Wrd I)) (w : Wrd I)
@[simp] lemma onRight_none : f.onRight none = f := rfl
@[simp] lemma onRight_some : f.onRight (some w) = f.right w := rfl
@[simp] lemma keys_onRight : (f.onRight bg).keys = f.keys := by cases bg <;> simp
@[simp] lemma fee_onRight : (f.onRight bg).fee = f.fee := by cases bg <;> simp
@[simp] lemma cost_onRight : (f.onRight bg).cost = f.cost := by cases bg <;> simp
@[simp] lemma cuts_onRight : (f.onRight bg).cuts = f.cuts := by cases bg <;> simp
@[simp] lemma mat_onRight (p) (g) :
    (f.onRight bg).mat p g = WW.rightMat x y bg (f.mat p g) := by cases bg <;> simp

@[simp] lemma onRight_atom (a : WAtom x y) :
    (atom a).onRight bg = atom (a.onRight bg) := by cases bg <;> rfl
@[simp] lemma onRight_id (x : Wrd I) : (id x).onRight bg = id _ := by cases bg <;> rfl
@[simp] lemma onRight_comp (g : WOp y z) :
    (f.comp g).onRight bg = (f.onRight bg).comp (g.onRight bg) := by cases bg <;> rfl

@[simp] lemma single_onRight (k : WKey I) : (f.onRight bg).Single k ↔ f.Single k := by
  cases bg <;> simp

end WOp
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
