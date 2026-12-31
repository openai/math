module

public import OAI.NumberTheory.Langlands.AG.QC.Pow
public import OAI.NumberTheory.Langlands.AG.QC.TensorIso
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.AG.QC.Line.FramePow

/-!
# Picard group

We use additive notation. `L.cls` is the class of a line,
`Pic.of M h` is the class of a QC module with proof of rank one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open QC

variable {k : Type} [CommRing k] {X Y Z : Space k}

/-- Isomorphism of lines as a setoid. -/
def Pic.setoid (X : Space k) : Setoid (Line X) where
  r L M := Nonempty (L.sheaf ≅ M.sheaf)
  iseqv := {
    refl := fun _ => ⟨Iso.refl _⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩
  }

/-- Picard group. -/
def Pic (X : Space k) := Quotient (Pic.setoid X)

/-- Class in the Picard group. -/
def QC.Line.cls (L : Line X) : Pic X :=
  Quotient.mk _ L

namespace QC.Line

lemma cls_eq {L M : Line X} (e : L.sheaf ≅ M.sheaf) : L.cls = M.cls :=
  Quotient.sound ⟨e⟩

lemma cls_eq_iff (L M : Line X) :
    L.cls = M.cls ↔ Nonempty (L.sheaf ≅ M.sheaf) :=
  ⟨Quotient.exact, fun ⟨e⟩ => cls_eq e⟩

end QC.Line

namespace Pic

@[elab_as_elim, induction_eliminator, cases_eliminator]
lemma inductionOn {motive : Pic X → Prop} (x : Pic X) (cls : ∀ L : Line X, motive L.cls) :
    motive x :=
  Quotient.inductionOn x cls

/-- Define a function on the Picard group. -/
def lift {α : Sort*} (f : Line X → α)
    (h : ∀ (L M : Line X), (L.sheaf ≅ M.sheaf) → f L = f M) : Pic X → α :=
  Quotient.lift f (fun L M ⟨e⟩ => h L M e)

@[simp] lemma lift_cls {α : Sort*} (f : Line X → α)
    (h : ∀ (L M : Line X), (L.sheaf ≅ M.sheaf) → f L = f M)
    (L : Line X) : lift f h L.cls = f L := rfl

instance : Zero (Pic X) := ⟨(Line.one X).cls⟩

instance : Add (Pic X) :=
  ⟨Quotient.map₂ Line.mul (fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => ⟨tensorIso e e'⟩)⟩

lemma cls_dual_congr (L M : Line X) (e : L.sheaf ≅ M.sheaf) :
    L.dual.cls = M.dual.cls :=
  Line.cls_eq (dualIso L.bund M.bund e)

instance : Neg (Pic X) :=
  ⟨lift (fun L => L.dual.cls) cls_dual_congr⟩

lemma neg_cls_add (L : Line X) : -L.cls + L.cls = 0 :=
  Line.cls_eq L.evalIso

instance : AddCommGroup (Pic X) where
  add_assoc x y z := by
    induction x; induction y; induction z
    exact Line.cls_eq (tensorAssoc _ _ _)
  zero_add x := by
    induction x
    exact Line.cls_eq (tensorLid _)
  add_zero x := by
    induction x
    exact Line.cls_eq (tensorRid _)
  neg_add_cancel x := inductionOn x neg_cls_add
  add_comm x y := by
    induction x; induction y
    exact Line.cls_eq (tensorComm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

end Pic

namespace QC.Line

@[simp] lemma cls_one : (one X).cls = 0 := rfl
@[simp] lemma cls_mul (L M : Line X) : (L.mul M).cls = L.cls + M.cls := rfl
@[simp] lemma cls_dual (L : Line X) : L.dual.cls = -L.cls := rfl

lemma cls_eq_zero_iff (L : Line X) :
    L.cls = 0 ↔ Nonempty (L.sheaf ≅ unit X) :=
  cls_eq_iff L (one X)

@[simp] lemma cls_pow (L : Line X) (n : ℤ) :
    (L.pow n).cls = n • L.cls := by
  induction n using Line.powRec with
  | zero => simp
  | one => simp
  | neg => simp
  | succ n ih =>
      rw [pow_succ_succ, cls_mul, ih]
      conv_rhs =>
        rw [show (n : ℤ) + 2 = (n + 1) + 1 by omega, add_smul, one_smul]
  | pred n ih =>
      rw [pow_neg_succ_succ, cls_mul, cls_dual, ih]
      conv_rhs =>
        rw [show -((n : ℤ) + 2) = -(n + 1) + -1 by omega, add_smul, neg_one_smul]

end QC.Line

namespace Pic

/-- Pullback. -/
def pull (f : X ⟶ Y) : Pic Y →+ Pic X where
  toFun := lift (fun L => (L.pull f).cls)
    (fun _ _ e => Line.cls_eq ((QC.pull f).mapIso e))
  map_zero' := rfl
  map_add' x y := by
    induction x; induction y
    rfl

@[simp] lemma pull_cls (f : X ⟶ Y) (L : Line Y) :
    pull f L.cls = (L.pull f).cls := rfl

@[simp] lemma pull_id (x : Pic X) : pull (𝟙 X) x = x := by
  induction x
  rfl

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Pic Z) :
    pull (f ≫ g) x = pull f (pull g x) := by
  induction x
  rfl

/-- Class of a module having rank one. -/
def of (M : QC X) (h : M.IsLine) : Pic X :=
  (⟨M, h⟩ : Line X).cls

@[simp] lemma of_sheaf (L : Line X) : of L.sheaf L.isLine = L.cls := rfl

lemma of_eq_iff {M N : QC X} (h : M.IsLine) (g : N.IsLine) :
    of M h = of N g ↔ Nonempty (M ≅ N) :=
  Line.cls_eq_iff _ _

lemma of_tensor {M N : QC X} (h : M.IsLine) (g : N.IsLine) :
    of (M.tensor N) (h.tensor g) = of M h + of N g := rfl

lemma pull_of (f : X ⟶ Y) (M : QC Y) (h : M.IsLine) :
    pull f (of M h) = of ((QC.pull f).obj M) (h.pull f) := rfl

/-- Representative. -/
def rep (x : Pic X) : Line X := Quotient.out x

@[simp] lemma cls_rep (x : Pic X) : x.rep.cls = x :=
  Quotient.out_eq x

end Pic
end OAI.NumberTheory.Langlands.AG
