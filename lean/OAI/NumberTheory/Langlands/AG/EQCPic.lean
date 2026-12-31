module

public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.AG.QC.Line.FramePow

/-!
# Equivariant Picard group

Following `LinePic`.
-/

@[expose] public section
open CategoryTheory
open scoped TensorProduct

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}

variable {Z : Space k} {I : GD Z}

namespace EQC

def tensorLid (M : EQC G) : (unit G).tensor M ≅ M :=
  mkIso (QC.tensorLid M.val) (fun h v => by
    induction v using QC.tensor_induction with
    | zero => simp
    | add _ _ a b => simp [a,b]
    | tmul s m => exact ((M.act h).map_smul s m).symm)

def tensorRid (M : EQC G) : M.tensor (unit G) ≅ M :=
  mkIso (QC.tensorRid M.val) (fun h v => by
    induction v using QC.tensor_induction with
    | zero => simp
    | add _ _ a b => simp [a,b]
    | tmul m s => exact ((M.act h).map_smul s m).symm)

def tensorComm (M N : EQC G) : M.tensor N ≅ N.tensor M :=
  mkIso (QC.tensorComm M.val N.val) (fun h v => by
    induction v using QC.tensor_induction with
    | zero => simp
    | add _ _ a b => simp [a,b]
    | tmul => rfl)

def tensorAssoc (M N P : EQC G) :
    (M.tensor N).tensor P ≅ M.tensor (N.tensor P) :=
  mkIso (QC.tensorAssoc M.val N.val P.val) (fun h v => by
    induction v using QC.tensor_induction₃ with
    | zero => simp
    | add _ _ a b => simp [a,b]
    | tmul => rfl)

end EQC
open EQC

def ELine.evalIso (L : ELine G) : (L.dual.mul L).sheaf ≅ unit G :=
  mkIso L.val.evalIso (fun h v => by
    induction v using QC.tensor_induction with
    | zero => simp
    | add _ _ a b => simp [-QC.Line.evalIso_hom,a,b]
    | tmul t x => exact happ_act L.bund (unit G) h t x)

def ELine.dualAux (L M : ELine G) (e : L.sheaf ≅ M.sheaf) :
    L.dual.sheaf ≅ M.dual.sheaf :=
  (tensorRid L.dual.sheaf).symm ≪≫
  tensorIso (.refl _) (M.evalIso.symm ≪≫ tensorComm _ _ ≪≫ tensorIso e.symm (.refl _)) ≪≫
  (tensorAssoc _ _ _).symm ≪≫ tensorIso L.evalIso (.refl _) ≪≫ tensorLid _

/-- Isomorphism of lines as a setoid. -/
def EPic.setoid (G : GD X) : Setoid (ELine G) where
  r L M := Nonempty (L.sheaf ≅ M.sheaf)
  iseqv := {
    refl := fun _ => ⟨Iso.refl _⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨e'⟩ => ⟨e ≪≫ e'⟩
  }

/-- Equivariant Picard group. -/
def EPic (G : GD X) := Quotient (EPic.setoid G)

/-- Class in the equivariant Picard group. -/
def ELine.cls (L : ELine G) : EPic G :=
  Quotient.mk _ L

namespace ELine

lemma cls_eq {L M : ELine G} (e : L.sheaf ≅ M.sheaf) : L.cls = M.cls :=
  Quotient.sound ⟨e⟩

lemma cls_eq_iff (L M : ELine G) :
    L.cls = M.cls ↔ Nonempty (L.sheaf ≅ M.sheaf) :=
  ⟨Quotient.exact, fun ⟨e⟩ => cls_eq e⟩

end ELine

namespace EPic

@[elab_as_elim, induction_eliminator, cases_eliminator]
lemma inductionOn {motive : EPic G → Prop} (x : EPic G) (cls : ∀ L : ELine G, motive L.cls) :
    motive x :=
  Quotient.inductionOn x cls

/-- Define a function on the equivariant Picard group. -/
def lift {α : Sort*} (f : ELine G → α)
    (h : ∀ (L M : ELine G), (L.sheaf ≅ M.sheaf) → f L = f M) : EPic G → α :=
  Quotient.lift f (fun L M ⟨e⟩ => h L M e)

@[simp] lemma lift_cls {α : Sort*} (f : ELine G → α)
    (h : ∀ (L M : ELine G), (L.sheaf ≅ M.sheaf) → f L = f M)
    (L : ELine G) : lift f h L.cls = f L := rfl

instance : Zero (EPic G) := ⟨(ELine.one G).cls⟩

instance : Add (EPic G) :=
  ⟨Quotient.map₂ ELine.mul (fun _ _ ⟨e⟩ _ _ ⟨e'⟩ => ⟨tensorIso e e'⟩)⟩

lemma cls_dual_congr (L M : ELine G) (e : L.sheaf ≅ M.sheaf) :
    L.dual.cls = M.dual.cls :=
  ELine.cls_eq (ELine.dualAux L M e)

instance : Neg (EPic G) :=
  ⟨lift (fun L => L.dual.cls) cls_dual_congr⟩

lemma neg_cls_add (L : ELine G) : -L.cls + L.cls = 0 :=
  ELine.cls_eq L.evalIso

instance : AddCommGroup (EPic G) where
  add_assoc x y z := by
    induction x; induction y; induction z
    exact ELine.cls_eq (tensorAssoc _ _ _)
  zero_add x := by
    induction x
    exact ELine.cls_eq (tensorLid _)
  add_zero x := by
    induction x
    exact ELine.cls_eq (tensorRid _)
  neg_add_cancel x := inductionOn x neg_cls_add
  add_comm x y := by
    induction x; induction y
    exact ELine.cls_eq (tensorComm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

end EPic

namespace ELine

@[simp] lemma cls_one : (one G).cls = 0 := rfl
@[simp] lemma cls_mul (L M : ELine G) : (L.mul M).cls = L.cls + M.cls := rfl
@[simp] lemma cls_dual (L : ELine G) : L.dual.cls = -L.cls := rfl

lemma cls_eq_zero_iff (L : ELine G) :
    L.cls = 0 ↔ Nonempty (L.sheaf ≅ unit G) :=
  cls_eq_iff L (one G)

@[simp] lemma cls_pow (L : ELine G) (n : ℤ) :
    (L.pow n).cls = n • L.cls := by
  induction n using QC.Line.powRec with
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

end ELine

namespace EPic

/-- Pullback. -/
def pull {u : X ⟶ Y} (f : GD.Map G H u) : EPic H →+ EPic G where
  toFun := lift (fun L => (L.pull f).cls)
    (fun _ _ e => ELine.cls_eq ((EQC.pull f).mapIso e))
  map_zero' := rfl
  map_add' x y := by
    induction x; induction y
    rfl

@[simp] lemma pull_cls {u : X ⟶ Y} (f : GD.Map G H u) (L : ELine H) :
    pull f L.cls = (L.pull f).cls := rfl

@[simp] lemma pull_id (x : EPic G) : pull (GD.refl G) x = x := by
  induction x
  rfl

lemma pull_comp {u : X ⟶ Y} (f : GD.Map G H u) {v : Y ⟶ Z} (g : GD.Map H I v) (x : EPic I) :
    pull (f.trans g) x = pull f (pull g x) := by
  induction x
  rfl

/-- Class of a module having rank one. -/
def of (M : EQC G) (h : M.val.IsLine) : EPic G :=
  (⟨M, h⟩ : ELine G).cls

@[simp] lemma of_sheaf (L : ELine G) : of L.sheaf L.isLine = L.cls := rfl

lemma of_eq_iff {M N : EQC G} (h : M.val.IsLine) (g : N.val.IsLine) :
    of M h = of N g ↔ Nonempty (M ≅ N) :=
  ELine.cls_eq_iff _ _

lemma of_tensor {M N : EQC G} (h : M.val.IsLine) (g : N.val.IsLine) :
    of (M.tensor N) (h.tensor g) = of M h + of N g := rfl

lemma pull_of {u : X ⟶ Y} (f : GD.Map G H u) (M : EQC H) (h : M.val.IsLine) :
    pull f (of M h) = of ((EQC.pull f).obj M) (h.pull u) := rfl

/-- Forget equivariance -/
def forget (G : GD X) : EPic G →+ Pic X where
  toFun := lift (fun L => L.val.cls)
    (fun _ _ e => QC.Line.cls_eq ((EQC.forget G).mapIso e))
  map_zero' := rfl
  map_add' x y := by induction x; induction y; rfl

@[simp] lemma forget_cls (L : ELine G) : forget G L.cls = L.val.cls := rfl

lemma forget_pull {u : X ⟶ Y} (f : GD.Map G H u) (x : EPic H) :
    forget G (pull f x) = Pic.pull u (forget H x) := by induction x; rfl

/-- Representative. -/
def rep (x : EPic G) : ELine G := Quotient.out x

@[simp] lemma cls_rep (x : EPic G) : x.rep.cls = x :=
  Quotient.out_eq x

end EPic
end OAI.NumberTheory.Langlands.AG
