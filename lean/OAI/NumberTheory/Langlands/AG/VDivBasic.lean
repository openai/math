module

public import OAI.NumberTheory.Langlands.AG.EQCPic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame.FrameMul

/-!
# Equivariant vertical divisor group

Line bundle with trivialization off the zero locus of a given invariant function.
No density assumption needed for the group or pullbacks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory
open scoped TensorProduct

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

/-- Invariant scalar function -/
structure Parameter (G : GD X) where
  val {A} (x : X A) : A
  map {A B} (φ : A ⟶ B) (x : X A) : φ (val x) = val (X.map φ x)
  inv {A} {x y : X A} {a} : G.Edge a x y → val x = val y

/-- Parameter compatibility on the open -/
def Parameter.Away (t : Parameter G) (u : Parameter H) (f : X ⟶ Y) : Prop :=
  ∀ ⦃A⦄ (x : X A), IsUnit (t.val x) → IsUnit (u.val (f.app x))

variable {t : Parameter G} {u : Parameter H} {v : Parameter I}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Parameter.Away.comp (h : t.Away u f) (j : u.Away v g) : t.Away v (f ≫ g) :=
  fun _ _ hx => j _ (h _ hx)

/-- Equivariant line with vertical framing -/
structure VLine (t : Parameter G) where
  line : ELine G
  frame {A} (x : X A) (hx : IsUnit (t.val x)) : line.val.Frame x
  map {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y) (hx hy) :
    line.sheaf.val.map φ h (frame x hx).vec = (frame y hy).vec
  act {A} {x y : X A} {a} (h : G.Edge a x y) (hx hy) :
    line.sheaf.act h (frame x hx).vec = (frame y hy).vec

namespace VLine

def pull (L : VLine u) (a : GD.Map G H f) (h : t.Away u f) : VLine t where
  line := L.line.pull a
  frame x hx := (L.frame _ (h x hx)).pull f
  map φ he hx hy := L.map φ (by rw [← f.naturality,he]) (h _ hx) (h _ hy)
  act he hx hy := L.act (he.push a) (h _ hx) (h _ hy)

def one (t : Parameter G) : VLine t where
  line := .one _
  frame x _ := .one x
  map φ _ _ _ := φ.hom.map_one
  act _ _ _ := rfl

def mul (L M : VLine t) : VLine t where
  line := L.line.mul M.line
  frame x hx := (L.frame x hx).mul (M.frame x hx)
  map φ h hx hy := congrArg₂ (fun v w => v ⊗ₜ w) (L.map φ h hx hy) (M.map φ h hx hy)
  act h hx hy := congrArg₂ (fun v w => v ⊗ₜ w) (L.act h hx hy) (M.act h hx hy)

def dual (L : VLine t) : VLine t where
  line := L.line.dual
  frame x hx := (L.frame x hx).dual
  map {A B x y} φ h hx hy := by
    have e : (L.frame x hx).map φ h = L.frame y hy :=
      QC.Line.Frame.ext _ _ (by rw [QC.Line.Frame.vec_map]; exact L.map φ h hx hy)
    rw [← e, ← QC.Line.Frame.dual_map, QC.Line.Frame.vec_map]
  act {A x y a} h hx hy := by
    apply (L.frame y hy).dual.coeff_injective
    rw [QC.Line.Frame.coeff_vec, QC.Line.Frame.coeff_dual, ← L.act h hx hy]
    exact (EQC.happ_act L.line.bund (EQC.unit G) h _ _).trans
      ((L.frame x hx).dual.coeff_vec)

def Rel (L M : VLine t) :=
  ∃ e : L.line.sheaf ≅ M.line.sheaf, ∀ ⦃A⦄ (x : X A) (hx),
    e.hom.hom.app x (L.frame x hx).vec = (M.frame x hx).vec

def setoid (t : Parameter G) : Setoid (VLine t) where
  r := Rel
  iseqv := {
    refl := fun L => ⟨.refl _, fun _ _ _ => rfl⟩
    symm := fun ⟨e,h⟩ => ⟨e.symm, fun _ x hx => by
      rw [← h]
      exact QC.inv_hom_app ((EQC.forget G).mapIso e) x _⟩
    trans := fun ⟨e,h⟩ ⟨e',h'⟩ =>
      ⟨e ≪≫ e', fun _ x hx => (congrArg (e'.hom.hom.app x) (h x hx)).trans (h' x hx)⟩
  }

end VLine

/-- Equivariant vertical divisor group -/
def VDiv (t : Parameter G) := Quotient (VLine.setoid t)

def VLine.div (L : VLine t) : VDiv t := Quotient.mk _ L

lemma VLine.div_eq_iff (L M : VLine t) : L.div = M.div ↔ Rel L M :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

namespace VDiv

def rep (x : VDiv t) : VLine t := Quotient.out x

@[simp] lemma div_rep (x : VDiv t) : x.rep.div = x := Quotient.out_eq x

@[elab_as_elim, induction_eliminator, cases_eliminator]
lemma inductionOn {motive : VDiv t → Prop} (x : VDiv t) (div : ∀ L, motive (VLine.div L)) :
    motive x :=
  Quotient.inductionOn x div

instance : Zero (VDiv t) := ⟨(VLine.one t).div⟩

instance : Add (VDiv t) :=
  ⟨Quotient.map₂ VLine.mul (fun _ _ ⟨e,h⟩ _ _ ⟨e',h'⟩ =>
    ⟨EQC.tensorIso e e', fun _ x hx => congrArg₂ (fun v w => v ⊗ₜ w) (h x hx) (h' x hx)⟩)⟩

instance : Neg (VDiv t) := ⟨fun x => x.rep.dual.div⟩

lemma dual_add (L : VLine t) : L.dual.div + L.div = 0 :=
  Quotient.sound ⟨L.line.evalIso, fun _ x hx => (L.frame x hx).dual.coeff_vec⟩

instance : AddCommGroup (VDiv t) where
  add_assoc x y z := by
    induction x; induction y; induction z
    exact Quotient.sound ⟨EQC.tensorAssoc _ _ _, fun _ _ _ => rfl⟩
  add_comm x y := by
    induction x; induction y
    exact Quotient.sound ⟨EQC.tensorComm _ _, fun _ _ _ => rfl⟩
  zero_add x := by
    induction x with | div L =>
      exact Quotient.sound ⟨EQC.tensorLid _, fun A y hy => one_smul A (L.frame y hy).vec⟩
  add_zero x := by
    induction x with | div L =>
      exact Quotient.sound ⟨EQC.tensorRid _, fun A y hy => one_smul A (L.frame y hy).vec⟩
  neg_add_cancel x := by
    have h := dual_add x.rep
    rw [div_rep] at h
    exact h
  nsmul := nsmulRec
  zsmul := zsmulRec

def cls : VDiv t →+ EPic G where
  toFun := Quotient.lift (fun L => L.line.cls) (fun _ _ ⟨e,_⟩ => ELine.cls_eq e)
  map_zero' := rfl
  map_add' x y := by induction x; induction y; rfl

def pull (a : GD.Map G H f) (h : t.Away u f) : VDiv u →+ VDiv t where
  toFun := Quotient.map (fun L => L.pull a h) (fun _ _ ⟨e,p⟩ =>
    ⟨(EQC.pull a).mapIso e, fun _ x hx => p _ (h x hx)⟩)
  map_zero' := rfl
  map_add' x y := by induction x; induction y; rfl

@[simp] lemma cls_div (L : VLine t) : cls L.div = L.line.cls := rfl

variable (a : GD.Map G H f) (h : t.Away u f)

@[simp] lemma pull_div (L : VLine u) : pull a h L.div = (L.pull a h).div := rfl

@[simp] lemma pull_id (h) (x : VDiv t) :
    pull (t := t) (GD.refl G) h x = x := by induction x; rfl

lemma pull_comp (b : GD.Map H I g) (i : u.Away v g) (x : VDiv v) :
    pull (a.trans b) (h.comp i) x = pull a h (pull b i x) := by induction x; rfl

lemma cls_pull (x : VDiv u) : cls (pull a h x) = EPic.pull a (cls x) := by induction x; rfl

end VDiv

namespace VLine
@[simp] lemma div_one : (one t).div = 0 := rfl
@[simp] lemma div_mul (L M : VLine t) : (L.mul M).div = L.div + M.div := rfl
@[simp] lemma div_dual (L : VLine t) : L.dual.div = -L.div :=
  eq_neg_of_add_eq_zero_left (VDiv.dual_add L)

end VLine
end OAI.NumberTheory.Langlands.AG
