module

public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Window
import OAI.NumberTheory.BSD.Cat.Xfer

/-!
# Pulling Syn cuts back through conditioning

If A is a cell on d and U a Syn cut on x, there is a Syn cut
`A.bind U` on d⊗x: evaluate U on the conditioned model and pull back
into the interval between the cylinders A.lo and A.hi.

This commutes with taking cylinders (up to the associator).
It also allows us to compose two cells: the conditioning is
the composition, up to iso. In witness language we get a window
from two windows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer.Cell

open ShaFiniteness ShaFiniteness.AddSeed ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {S : AddSeed} [S.Tensor] [S.Sized] {C : Stage}
  {d x y z x' y' : S.Obj} {M L : S.Model C}
  (A : Cell d)

def bind (U : Syn x) : Syn (d ⊗ₚ x) where
  eval M := ((A.window M).q x).pull (U.eval (A.grade M))
  rel _ := by xfer

def bindRel (R : RelSyn x y) : RelSyn (d ⊗ₚ x) (d ⊗ₚ y) where
  eval M := (((A.window M).q x).prod ((A.window M).q y)).pull (R.eval (A.grade M))
  rel _ := by xfer

theorem Window.eval_bind {A : Cell d} (w : A.Window M L) (U : Syn x) :
    (A.bind U).eval M = (w.q x).pull (U.eval L) := by
  obtain ⟨e,h⟩ := (A.window M).exists_iso w
  rw [← U.naturalIso e, ← (h x).cut_pull, Obj.Iso.cut_refl]
  rfl

theorem Window.eval_bindRel {A : Cell d} (w : A.Window M L) (R : RelSyn x y) :
    (A.bindRel R).eval M = ((w.q x).prod (w.q y)).pull (R.eval L) := by
  obtain ⟨e,h⟩ := (A.window M).exists_iso w
  rw [← R.naturalIso e, ← ((h x).prod (h y)).cut_pull, Obj.Iso.prod_refl, Obj.Iso.cut_refl]
  rfl

theorem bind_mono : Monotone (A.bind (x := x)) := by
  intro U V h _ M
  exact ((A.window M).q x).pull_mono (h _)

theorem bindRel_mono : Monotone (A.bindRel (x := x) (y := y)) := by
  intro R T h _ M
  exact (((A.window M).q x).prod ((A.window M).q y)).pull_mono (h _)

@[simp] theorem bind_bot : A.bind (⊥ : Syn x) = A.lo.cyl x :=
  Syn.ext fun M => (A.window M).bot x

@[simp] theorem bind_top : A.bind (⊤ : Syn x) = A.hi.cyl x :=
  Syn.ext fun M => (A.window M).top x

theorem bind_prod (U : Syn x) (V : Syn y) :
    A.bindRel (U.prod V) = (A.bind U).prod (A.bind V) :=
  RelSyn.ext fun M => ((A.window M).q x).prod_pull_prod ((A.window M).q y)
    (U.eval _) (V.eval _)

theorem bind_move (U : Syn x) (e : x ≅ₚ x') :
    A.bind (Syn.move e U) = Syn.move ((AddSeed.Iso.refl d).tens e) (A.bind U) :=
  Syn.ext fun M => (((A.window M).sqIso e).cut_pull (U.eval _)).symm

theorem bindRel_move (R : RelSyn x y) (e : x ≅ₚ x') (f : y ≅ₚ y') :
    A.bindRel (RelSyn.move e f R) = RelSyn.move ((AddSeed.Iso.refl d).tens e)
      ((AddSeed.Iso.refl d).tens f) (A.bindRel R) :=
  RelSyn.ext fun M =>
    ((((A.window M).sqIso e).prod ((A.window M).sqIso f)).cut_pull (R.eval _)).symm

/-- A cylinder of a bound cut is a bound cylinder. -/
theorem cyl_bind (U : Syn x) (z : S.Obj) :
    (A.bind U).cyl z =
    Syn.move (S.associator d x z).symm (A.bind (U.cyl z)) := by
  apply Syn.ext
  intro C M
  let w := A.window M
  rw [Syn.eval_cyl, (w.shift z).eval_bind, Window.shift_q, Subquot.trans_pull,
    Subquot.iso_pull, Syn.eval_move, Model.mapIso_symm]
  rfl

theorem cyl_bindRel (R : RelSyn x y) (z : S.Obj) :
    (A.bindRel R).cyl z =
    RelSyn.move (S.associator d x z).symm (S.associator d y z).symm
      (A.bindRel (R.cyl z)) := by
  apply RelSyn.ext
  intro C M
  let w := A.window M
  rw [RelSyn.eval_cyl, (w.shift z).eval_bindRel, Window.shift_q, Window.shift_q,
    Subquot.trans_prod, Subquot.iso_prod, Subquot.trans_pull,
    Subquot.iso_pull, RelSyn.eval_move, Model.mapIso_symm, Model.mapIso_symm, Obj.Iso.prod_symm]
  rfl

theorem whole_bind (U : Syn x) :
    (whole d).bind U = Syn.move (S.braid x d) (U.cyl d) := by
  apply Syn.ext
  intro C M
  rw [(wholeWindow M d).eval_bind, wholeWindow_q, Subquot.refl_pull]
  exact (U.naturalIso (rearBraid M d)).symm

/-! ## Composing cells -/

def thenCell (B : Cell x) : Cell (d ⊗ₚ x) :=
  ⟨A.bind B.lo, A.bind B.hi, A.bind_mono B.le⟩

@[simp] theorem then_lo (B : Cell x) : (A.thenCell B).lo = A.bind B.lo := rfl
@[simp] theorem then_hi (B : Cell x) : (A.thenCell B).hi = A.bind B.hi := rfl

namespace Window

variable {A} {B : Cell x} {N : S.Model C} (w : A.Window M L) (v : B.Window L N)

/-- Conditioning composes, in window form. -/
def trans : (A.thenCell B).Window M N where
  q y := (Subquot.iso (M.mapIso (S.associator d x y))).trans
    ((w.q (x ⊗ₚ y)).trans (v.q y))
  bot y := by
    rw [Subquot.trans_pull, Subquot.iso_pull, Subquot.trans_pull, v.bot,
      ← w.eval_bind, then_lo, cyl_bind, Syn.eval_move, Model.mapIso_symm]
  top y := by
    rw [Subquot.trans_pull, Subquot.iso_pull, Subquot.trans_pull, v.top,
      ← w.eval_bind, then_hi, cyl_bind, Syn.eval_move, Model.mapIso_symm]
  sq f := (Subquot.sq_iso ((frontAssoc M d x).naturality f)).vcomp
    ((w.sq (S.id x ⊗ₘₚ f)).vcomp (v.sq f))

theorem trans_q (y) :
    (w.trans v).q y = (Subquot.iso (M.mapIso (S.associator d x y))).trans
      ((w.q (x ⊗ₚ y)).trans (v.q y)) := rfl

include w in
theorem then_mass : (A.thenCell B).mass M = B.mass L := by
  rw [← (w.trans (B.window L)).vol_unit, (B.window L).vol_unit]

end Window

end OAI.NumberTheory.BSD.Transfer.Cell
