module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pre

/-!
# Moving panels along a bundle iso
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

variable {R : Arith} {A B : R.Bundle} (e : IsoA A.obj B.obj)

theorem undo (x : Panel A) :
    (x.pre (B := B) e.inv).pre e.hom = x := by
  rw [← pre_seq, e.hom_inv, pre_aid]

noncomputable def move : Panel A ≃o Panel B where
  toFun x := x.pre e.inv
  invFun y := y.pre e.hom
  left_inv := undo e
  right_inv := undo e.symm
  map_rel_iff' {x y} := ⟨fun h => by rw [← undo e x, ← undo e y]; exact pre_mono _ h,
    fun h => pre_mono _ h⟩

@[simp] theorem move_symm : move e.symm = (move e).symm := rfl

-- Not simp: usually want to stay with `move`.
theorem move_apply (x : A.Panel) : move e x = x.pre e.inv := rfl

theorem sb_move (x : A.Panel) : (move e x).sb = e.hom.push x.sb :=
  (e.push_eq_pull x.sb).symm

@[simp] theorem gap_move (x y : A.Panel) : gap (move e x) (move e y) = gap x y := by
  apply le_antisymm
  · exact gap_pre_le ..
  have k (x' y' : B.Panel) : gap ((move e).symm x') ((move e).symm y') ≤ gap x' y' :=
    gap_pre_le ..
  simpa using k (move e x) (move e y)

@[simp] theorem colen_move (x : A.Panel) : (move e x).colen = x.colen := by
  rw [colen_eq, colen_eq, ← map_top (move e), gap_move]

theorem continuous_move : Continuous (move e) := continuous_pre _

theorem move_curtain (c : R.Curtain) : move e (c.panel A) = c.panel B :=
  le_antisymm ((move e).le_symm_apply.mp (c.le_pre e.hom)) (c.le_pre e.inv)

theorem Bound.move {x : A.Panel} (hx : x.Bound) : (Panel.move e x).Bound := hx.pre _

variable [IsDense R] [FormComplete R] {x : A.Panel}

theorem move_widen (hx : x.Bound) (X : A.Cut) :
    move e (x.widen X) = (move e x).widen ((A.map B e.hom).push X) := by
  rw [← A.mapIso_hom]
  apply le_antisymm
  · apply (move e).le_symm_apply.mp
    have h := (hx.move e).widen_pre e.hom ((A.mapIso B e).hom.push X)
    rw [← A.mapIso_hom, (A.mapIso B e).hom_monic.pull_push,
      show (move e x).pre e.hom = x from undo e x] at h
    exact h
  · rw [IsoA.push_eq_pull, A.mapIso_inv]
    exact hx.widen_pre e.inv X

theorem cost_move (hx : x.Bound) (X : A.Cut) :
    (move e x).cost ((A.map B e.hom).push X) = x.cost X := by
  rw [(hx.move e).cost_eq le_rfl, hx.cost_eq le_rfl, ← move_widen e hx, gap_move]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
