module

public import OAI.NumberTheory.Langlands.DG.DGCat.BarCell
public import OAI.NumberTheory.Langlands.DG.Shape.Recursion

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

variable {C : DGCat.{0}}

/-- Recursion on words in the bar. -/
structure WordRec (C : DGCat.{0}) where
  W : C.Obj → C.Obj → Gr
  start : ∀ X, W X X
  step : ∀ X Y Z, C.hom Y Z →ₗ[ℚ] W X Y →ₗ[ℚ] W X Z

namespace WordRec

variable (R : WordRec C) {X Y Z : C.Obj}

def base : C.bar.edge X Y →ₗ[ℚ] R.W X Y := by
  classical
  exact if h : X = Y then C.bar.eps.smulRight (h ▸ R.start X) else 0

def alg : C.bar.Recursion R.W where
  base _ _ := R.base
  step X Y Z := R.step X Y Z ∘ₗ C.eta.on
  point _ _ := by rw [LinearMap.comp_apply, C.eta.on_point, map_zero]

def fold : C.bar.edge X Y →ₗ[ℚ] R.W X Y := R.alg.solve X Y

theorem fold_point (X) : R.fold (C.bar.point X) = R.start X := by
  have e := R.alg.solution X X (C.bar.point X)
  rw [C.bar.delta_point, Shape.Recursion.act_join, R.alg.point, LinearMap.zero_apply,
    add_zero] at e
  refine e.trans ?_
  change R.base (C.bar.point X) = _
  rw [base, dite_eq_left rfl, LinearMap.smulRight_apply, C.bar.eps_point, one_smul]

theorem act (a : C.bar.edge Y Z) (b : C.bar.edge X Y) :
    R.alg.act R.alg.solve X Z (C.bar.join a b) =
      R.step X Y Z (C.eta.on a) (R.fold b) :=
  R.alg.act_join ..

theorem fold_cons (f : C.hom Y Z) (a : C.bar.edge X Y) :
    R.fold (C.cons f a) = R.step X Y Z f (R.fold a) := by
  refine (R.alg.solution X Z (C.cons f a)).trans ?_
  have hb : R.alg.base X Z (C.cons f a) = 0 := by
    change R.base _ = _
    unfold base
    split <;> simp [C.eps_cons]
  rw [hb, C.delta_cons, zero_add, map_add, R.act, C.eta.on_point, map_zero,
    LinearMap.zero_apply, zero_add]
  have e := C.bar.eval_delta_left (R.alg.act R.alg.solve X Z ∘ₗ C.consDuo f) (by
    intro W x y hx
    rw [LinearMap.comp_apply, C.consDuo_join, R.act, C.eta_cons _ _ hx, map_zero]
    rfl) a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, C.consDuo_join, R.act, C.cons_point,
    C.eta_single] at e
  exact e

end WordRec
end DGCat
end OAI.NumberTheory.Langlands.DG
