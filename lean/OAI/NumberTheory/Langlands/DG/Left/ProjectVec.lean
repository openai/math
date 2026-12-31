module

public import OAI.NumberTheory.Langlands.DG.Left.Project
public import OAI.NumberTheory.Langlands.DG.Vec.GProds
public import OAI.NumberTheory.Langlands.DG.DGCat.YonedaRep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

open DGCat

variable {C : DGCat.{0}} {i j : C.Obj}

/-- Naturality with a Koszul sign. -/
theorem y_eval_graded {m n : ℤ} {R : Enh C vec} (p : (C ⇉ vec).Ext (C.y.obj i.op) R m)
    (f : C.Ext i j n) :
    appH (p.atE j) (add_comm m n) f =
      sign (m*n) • appH (R.extMap f) (show n+m=n+m by rfl)
        (appH (p.atE i) (add_zero m) (C.yId i)) := by
  have h := Obj.ext_nat p f (add_comm m n)
  apply_fun (fun z => appH z (add_zero (n+m)) (C.yId i)) at h
  rw [appH_comp _ _ (add_zero n), y_id_action, appH_smul, appH_comp _ _ (add_zero m)] at h
  exact h

def signEquiv (Y : vec.Obj) (m n : ℤ) : Y.H (n+m) ≃ Y.H (n+m) where
  toFun y := sign (m*n) • y
  invFun y := sign (m*n) • y
  left_inv _ := by dsimp only; rw [smul_smul, sign_sq, one_smul]
  right_inv _ := by dsimp only; rw [smul_smul, sign_sq, one_smul]

theorem projects_vec {I : Type} {n : I → ℤ} {b : ∀ a, C.Ext i j (n a)}
    (s : Spans b) : Projects vec b := by
  intro R Y v h
  apply gprods
  intro m
  rw [← ((C.y_rep i).graded R m).of_comp_iff]
  let e := Equiv.piCongrRight (fun a => signEquiv Y m (n a))
  rw [← e.bijective.of_comp_iff']
  have c : Function.Bijective (fun p : (C ⇉ vec).Ext (C.y.obj i.op) R m =>
      (p.atE j).post v) := h.extMap _ _
  convert (s Y m).comp c using 1
  funext p a
  change sign (m*n a) • appH ((R.extMap (b a)).post v) _
    (appH (p.atE i) (add_zero m) (C.yId i)) =
      appH ((p.atE j).post v) (add_comm m (n a)) (b a)
  rw [appH_post,appH_post,y_eval_graded,map_smul]

end Left
end OAI.NumberTheory.Langlands.DG
