module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Glob
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ComplexDR
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Trunc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalSub

/-!
# The F subtheories of global smooth forms on complex manifolds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace Scene

variable {X : Type} [TopologicalSpace X] (C : Scene X)
    {p : ℤ} {a : C.dR}

theorem dRF_le_tail (p) : C.dRF p ≤ C.dR.tail p :=
  fun _ h => C.dRBi.high_total (C.mem_dRF'.mp h)

theorem holo_of_dRF (h : a ∈ C.dRF p) (da : C.dR.Deg p a)
    (ca : C.dR.Cycle a) (x) : C.Holo a.val x := by
  have r : C.Right 0 a.val :=
    (C.bi.both_inter (C.mem_dRF.mp h) (C.rightTint.high_of_nonpos le_rfl _)
      (by rw [add_zero]; exact C.dR_deg.mp da)).right
  rw [C.holo_iff_d_right,C.dR_cycle.mp ca]
  exact ⟨C.dR_good ..,.of_forall r.apply,.of_forall fun _ => Tint.deg_zero ..⟩

end Scene

namespace Glob

variable {p : ℤ}

/-- Smooth `F`: left degree at least p. -/
@[instance_reducible] def F (p : ℤ) : (Glob.pre SceneCat.forget).Sub where
  obj X := X.scene.dRF p
  pull_mem {X} {Y} u := X.scene.dRF_pull Y.scene u.hol

theorem F_obj (X p) : (F p).obj X = X.scene.dRF p := rfl

instance (p) : (F p).Linear ℂ where
  obj X := inferInstanceAs ((X.scene.dRF p).Linear ℂ)

theorem F_anti : Antitone F :=
  fun _ _ h X => X.scene.dRF_anti h

theorem F_top (h : p ≤ 0) : F p = ⊤ :=
  Theory.Sub.ext fun X => X.scene.dRF_top h

theorem F_cup (p q) :
    (cup.pre SceneCat.forget).Respects (F p) (F q) (F (p+q)) :=
  fun X _ ha _ hb => X.scene.dRF_mul ha hb

end Glob

section

variable (D : Dia SceneCat) (p : ℤ)

theorem Glob.F.eval_le_tail' (j) (h : ∀ i, j ≤ p + D.deg i) :
    (F p).eval D ≤ (D.eval (Glob.pre SceneCat.forget)).tail j := by
  intro x hx n hn
  apply Dia.eval_ext
  intro i
  rw [Dia.get_part,map_zero]
  exact (D.X i).scene.dRF_le_tail p ((F p).get_mem hx i)
    _ (sub_lt_iff_lt_add.mpr (lt_of_lt_of_le hn (h i)))

theorem Glob.F.eval_le_tail (h : ∀ i, 0 ≤ D.deg i) :
    (F p).eval D ≤ (D.eval (Glob.pre SceneCat.forget)).tail p :=
  eval_le_tail' D p p fun i => le_add_of_nonneg_right (h i)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
