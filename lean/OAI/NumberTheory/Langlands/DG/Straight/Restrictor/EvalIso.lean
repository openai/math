module

public import OAI.NumberTheory.Langlands.DG.Straight.Restrictor.Evaluate
public import OAI.NumberTheory.Langlands.DG.DGCat.YonedaRep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Straight

open DGCat Diag Shape Vec

variable {C : DGCat.{0}}


namespace Restrictor

open _root_.CategoryTheory

variable (R : Restrictor C.y)

def readZ (X : Enh C vec) : (C ⇉ vec).Z (R.t.out.obj X) X :=
  ⟨R.read X, R.read_deg X,R.read_d X⟩

theorem read_iso (X : Enh C vec) : IsIso ((C ⇉ vec).π (R.readZ X)) := by
  apply isIso_of_atV
  intro i
  apply Vec.isIso
  intro m
  let e : ((R.t.out.obj X).ob i).H m → (X.ob i).H m :=
    fun f : (C ⇉ vec).Ext (C.y.obj (i : C.Obj).op) X m =>
      appH (f.atE i) (add_zero m) (C.yId i)
  have b : Function.Bijective e := (C.y_rep i).graded X m
  convert! b using 1
  funext p
  obtain ⟨p,rfl⟩ := hsur _ _ p
  change (X.ob i).π m _ = (X.ob i).π m _
  apply congrArg ((X.ob i).π m)
  apply Subtype.ext
  change act (eval (R.read X) (C.bar.point i)) p.1 = _
  rw [R.read_eval _ p.2.1, Gr.signs_apply _ (C.bar.deg_point i),mul_zero,sign_zero,one_smul]
  rfl


theorem transport {K : Shape} {D : DGCat} (T : Strict D D)
    (e : ∀ X, D.Z (T.obj X) X)
    (n : ∀ {X Y} (p : D.hom X Y), D.comp (e Y).1 (T.map p) = D.comp p (e X).1)
    (h : ∀ X, IsIso (D.π (e X)))
    (X : Diag K D) : Nonempty ((T.post K).obj X ≅ X) := by
  let z : (K ⤇ D).Z ((T.post K).obj X) X :=
    strict _ _ (fun i => e (X.ob i)) (by
      intro i j a
      rw [Strict.post_on]
      exact n _)
  have : IsIso ((K ⤇ D).π z) := by
    apply isIso_of_atV
    intro i
    dsimp only [z]
    rw [atV_π,vert_strict]
    exact h _
  exact ⟨asIso ((K ⤇ D).π z)⟩

theorem post_iso {K : Shape} (X : Diag K (C ⇉ vec)) :
    Nonempty ((R.t.out.post K).obj X ≅ X) :=
  transport _ R.readZ (fun p => R.read_nat p) R.read_iso X

end Restrictor

end Straight
end OAI.NumberTheory.Langlands.DG
