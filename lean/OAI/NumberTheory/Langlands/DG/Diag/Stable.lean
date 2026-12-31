module

public import OAI.NumberTheory.Langlands.DG.Diag.Mark
public import OAI.NumberTheory.Langlands.DG.Diag.Shift
public import OAI.NumberTheory.Langlands.DG.Tri

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Diag

open Shape

variable {K : Shape} {D : DGCat}

private theorem extCone {X Y} {f : D.Z X Y} (c c' : D.Cone f)
    (ho : c.obj = c'.obj) (hi : c.i.1 ≍ c'.i.1)
    (hp : c.p ≍ c'.p) (hj : c.j ≍ c'.j) (hq : c.q ≍ c'.q) : c = c' := by
  obtain ⟨_,⟨_,_⟩,_⟩ := c
  obtain ⟨_,⟨_,_⟩,_⟩ := c'
  cases ho; cases hi; cases hp; cases hj; cases hq
  rfl

theorem cone' {x y : Diag K D} (F : (K ⤇ D).Z x y)
    (c : ∀ k, D.Cone (atPt F k)) :
    ∃ l : (K ⤇ D).Cone F, l.obj.ob = (fun i => (c i).obj) ∧
      ∀ k, (vert D k).cone l = c k :=
  ⟨coneLift F c,rfl, fun k => extCone _ _ rfl
    (heq_of_eq (K.vertexCo_pt D y.ob (fun k => (c k).obj) (fun k => (c k).i.2.1) k))
    (heq_of_eq (K.vertexCo_pt D _ _ (fun k => (c k).p_deg) k))
    (heq_of_eq (K.vertexCo_pt D _ _ (fun k => (c k).j_deg) k))
    (heq_of_eq (K.vertexCo_pt D _ _ (fun k => (c k).q_deg) k))⟩

theorem stable_diag (K : Shape) (D : DGCat) [Stable D] : Stable (K ⤇ D) where
  zero := by
    obtain ⟨X,h⟩ := Stable.zero (C := D)
    let x : Diag K D := {
      obj _ := X
      tau := 0
      deg := Deg.zero ..
      eqn := by rw [map_zero,map_zero,add_zero]
      point _ := by rw [map_zero]; rfl
      mark a _ := ⟨D.zid X, by rw [map_zero]; exact h, by rw [D.π_zid]; infer_instance⟩ }
    refine ⟨x,co.injective ?_⟩
    rw [map_zero,co_id]
    exact vertical_unit.ext .zero (fun i => by rw [map_zero,unit_pt]; exact h)
  cone f := ⟨coneLift f (fun _ => D.cone _)⟩
  shift x n := ⟨D.shiftPost x n⟩

end Diag
end OAI.NumberTheory.Langlands.DG
