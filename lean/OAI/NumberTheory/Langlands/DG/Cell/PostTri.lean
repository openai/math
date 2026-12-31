module

public import OAI.NumberTheory.Langlands.DG.Cell.Triangular
public import OAI.NumberTheory.Langlands.DG.Restrict

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Diag
variable {A : DGCat} {C : DGCat} {D : DGCat}
  {x y : Diag K C} {w z : Diag K D} {b c : Diag K A}

variable (G : Strict A C)

abbrev postP (G : Strict A C) (b c : Diag K A) := @(G.post K).map b c

theorem post_any (p : Raw b c) {i j} (a : K.edge i j) :
    val (act (postP G b c) p) a = G.map (val p a) := by
  obtain ⟨p,rfl⟩ := (co (f := b) (g := c)).surjective p
  rw [act_co,← eval_eq,G.eval_post]; rfl

theorem triangular_map (b c : Diag K A) :
    Triangular (postP G b c) (fun _ _ => G.map) where
  cont h := ⟨act_deg _ h.deg,fun i => act_deg _ (h.term i),
    fun a => (h.atEdge a).mono fun _ e => by rw [post_any,post_any,e]⟩
  point p _ := post_any G p _
  ready _ _ _ := post_any ..

theorem act_comp (P : Chain (HomC x y) (HomC w z)) (Q : Chain (HomC b c) (HomC x y))
    (p : Raw b c) :
    act (P.comp Q) p = act P (act Q p) := by
  obtain ⟨p,rfl⟩ := (co (f := b) (g := c)).surjective p
  rw [act_co,act_co,act_co]; rfl


theorem Triangular.comp_post
    {P : Chain (HomC ((G.post K).obj b) ((G.post K).obj c)) (HomC w z)}
    {F : Tests ((G.post K).obj b) ((G.post K).obj c) w z}
    (h : Triangular P F) :
    Triangular (P.comp (postP G b c)) (fun i j => (F i j).comp G.map) where
  cont {p _ _} hp := by
    rw [show (fun i => act (P.comp (postP G b c)) (p i)) = _ from
      funext (fun i => act_comp _ _ (p i)),act_comp]
    exact h.cont ((triangular_map G b c).cont hp)
  point p i := by rw [act_comp,h.point,post_any]; rfl
  ready H hp np := by
    rw [act_comp,h.ready H (act_deg _ hp),post_any]
    · rfl
    · intro _ _ _ ha
      rw [post_any,np ha,map_zero]

end Cell
end OAI.NumberTheory.Langlands.DG
