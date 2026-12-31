module

public import OAI.NumberTheory.Langlands.DG.Cell.Problem.Engine
public import OAI.NumberTheory.Langlands.DG.Cell.Triangular
public import OAI.NumberTheory.Langlands.DG.Cell.Saddle

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


namespace Triangular

open Diag

variable {C : DGCat} {D : DGCat} {x y : Diag K C} {w z : Diag K D}

variable (P : Chain (HomC x y) (HomC w z))

/-- Fill hypothesis on nonvertex cells. -/
def Steps (F : Tests x y w z) (m : ℤ) : Prop :=
  ∀ ⦃t i j⦄ ⦃a : K.edge i j⦄, Deg t a → K.eps a = 0 → a ≠ 0 → (F i j).Fill (m+t)

variable {P} {F : Tests x y w z}

/-- Local feasibility given a global cycle in the cone. -/
theorem feasible (h : Triangular P F) {m} (k : Steps F m)
    (r : Raw x y) (s : Raw w z) (hr : Deg (m+1) r) (hs : Deg m s)
    (dr : deriv x y r = 0) (ds : deriv w z s = act P r) :
    Feasible ⊤ ⊤ m (m-1) (fun i j => saddle (F i j)) r s := by
  intro i j t a ha
  refine Solvable.pair ?_ rfl
  by_cases e : a = 0
  · rw [e,map_zero,map_zero]
    exact solvable_zero
  refine Obstruction.solve ?_ (k ha.deg ha.eps e)
  refine ⟨?_,hs.val ha.deg,?_,?_⟩
  · rw [show 1+(m+t)=m+1+t by omega]
    exact hr.val ha.deg
  · rw [← ha.derived hr (both₁ r s),dr,map_zero,LinearMap.zero_apply]
  · rw [← ha.derived hs (both₂ r s),ds,h.ready ha hr (both₁ r s)]


theorem problem (h : Triangular P F) {m} (k : Steps F m)
    (r : Raw x y) (s : Raw w z) (hr : Deg (m+1) r) (hs : Deg m s)
    (dr : deriv x y r = 0) (ds : deriv w z s = act P r)
    (o : Raw x y) (l : Raw w z)
    (pt : ∀ i, (C.hom _ _).d (val o (K.point i)) = val r (K.point i) ∧
      F i i (val o (K.point i)) + (D.hom _ _).d (val l (K.point i)) = val s (K.point i)) :
    Problem (.points K) ⊤ ⊤ m (m-1) o l
      (fun p _ => deriv x y p - r) (fun p q => act P p + deriv w z q - s)
      (fun i j => saddle (F i j)) := by
  constructor
  · intro _ _ _ _ hp hq
    refine ⟨hp.derived.sub (.const hr), ?_⟩
    have t := hq.derived
    rw [sub_add_cancel] at t ⊢
    exact ((h.cont hp).add t).sub (.const hs)
  · intro p q hp hq _ _ _ ha
    cases ha with
    | point =>
      rename_i i
      change val (deriv x y p - r) (K.point i) = 0 ∧
        val (act P p + deriv w z q - s) (K.point i) = 0
      rw [map_sub,map_sub,map_add,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.add_apply,h.point,deriv_point hp.deg,deriv_point hq.deg,hp.pt,hq.pt,
        (pt i).1,(pt i).2,sub_self,sub_self]
      exact ⟨rfl,rfl⟩

  · intro p q hp hq
    have t := deriv_deg hq.deg
    rw [sub_add_cancel] at t
    refine h.feasible k _ _ ((deriv_deg hp.deg).sub hr)
      (((act_deg P hp.deg).add t).sub hs) ?_ ?_
    · rw [map_sub,deriv_deriv,dr,sub_zero]
    · rw [map_sub,map_add,deriv_deriv,ds,map_sub,act_deriv,add_zero]
  · intro p q u v _ _ du dv _ nu nv i j t a H
    rw [← LinearMap.sub_apply,← map_sub,sub_sub_sub_cancel_right,map_sub (deriv x y),
        sub_sub_cancel, H.derived du nu,
        ← LinearMap.sub_apply,← map_sub,sub_sub_sub_cancel_right,map_sub (act P),map_sub (deriv w z),
        ← add_sub_add_comm (act P p), sub_sub_cancel,map_add,LinearMap.add_apply,
        H.derived dv nv,h.ready H du nu,saddle_mk]


theorem solve (h : Triangular P F) {m} (k : Steps F m)
    (r : HomC x y) (s : HomC w z) (hobs : Obstruction P m r s)
    (pt : ∀ i, Solvable (F i i) ⊤ ⊤ m (eval r (K.point i)) (eval s (K.point i))) :
    Solvable P ⊤ ⊤ m r s := by
  choose o l t using pt
  have do_ := K.vertexCo_deg _ _ _ (fun i => (t i).1)
  have dl := K.vertexCo_deg _ _ _ (fun i => (t i).2.1)
  obtain ⟨p,q,hp,hq,rp,sq⟩ :=
    (h.problem k (co r) (co s) (deg_co_iff.mpr (by rw [add_comm]; exact hobs.h₁))
      (deg_co_iff.mpr hobs.h₂)
      (by rw [deriv_co,hobs.d₁,map_zero]) (by rw [deriv_co,hobs.d₂,act_co])
      _ _ (fun i => by rw [vertexCo_pt,vertexCo_pt]; exact (t i).2.2.2.2)).solve do_ dl
  obtain ⟨p,rfl⟩ := (co (f := x) (g := y)).surjective p
  obtain ⟨q,rfl⟩ := (co (f := w) (g := z)).surjective q
  rw [deriv_co,sub_eq_zero] at rp
  rw [act_co,deriv_co,← map_add,sub_eq_zero] at sq
  exact ⟨p,q,deg_co_iff.mp hp.deg,deg_co_iff.mp hq.deg,trivial,trivial,
         co.injective rp, co.injective sq⟩

end Triangular

end Cell
end OAI.NumberTheory.Langlands.DG
