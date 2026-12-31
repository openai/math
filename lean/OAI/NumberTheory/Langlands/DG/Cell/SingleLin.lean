module

public import OAI.NumberTheory.Langlands.DG.Cell.DHom
public import OAI.NumberTheory.Langlands.DG.Cell.Single
public import OAI.NumberTheory.Langlands.DG.Quasi
public import OAI.NumberTheory.Langlands.DG.DGVertex

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Diag

variable {C : DGCat} {x y : Diag K C}

theorem solve_deriv {m} (f : Raw x y)
    (hf : Deg (m+1) f) (df : deriv x y f = 0)
    (v : ∀ i, C.hom (x.ob i) (y.ob i)) (hv : ∀ i, Deg m (v i))
    (pt : ∀ i, (C.hom _ _).d (v i) = val f (K.point i))
    (local_fill : ∀ {p : Raw x y}, Deg m p → (∀ i, val p (K.point i) = v i) →
      ∀ ⦃t i j⦄ ⦃a : K.edge i j⦄, Deg t a → K.eps a = 0 → a ≠ 0 →
        let b := val (deriv x y p - f) a
        Deg (m+1+t) b → (C.hom _ _).d b = 0 →
          ∃ u, Deg (m+t) u ∧ (C.hom _ _).d u = b) :
    ∃ p : Raw x y, Deg m p ∧ (∀ i, val p (K.point i) = v i) ∧ deriv x y p = f := by
  refine Exists.elim (single (B := .points K) (fun p => deriv x y p - f)
    (K.vertexCo_deg _ _ _ hv) (fun h => h.derived.sub (.const hf)) ?_ ?_ ?_) (fun p ⟨hp,e⟩ =>
      ⟨p,hp.deg,fun i => (hp.pt i).trans (K.vertexCo_pt ..),sub_eq_zero.mp e⟩)
  · intro p hp _ _ _ ha
    cases ha
    rename_i i
    change val (deriv x y p - f) _ = _
    rw [map_sub,LinearMap.sub_apply,deriv_point hp.deg,hp.pt,vertexCo_pt,pt,sub_self]

  · intro p hp _ np i j t a H
    by_cases e : a = 0
    · rw [e,map_zero]
      exact ⟨0,.zero ..,map_zero _⟩
    have d := (deriv_deg hp.deg).sub hf
    refine local_fill hp.deg (fun i => (hp.pt i).trans (K.vertexCo_pt ..))
      H.deg H.eps e (d.val H.deg) ?_
    rw [← H.derived d np,map_sub,deriv_deriv,df,sub_zero,map_zero,LinearMap.zero_apply]
  · intro p u _ du _ nu _ _ _ _ H
    rw [← LinearMap.sub_apply,← map_sub,sub_sub_sub_cancel_right,map_sub (deriv x y),
      sub_sub_cancel,H.derived du nu]

theorem local_orth {m} (f : (K ⤇ C).hom x y)
    (hf : Deg m f) (df : ((K ⤇ C).hom x y).d f = 0)
    (pt : ∀ i, ∃ v, Deg (m-1) v ∧ (C.hom _ _).d v = eval f (K.point i))
    (orth : ∀ ⦃t i j⦄ ⦃a : K.edge i j⦄, Deg t a → K.eps a = 0 → a ≠ 0 →
      Subsingleton ((C.hom (x.ob i) (y.ob j)).H (m+t))) :
    ∃ p, Deg (m-1) p ∧ ((K ⤇ C).hom x y).d p = f := by
  choose v dv pv using pt
  obtain ⟨p,dp,_,e⟩ := solve_deriv (co f) (m := m-1)
    (by rwa [sub_add_cancel,deg_co_iff])
    (by rw [deriv_co,df,map_zero]) v dv pv (by
      intro _ _ _ t _ _ _ ha ea nz b db dz

      rw [sub_add_cancel] at db
      rw [show m-1+t=m+t-1 by omega]
      exact (Ch.subsingleton_iff _ _).mp (orth ha ea nz) _ db dz)
  obtain ⟨p,rfl⟩ := (co (f := x) (g := y)).surjective p
  rw [deriv_co] at e
  exact ⟨p,deg_co_iff.mp dp,co.injective e⟩

theorem orth {m} (pt : ∀ i, Subsingleton ((C.hom (x.ob i) (y.ob i)).H m))
    (orth : ∀ ⦃t i j⦄ ⦃a : K.edge i j⦄, Deg t a → K.eps a = 0 → a ≠ 0 →
      Subsingleton ((C.hom (x.ob i) (y.ob j)).H (m+t))) :
    Subsingleton (((K ⤇ C).hom x y).H m) := by
  rw [Ch.subsingleton_iff]
  intro f hf df
  refine local_orth f hf df (fun i => ?_) orth
  apply (Ch.subsingleton_iff _ _).mp (pt i) _ ((vert C i).map.deg hf)
  rw [vert_map,← eval_d_point,df,map_zero,LinearMap.zero_apply]

theorem orthogonal (x y : Diag K C)
    (h : ∀ i j n, Subsingleton ((C.hom (x.ob i) (y.ob j)).H n)) (n) :
    Subsingleton (((K ⤇ C).hom x y).H n) :=
  orth (fun _ => h _ _ _) (fun _ _ _ _ _ _ _ => h _ _ _)

end Cell
end OAI.NumberTheory.Langlands.DG
