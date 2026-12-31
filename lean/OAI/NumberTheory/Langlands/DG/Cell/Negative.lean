module

public import OAI.NumberTheory.Langlands.DG.Cell.SingleLin
public import OAI.NumberTheory.Langlands.DG.Cell.Arrow
public import OAI.NumberTheory.Langlands.DG.Shape.NegArrow
public import OAI.NumberTheory.Langlands.DG.AtV

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {C : DGCat} {x y : Diag K C}
  (neg : K.Negative)
  (h : ∀ i j n, n < 0 → Subsingleton ((C.hom (x.ob i) (y.ob j)).H n))

include neg h

theorem noNeg (m) (hm : m < 0) : Subsingleton (((K ⤇ C).hom x y).H m) :=
  orth (fun _ => h _ _ _ hm) (fun _ _ _ _ ha e nz => h _ _ _ (add_neg hm (neg ha e nz)))

theorem atV_injective (f g : x ⟶ y) (e : ∀ i, atV f i = atV g i) : f = g := by
  obtain ⟨f,rfl⟩ := (K ⤇ C).π_surjective f
  obtain ⟨g,rfl⟩ := (K ⤇ C).π_surjective g
  rw [DGCat.π_eq_iff]
  refine local_orth _ (m := 0) (f-g).property.1 (f-g).property.2 ?_ ?_
  · intro i
    have a := e i
    rw [atV_π,atV_π,C.π_eq_iff] at a
    rw [map_sub,LinearMap.sub_apply]
    exact a
  · intro _ _ _ _ ha e nz
    exact h _ _ _ (by rw [zero_add];exact neg ha e nz)

omit neg h in
theorem arrow_deriv_boundary {p : Raw x y} (hp : Deg 0 p)
    (v : ∀ i, C.Z (x.ob i) (y.ob i)) (pt : ∀ i, val p (K.point i) = (v i).1)
    {i j} {a : K.edge i j} (ha : K.Arrow a)
    (e : x.arm ha ≫ C.π (v j) = C.π (v i) ≫ y.arm ha) :

    ∃ u, Deg (-1) u ∧ (C.hom _ _).d u = val (deriv x y p) a := by
  unfold DGCat.Obj.arm at e
  rw [← C.π_zcomp,← C.π_zcomp] at e
  obtain ⟨t,ht,dt⟩ := C.π_eq_iff.mp e.symm
  refine ⟨val p a + t, (hp.val ha.deg).add ht, ?_⟩
  rw [map_add,dt,deriv_eq hp,arrow_twist ha x.deg x.point y.point hp,pt,pt]
  rfl

theorem atV_lift (u : ∀ i, x.ob i ⟶ y.ob i)
    (e : ∀ {i j} {a : K.edge i j} (ha : K.Arrow a), x.arm ha ≫ u j = u i ≫ y.arm ha) :
    ∃ f : x ⟶ y, ∀ i, atV f i = u i := by
  choose v hv using fun i => C.π_surjective (u i)
  obtain ⟨p,hp,pt,dp⟩ := solve_deriv (x := x) (y := y) 0 (.zero ..) (map_zero _)
    (fun i => (v i).1) (fun i => (v i).2.1)
    (fun i => by rw [map_zero,LinearMap.zero_apply]; exact (v i).2.2) (by
      intro p dp pt t _ _ a da ea nz b db dz
      have := neg da ea nz
      by_cases ht : t = -1
      · subst t
        unfold b
        rw [sub_zero]
        exact arrow_deriv_boundary dp v pt (neg.arrow da) (by rw [hv,hv]; exact e _)
      · obtain ⟨r,hr,dr⟩ := (Ch.subsingleton_iff _ _).mp
          (h _ _ (0+1+t) (by omega)) b db dz

        exact ⟨r,by rwa [show 0+t=0+1+t-1 by omega],dr⟩)
  obtain ⟨p,rfl⟩ := (co (f := x) (g := y)).surjective p
  rw [deriv_co, ← map_zero (co (f := x) (g := y))] at dp
  refine ⟨(K ⤇ C).π ⟨p,deg_co_iff.mp hp,co.injective dp⟩, fun i => ?_⟩
  rw [atV_π,← hv]
  exact congrArg C.π (Subtype.ext (pt i))

end Cell
end OAI.NumberTheory.Langlands.DG
