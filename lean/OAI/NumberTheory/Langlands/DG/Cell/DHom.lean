module

public import OAI.NumberTheory.Langlands.DG.Cell.Twisted
public import OAI.NumberTheory.Langlands.DG.Diag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Diag

variable {C : DGCat} {D : DGCat} {x y : Diag K C} {w z : Diag K D}

abbrev Raw (x y : Diag K C) := K.Co C x.ob y.ob

-- Need explicit endpoints to infer from Raw when p implicit?

def deriv (x y : Diag K C) : Module.End ℚ (Raw x y) :=
  co.toLinearMap ∘ₗ ((K ⤇ C).hom x y).d ∘ₗ co.symm.toLinearMap

theorem deriv_co (p : (K ⤇ C).hom x y) :
    deriv x y (co p) = co (((K ⤇ C).hom _ _).d p) := by
  change co (((K ⤇ C).hom x y).d (co.symm (co p))) = _
  rw [LinearEquiv.symm_apply_apply]

variable {p : Raw x y} {n : ℤ}

theorem deriv_eq (hp : Deg n p) : deriv x y p = twist x.tau y.tau n p := by
  obtain ⟨p,rfl⟩ := (co (f := x) (g := y)).surjective p
  exact (deriv_co p).trans (co_d (deg_co_iff.mp hp))

theorem deriv_deg (hp : Deg n p) : Deg (n+1) (deriv x y p) := by
  rw [deriv_eq hp]
  exact deg_twist x.deg y.deg hp

theorem deriv_deriv (p : Raw x y) : deriv x y (deriv x y p) = 0 := by
  obtain ⟨p,rfl⟩ := (co (f := x) (g := y)).surjective p
  rw [deriv_co,deriv_co,Ch.dd,map_zero]


theorem Arrives.derived {ps} (h : Arrives n ps p) :
    Arrives (n+1) (fun k => deriv x y (ps k)) (deriv x y p) := by
  rw [deriv_eq h.deg, show (fun k => deriv x y (ps k)) = _ from
    funext (fun k => deriv_eq (h.term k))]
  exact Arrives.twisted (.const x.deg) (.const y.deg) h

theorem Ready.derived {S : Zone K} {i j} {a : K.edge i j} {t}
    (H : Ready S t a) (hp : Deg n p) (np : Null S p) :
    val (deriv x y p) a = (C.hom _ _).d (val p a) := by
  rw [deriv_eq hp]
  exact H.twisted x.deg x.point y.point hp np

theorem deriv_point (hp : Deg n p) (i) :
    val (deriv x y p) (K.point i) = (C.hom _ _).d (val p (K.point i)) := by
  rw [deriv_eq hp]
  exact twist_point x.point y.point hp i

end Cell
end OAI.NumberTheory.Langlands.DG
