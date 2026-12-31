module

public import OAI.NumberTheory.Langlands.DG.Cell.DHom

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Diag

variable {C : DGCat} {D : DGCat} {x y : Diag K C} {w z : Diag K D}

abbrev HomC (x y : Diag K C) := (K ⤇ C).hom x y

abbrev Tests (x y : Diag K C) (w z : Diag K D) :=
  ∀ i j, Chain (C.hom (x.ob i) (y.ob j)) (D.hom (w.ob i) (z.ob j))

variable (P : Chain (HomC x y) (HomC w z))

def act : Raw x y →ₗ[ℚ] Raw w z :=
  co.toLinearMap ∘ₗ P.val ∘ₗ co.symm.toLinearMap

theorem act_co (p : HomC x y) : act P (co p) = co (P p) := by
  change co (P (co.symm (co p))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem act_deriv (p : Raw x y) : act P (deriv x y p) = deriv w z (act P p) := by
  obtain ⟨p,rfl⟩ := (co (f := x) (g := y)).surjective p
  rw [deriv_co,act_co,act_co,deriv_co,P.d]

theorem act_deg {p : Raw x y} {n} (hp : Deg n p) : Deg n (act P p) := by
  obtain ⟨p,rfl⟩ := (co (f := x) (g := y)).surjective p
  rw [act_co,deg_co_iff]
  exact P.deg (deg_co_iff.mp hp)

/-- Triangular with local test maps. -/
structure Triangular (F : Tests x y w z) : Prop where
  cont {p p' n} : Arrives n p p' → Arrives n (fun i => act P (p i)) (act P p')
  point (p) (i) : val (act P p) (K.point i) = F i i (val p (K.point i))

  ready {p n S t i j} {a : K.edge i j} : Ready S t a → Deg n p → Null S p →
    val (act P p) a = F i j (val p a)

variable {P} {F : Tests x y w z}

theorem Triangular.eval_point (h : Triangular P F) (p : HomC x y) (i) :
    eval (P p) (K.point i) = F i i (eval p (K.point i)) := by
  change val (co (P p)) _ = _
  rw [← act_co,h.point]; rfl

end Cell
end OAI.NumberTheory.Langlands.DG
