module

public import OAI.NumberTheory.Langlands.DG.Cell.Curve
public import OAI.NumberTheory.Langlands.DG.Restrict

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {D : DGCat} {x : K.Obj → C.Obj} {w z : K.Obj → D.Obj}

/-- Dependence of one end of a transformation on the unknown MC cochain. -/
structure Side (x : K.Obj → C.Obj) (w : K.Obj → D.Obj) where
  app : K.Co C x x → K.Co D w w
  slope (i j) : C.hom (x i) (x j) →ₗ[ℚ] D.hom (w i) (w j)
  deg {p} : Deg 1 p → Deg 1 (app p)
  red {p} : Reduced p → Reduced (app p)
  sub (p u) {i j} (a : K.edge i j) :
    val (app p - app (p-u)) a = slope i j (val u a)
  cv (p) {i j} (a : K.edge i j) :
    val (curve (app p)) a = slope i j (val (curve p) a)

def Side.fixed (x : K.Obj → C.Obj) (g : Diag K D) : Side x g.ob where
  app _ := g.tau
  slope _ _ := 0
  deg _ := g.deg
  red _ := g.point
  sub _ _ {_ _} _ := by rw [sub_self,map_zero]; rfl
  cv _ {_ _} _ := by rw [curve,g.eqn,map_zero]; rfl

def Side.id (x : K.Obj → C.Obj) : Side x x where
  app p := p
  slope _ _ := .id
  deg h := h
  red h := h
  sub _ _ {_ _} _ := by rw [sub_sub_cancel]; rfl
  cv _ {_ _} _ := rfl

/- Interaction with (raw) postcomposition. -/
variable (F : Strict C D)
abbrev push (x : K.Obj → C.Obj) : K.Obj → D.Obj := reassign K.rid F x


variable {L : Shape} (r : L.RawHom K)

theorem both_d {y} (p : K.Co C x y) :
    coBoth r F ((K.Co C x y).d p) = (L.Co D _ _).d (coBoth r F p) :=
  ((bothMap r F).d p).symm

theorem both_curve (p : K.Co C x x) : curve (coBoth r F p) = coBoth r F (curve p) := by
  rw [curve,curve,map_add,both_d,both_conv]

theorem both_twist {y} (p : K.Co C x x) (q : K.Co C y y) (n) (l : K.Co C x y) :
    coBoth r F (twist p q n l) = twist (coBoth r F p) (coBoth r F q) n (coBoth r F l) := by
  rw [twist,map_sub,map_add,map_smul,both_d,both_conv,both_conv]
  rfl

def Side.map (x : K.Obj → C.Obj) : Side x (push F x) where
  app p := coBoth K.rid F p
  slope _ _ := F.map.val
  deg h := (bothMap K.rid F).deg h
  red h i := by rw [val_both,K.rid.map_point,h _,map_zero]
  sub _ _ {_ _} _ := by rw [← map_sub, sub_sub_cancel,val_both]; rfl
  cv _ {_ _} _ := by rw [both_curve,val_both]; rfl

theorem Side.cont (f : Side x w) {ps p} (h : Arrives 1 ps p) :
    Arrives 1 (fun k => f.app (ps k)) (f.app p) := by
  refine ⟨f.deg h.deg,fun _ => f.deg (h.term _),fun a => ?_⟩
  refine (h.atEdge a).mono ?_

  intro k e
  have s := f.sub (ps k) (ps k - p) a
  rw [sub_sub_cancel,map_sub,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,
      e,sub_self,map_zero,sub_eq_zero] at s
  exact s

end Cell
end OAI.NumberTheory.Langlands.DG
