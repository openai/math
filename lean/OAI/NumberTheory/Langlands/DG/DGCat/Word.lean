module

public import OAI.NumberTheory.Langlands.DG.DGCat.Obj.FirstBoundary
public import OAI.NumberTheory.Langlands.DG.DGCat.Cone.Out

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open Shape

variable {C : DGCat.{0}} {D : DGCat} {X Y : C.Obj}

theorem d_two {Z} (g : C.Z Y Z) (f : C.Z X Y) :
    (C.bar.edge _ _).d (C.cons g.1 (C.single f.1)) = C.single (C.comp g.1 f.1) := by
  rw [← C.cons_point,C.d_cons g.2.1,C.cons_point,C.cons_point,C.d_single,g.2.2,f.2.2]
  simp

variable {f : C.Z X Y}

namespace Cone

variable (c : C.Cone f)

/-- Bar word for the cone homotopy. -/
def barJ : C.bar.edge X c.obj :=
  C.single c.j + C.cons c.i.1 (C.single f.1)

theorem deg_barJ : Deg (-2) c.barJ :=
  Deg.add (C.deg_single c.j_deg) (C.cons_deg c.i.2.1 (C.deg_single f.2.1))

theorem d_barJ : (C.bar.edge _ _).d c.barJ = 0 := by
  rw [barJ,map_add,C.d_single,c.d_j,d_two,neg_add_cancel]

theorem d_cons_q : (C.bar.edge _ _).d (C.cons c.q c.barJ) = - C.single (C.id X) := by
  rw [barJ,map_add,map_add,C.d_cons c.q_deg c.i.1,d_two,
    ← C.cons_point c.j,C.d_cons c.q_deg,c.d_q,c.qi,c.qj,C.cons_point,C.d_single,c.d_j]
  simp [C.cons_point]

private theorem order {A} [AddCommMonoid A] (a b c d e : A) :
    (a + b) + (c + (d + e)) = (a + c + d) + (b + e) := by ac_rfl

theorem delta_barJ :
    C.bar.delta c.barJ =
      C.bar.join (C.bar.point _) c.barJ +
      C.bar.join (C.single c.i.1) (C.single f.1) +
      C.bar.join c.barJ (C.bar.point _) := by
  rw [barJ,map_add,(C.prim_single _).delta,C.delta_cons,(C.prim_single _).delta,
    map_add,C.consDuo_join,C.consDuo_join,C.cons_point,map_add,map_add,LinearMap.add_apply]
  exact order ..

end Cone

namespace Obj

variable (F : Enh C D) (c : C.Cone f)

def homJ := F.on c.barJ

theorem deg_homJ : Deg (-1) (homJ F c) := F.deg_on c.deg_barJ

theorem d_homJ :
    (D.hom _ _).d (homJ F c) = D.comp (F.first c.i.1) (F.first f.1) := by
  have e := F.on_d c.barJ
  rw [c.d_barJ,c.delta_barJ,map_add,map_add,cross_join,cross_join,cross_join,
    Gr.signs_apply _ (C.bar.deg_point _),Gr.signs_apply _ (C.deg_single c.i.2.1)] at e
  simp [F.point] at e
  rw [← sub_eq_add_neg] at e
  exact sub_eq_zero.mp e

def homQJ := F.on (C.cons c.q c.barJ)

theorem d_homQJ :
    (D.hom _ _).d (homQJ F c) =
      F.first (C.id X) - D.comp (F.first c.q) (homJ F c) +
      D.comp (F.second c.q c.i.1) (F.first f.1) := by
  have e := F.on_d (C.cons c.q c.barJ)
  rw [c.d_cons_q,C.delta_cons,c.delta_barJ,
    map_add (C.consDuo c.q),map_add (C.consDuo c.q),C.consDuo_join,C.cons_point,
    C.consDuo_join,C.consDuo_join,map_add,map_add,map_add,
    cross_join,cross_join,cross_join,cross_join,
    Gr.signs_apply _ (C.bar.deg_point _),Gr.signs_apply _ (C.deg_single c.q_deg),
    Gr.signs_apply _ (C.cons_deg c.q_deg (C.deg_single c.i.2.1))] at e
  simp [F.point] at e
  change (D.hom _ _).d (homQJ F c) + - F.first (C.id X) +
    (D.comp (F.first c.q) (homJ F c) + - D.comp (F.second c.q c.i.1) (F.first f.1)) = 0 at e
  rw [add_assoc] at e
  rw [eq_neg_of_add_eq_zero_left e]
  abel

end Obj
end DGCat
end OAI.NumberTheory.Langlands.DG
