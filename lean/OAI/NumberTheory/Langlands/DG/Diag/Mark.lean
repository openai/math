module

public import OAI.NumberTheory.Langlands.DG.Assemble
public import OAI.NumberTheory.Langlands.DG.Shape.Vertex
public import OAI.NumberTheory.Langlands.DG.DGCat.Cone.Unstable

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Diag

open CategoryTheory Shape

variable {K : Shape} {D : DGCat} {x y : Diag K D} (F : (K ⤇ D).Z x y)

abbrev atPt (k) : D.Z (x.ob k) (y.ob k) := (vert D k).zmap F

variable (c : ∀ k, D.Cone (atPt F k))

def front : K.Co D (fun k => (c k).obj) (fun k => (c k).obj) :=
  coneTau
    (K.vertexCo D x.ob y.ob _ 0 (fun k => (atPt F k).2.1))
    (K.vertexCo D y.ob (fun k => (c k).obj) _ 0 (fun k => (c k).i.2.1))
    (K.vertexCo D _ _ _ 0 (fun k => (c k).p_deg))
    (K.vertexCo D _ _ _ (-1) (fun k => (c k).j_deg))
    (K.vertexCo D _ _ _ 1 (fun k => (c k).q_deg))
    x.tau y.tau (co F.1)

set_option backward.isDefEq.respectTransparency.types false in
theorem front_point (k) : val (front F c) (K.point k) = 0 := by
  rw [front,coneTau,map_add,LinearMap.add_apply,conv_point,conv_point,
    y.point,map_zero,map_zero,LinearMap.zero_apply,zero_add,
    conv_point,map_sub,LinearMap.sub_apply,conv_point,conv_point,x.point,
    map_zero,sub_zero,map_sub,LinearMap.sub_apply,vertexCo_pt]
  rw [show val (co F.1) (K.point k) = (atPt F k).1 from rfl,vertexCo_pt,sub_self]
  simp

set_option backward.isDefEq.respectTransparency.types false in
theorem front_arrow {k l} {u : K.edge k l} (h : K.Arrow u) :
    val (front F c) u =
      D.comp (D.comp (c l).i.1 (y.on u)) (c k).p +
      D.comp (D.comp (c l).i.1 (-eval F.1 u) + D.comp (c l).j (x.on u)) (c k).q := by
  have eu : K.eps u = 0 := K.eps_deg (by decide) h.deg
  rw [front,coneTau,map_add,LinearMap.add_apply,val_conv_vertex,val_conv_vertex,
    Gr.signs_apply _ h.deg,zero_mul,sign_zero,one_smul,Gr.signs_apply _ h.deg,
    one_mul,sign_neg,sign_one,neg_smul,one_smul,map_neg,map_sub,LinearMap.sub_apply,
    val_vertex_conv,val_vertex_conv,val_vertex_conv,map_sub,LinearMap.sub_apply,
    vertexCo_ker _ _ _ _ _ eu,sub_zero,neg_sub',sub_neg_eq_add,map_neg]
  rfl

theorem front_good : Good (front F c) where
  point := front_point F c
  mark {k l} u m := by
    let h := K.arrow m
    let a := x.armZ h
    let b := y.armZ h
    let r := -eval F.1 u
    have dr : Deg (-1) r := (deg_eval F.2.1 h.deg).neg
    have w : (D.hom _ _).d r =
        D.comp b.1 (atPt F k).1 - D.comp (atPt F l).1 a.1 := by
      have e := eval_d_arrow F.2.1 h
      rw [F.2.2,map_zero,LinearMap.zero_apply,sign_zero,one_smul,one_smul,
        add_sub_assoc] at e
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_right e.symm).symm
    let d := (c k).squareZ (c l) a b r dr w
    refine ⟨d,(front_arrow F c h).symm,?_⟩
    have : IsIso (D.π b) := y.arm_isIso m
    exact (c k).iso_square (c l) d a (asIso (D.π b)) (x.arm_isIso m)
      (arm_naturality ((K ⤇ D).π F) h).symm
      (show D.π (c k).i ≫ D.π d = D.π b ≫ D.π (c l).i from DGCat.Cone.π_outZ ..)
      (DGCat.Cone.squareZ_q ..)

@[instance_reducible]
def coneLift : (K ⤇ D).Cone F :=
  coneFrom F (vertexCone c) (front_good F c)

end Diag
end OAI.NumberTheory.Langlands.DG
