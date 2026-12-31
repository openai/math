module

public import OAI.NumberTheory.Langlands.DG.Data
public import OAI.NumberTheory.Langlands.DG.Cell.Read
public import OAI.NumberTheory.Langlands.DG.Cell.Arrow
public import OAI.NumberTheory.Langlands.DG.Shape.NegArrow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}

open CategoryTheory Diag

variable {C : DGCat} {D : DGCat}

theorem neg_red (h : K.Negative) {x y : K.Obj → C.Obj}
    {p : K.Co C x y} (r : Reduced p)
    {i j n} {a : K.edge i j} (d : Deg n a) (hn : 0 ≤ n) :
    val p a = 0 := by
  have he {b : K.edge i j} (db : Deg n b) (eb : K.eps b = 0) : b = 0 :=
    by_contra fun ne => (h db eb ne).not_ge hn
  by_cases e : K.eps a = 0
  · rw [he d e,map_zero]
  have : i = j := by_contra (fun ne => e (K.eps_off ne _))
  subst j
  have : n = 0 := by_contra (fun ne => e (K.eps_deg ne d))
  subst n
  have eq : a = K.eps a • K.point i :=
    sub_eq_zero.mp (he (d.sub ((K.deg_point i).smul _)) (by simp))
  rw [eq,map_smul,r _,smul_zero]

abbrev target (g : Diag K C) (f : C.Obj ⥤ D.Obj) : K.Obj → D.Obj :=
  fun i => f.obj (g.ob i)

structure Paint (g : Diag K C) (f : C.Obj ⥤ D.Obj)
    (p : K.Co D (target g f) (target g f)) : Prop where
  deg : Deg 1 p
  red : Reduced p
  arrow {i j} {a : K.edge i j} (ha : K.Arrow a) :
    ∃ z : D.Z (target g f i) (target g f j), val p a = z.1 ∧ D.π z = f.map (g.arm ha)

namespace Paint

variable {g : Diag K C} {f : C.Obj ⥤ D.Obj} {p : K.Co D (target g f) (target g f)}
  (h : K.Negative) (hp : Paint g f p)
include h hp

theorem read_val {i j} {a : K.edge i j} (d : Deg (-1) a) :
    readH D (val p a) = f.map (readH C (val g.tau a)) := by
  obtain ⟨z,e,u⟩ := hp.arrow (h.arrow d)
  rw [e,read_z,u]
  exact congrArg f.map (read_z C (g.armZ (h.arrow d))).symm

variable [f.Additive]

theorem read_pair {i j k} {a : K.edge j k} {b : K.edge i j}
    {m n} (da : Deg m a) (db : Deg n b) (t : m+n = -2) :
    readH D (D.comp (val p a) (val p b)) = f.map
      (readH C (C.comp (val g.tau a) (val g.tau b))) := by
  by_cases u : 0 ≤ m
  · rw [neg_red h hp.red da u, neg_red h g.point da u]
    simp
  by_cases v : 0 ≤ n
  · rw [neg_red h hp.red db v, neg_red h g.point db v]
    simp
  have : m = -1 := by omega
  have : n = -1 := by omega
  subst m n
  obtain ⟨x,ex,hx⟩ := hp.arrow (h.arrow da)
  obtain ⟨y,ey,hy⟩ := hp.arrow (h.arrow db)
  rw [ex,ey,read_comp,hx,hy,← f.map_comp]
  exact congrArg f.map (read_comp C (g.armZ (h.arrow da)) (g.armZ (h.arrow db))).symm


theorem read_cross {i j} (z : K.duo i j) {m} (d : Deg m z) (t : m = -2) :
    readH D (cross 1 p p i j z) = f.map (readH C (cross 1 g.tau g.tau i j z)) := by
  induction d using Gr.duo_deg_induction with
  | zero => rw [map_zero,map_zero,map_zero,map_zero,f.map_zero]
  | add _ _ _ _ _ a b =>
    rw [map_add,map_add,a t,b t,map_add,map_add,f.map_add]
  | join _ _ _ da _ _ db =>
    rw [cross_join,cross_join,Gr.signs_apply _ da]
    exact hp.read_pair h (da.smul _) db t

theorem read_curve {i j} {a : K.edge i j} (d : Deg (-2) a) :
    readH D (val (curve p) a) = 0 := by
  suffices readH D (val (curve p) a) = f.map (readH C (val (curve g.tau) a)) by
    rw [this,curve,g.eqn,map_zero,LinearMap.zero_apply,map_zero,f.map_zero]
  rw [curve,curve,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      val_d hp.deg,val_d g.deg,val_conv _ hp.deg,val_conv _ g.deg,
      sign_one,neg_smul,neg_smul,one_smul,one_smul,sub_neg_eq_add,sub_neg_eq_add,
      map_add,map_add,map_add,map_add, read_d D (hp.deg.val d),read_d C (g.deg.val d),
      zero_add,zero_add,f.map_add,hp.read_val h d.d,hp.read_cross h _ (K.delta.deg d) rfl]

end Paint

end Cell
end OAI.NumberTheory.Langlands.DG
