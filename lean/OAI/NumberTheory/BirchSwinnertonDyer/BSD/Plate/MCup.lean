module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Symmetry

/-!
# Cup and the class action
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory

variable {X Y Z : M.Obj} {S T : QP ℚ} {i j : ℤ}

namespace Dia.Land

open M hiding id of

/-- Respecting coaction over the base. -/
@[expose] def OverM (a : X.Land S) (b : Y.Land S) (f : M X Y) : Prop :=
  f ≫ᵐ b.graph.m = a.graph.m ≫ᵐ (of S) ◁ᵐ f

variable {a : X.Land S} {b : Y.Land S} {c : Z.Land S}
variable {f : M X Y} {u : X.Hom Y i} {x : M (of S) point}

lemma OverM.graph (h : a.OverM b f) :
    f ≫ᵐ b.graph.m = a.graph.m ≫ᵐ (of S) ◁ᵐ f := h

lemma Over.m (hu : a.Over b u) : a.OverM b u.m := by
  simpa [OverM] using congrArg Hom.m hu.graph

lemma OverM.id (a : X.Land S) : a.OverM a (M.id X) := by simp [OverM]

lemma OverM.comp {g : M Y Z} (h : a.OverM b f) (k : b.OverM c g) :
    a.OverM c (f ≫ᵐ g) := by
  rw [OverM,assoc,k.graph,after₂ h.graph,wl_comp]


lemma OverM.pow {f : M X X} (h : a.OverM a f) (n : ℕ) :
    a.OverM a (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .id a
  | succ n ih => rw [pow_succ]; exact ih.comp h

lemma OverM.act_sign (h : a.OverM b f) (hf : f.Par i) (hx : x.Par j) :
    f ≫ᵐ b.act x = sg (i*j) • a.act x ≫ᵐ f := by
  rw [act_eq,act_eq,after₂ h.graph,hf.wl_against hx,comp_zsmul,assoc]

lemma OverM.act_free (h : a.OverM b f) (k : Free f x) :
    f ≫ᵐ b.act x = a.act x ≫ᵐ f := by
  rw [act_eq,act_eq,after₂ h.graph,k.wl_against,assoc]

lemma Over.act_par (h : a.Over b u) (hx : x.Par 0) :
    u.m ≫ᵐ b.act x = a.act x ≫ᵐ u.m :=
  h.m.act_free (hx.free' _)

lemma Over.act {u : X ⟶ᵈ Y} (h : a.Over b u) (x) :
    u.m ≫ᵐ b.act x = a.act x ≫ᵐ u.m :=
  h.m.act_free (u.pure_m.par.free _)

variable (a)

lemma wr_act (Y) (x) :
    (a.wr Y).act x = a.act x ▷ᵐ Y := by
  rw [act_eq,act_eq,graph_wr, Hom.m_post,Hom.m_tensorRight,comp_wr,against_wr,
      assoc]


lemma wl_act (Y) (x) :
    (a.wl Y).act x = Y ◁ᵐ (a.act x) := by
  rw [wl_eq, ← wr_act]
  erw [← (a.over_braid Y).act,braid_cancel]

lemma act_graph (x) :
    a.act x ≫ᵐ a.graph.m = a.graph.m ≫ᵐ x.mult ▷ᵐ X := by
  rw [← a.graph_left.act,wr_act,act_self]

lemma act_cup (x y : M (of S) point) :
    a.act (x.cup y) = a.act x ≫ᵐ a.act y := by
  rw [act_eq,act_eq _ y,after₂ (a.act_graph _),wr_against,mult_comp]

lemma overM_act (d : X.Land T) (x) :
    a.OverM a (d.act x) := by
  rw [OverM, ← (d.over_graph a).act,wl_act]

lemma act_comm (d : X.Land T) {y : M (of T) point}
    (hx : x.Par i) (hy : y.Par j) :
    a.act x ≫ᵐ d.act y = sg (i*j) • d.act y ≫ᵐ a.act x :=
  (d.overM_act ..).act_sign (hx.act _) hy

lemma act_commute (d : X.Land T) (hx : x.Par 0) (y) :
    Commute (a.act x) (d.act y) :=
  (d.overM_act ..).act_free ((hx.act _).free _)
end Dia.Land

namespace M

open Dia.Land

lemma mult_cup (x y : M (Dia.of S) point) :
    (x.cup y).mult = x.mult ≫ᵐ y.mult :=
  act_cup _ _ _

lemma cup_assoc (x y z : M (Dia.of S) point) :
    (x.cup y).cup z = x.cup (y.cup z) := by
  rw [cup,mult_cup,assoc,cup,cup]

private lemma self_graph_braid_m (S : QP ℚ) :
    (self S).graph.m ≫ᵐ braid _ _ = (self S).graph.m :=
  (Dia.Hom.m_post ..).symm.trans (congrArg Dia.Hom.m (self_graph_braid S))

lemma Deg.cup_comm {x y : M (Dia.of S) point} (hx : x.Par i) (hy : y.Par j) :
    x.cup y = Dia.sg (i*j) • y.cup x := by
  rw [cup_eq,hx.cross_comm hy,comp_zsmul,after (self_graph_braid_m S),cup_eq]

lemma Free.cup_comm {x y : M (Dia.of S) point} (h : Free x y) :
    x.cup y = y.cup x := by
  rw [cup_eq,h.cross_comm,after (self_graph_braid_m S),cup_eq]

lemma Deg.cup_even {x : M (Dia.of S) point} (hx : x.Par 0) (y) :
    x.cup y = y.cup x := (hx.free y).cup_comm

@[simp] lemma cup_top (x : M (Dia.of S) point) : x.cup (top S) = x := by
  rw [← (pure_top S).par.cup_even,top_cup]

@[simp] lemma mult_comp_top (x : M (Dia.of S) point) :
    x.mult ≫ᵐ top S = x := cup_top x


lemma mult_injective : Function.Injective (mult (S := S)) := by
  intro x y h
  rw [← mult_comp_top x,h,mult_comp_top]

lemma of_mult (p : S ⟶ T) (y : M (Dia.of T) point) :
    of p ≫ᵐ y.mult = (of p ≫ᵐ y).mult ≫ᵐ of p := by
  simpa [post_act] using (over_ofHom p).act y

lemma of_cup (p : S ⟶ T) (x y : M (Dia.of T) point) :
    of p ≫ᵐ x.cup y = (of p ≫ᵐ x).cup (of p ≫ᵐ y) := by
  rw [cup,after₂ (of_mult ..),cup]

lemma mult_graph (x : M (Dia.of S) point) :
    x.mult ≫ᵐ (self S).graph.m = (self S).graph.m ≫ᵐ x.mult ▷ᵐ (Dia.of S) :=
  act_graph (self S) x

/-- Operator compatible with diagonal is multiplication by a class. -/
lemma mult_of_graph {f : M (Dia.of S) (Dia.of S)}
    (h : f ≫ᵐ (self S).graph.m = (self S).graph.m ≫ᵐ f ▷ᵐ (Dia.of S)) :
    (f ≫ᵐ top S).mult = f := by
  rw [mult_eq,← wr_against, ← after₂ h,← act_eq,act_top,comp_id]

lemma mult_of_over {f : M (Dia.of S) (Dia.of S)} (h : (self S).OverM (self S) f) :
    (f ≫ᵐ top S).mult = f := by
  apply mult_of_graph
  conv => lhs; rw [← self_graph_braid_m]
  rw [after₂ h.graph,wl_braid,after (self_graph_braid_m S)]

open ProdCat

lemma ofProd_mult_fst (x : M (Dia.of S) point) (T : QP ℚ) :
    (Dia.ofProd S T).hom.m ≫ᵐ (of (fst S T) ≫ᵐ x).mult =
      x.mult ▷ᵐ (Dia.of T) ≫ᵐ (Dia.ofProd S T).hom.m := by
  have h : ((self S).wr (Dia.of T)).Over ((self _).post (fst S T))
      (Dia.ofProd S T).hom := by
    intro i
    exact .single ((Category.id_comp _).trans ((Category.id_comp _).trans
      (Category.comp_id _).symm))
  simpa [post_act,wr_act] using h.act x

lemma ofProd_mult_snd (S : QP ℚ) (y : M (Dia.of T) point) :
    (Dia.ofProd S T).hom.m ≫ᵐ (of (snd S T) ≫ᵐ y).mult =
      (Dia.of S) ◁ᵐ y.mult ≫ᵐ (Dia.ofProd S T).hom.m := by
  have h : ((self T).wl (Dia.of S)).Over ((self _).post (snd S T))
      (Dia.ofProd S T).hom := by
    intro i
    exact .single ((Category.id_comp _).trans ((Category.id_comp _).trans
      (Category.comp_id _).symm))
  simpa [post_act,wl_act] using h.act y

lemma ofProd_cup (x : M (Dia.of S) point) (y : M (Dia.of T) point) :
    (Dia.ofProd S T).hom.m ≫ᵐ (of (fst S T) ≫ᵐ x).cup (of (snd S T) ≫ᵐ y) =
      x.cross y := by
  have h : (Dia.pr₂ S (Dia.of T)).m = (Dia.ofProd S T).hom.m ≫ᵐ of (snd S T) := by
    rw [Dia.pr₂_of,Dia.Hom.m_post]
    rfl
  rw [cup,after₂ (ofProd_mult_fst ..), after h.symm,
      ← top_cross,wr_cross,mult_comp_top]

end M
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
