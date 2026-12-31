module

public import OAI.NumberTheory.Langlands.AG.EO.Leads

/-!
# Bind and homogeneous parts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space locus

lemma Op.part_after {C : Type 1} [Category.{1} C] [Limits.HasPullbacks C]
    [BM C] [Biv C] [GradeLaw C] [HomogeneousSeeds C]
    {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {α : Op f} {n}
    (hf : BRep f) (hg : BRep g) (h : α.HasDegree n) (β : Op g) (i) :
    α.thenOp (β.part i) = (α.thenOp β).part (n+i) := by
  apply Op.ext_comp hf
  intro T U V _ _ u v w p q s t x
  induction x using (GradeLaw.split T).inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | homog j x hx =>
    rw [Op.part_action _ (hg.comp hf) _ _ hx,Op.thenOp_act _ _ hf hg s t,
      Op.thenOp_act _ _ hf hg s t, Op.part_action _ hg _ _ (h s hx),sub_add_eq_sub_sub]

namespace EO
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  [BMLaws (Space k)] [CycleAPI k] [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  {X : Space k} {G : GD X} {s t : Set X.Pt} {w : Set (locus t).Pt}

lemma bind_part {x : EO G t} (y : EO (G.restrict (incl t)) w) {i}
    (hx : HasDegree x i) (j) (hs : Support G s)
    (ht : Support G t) (hw : Support (G.restrict (incl t)) w)
    (h : w ⊆ ptMap (incl t) ⁻¹' s) :
    bind h x (part j y) = part (i+j) (bind h x y) := by
  apply ext'
  intro _ P _ e
  have d := P.cut ht.stable
  have c := (P.focus d).cut hw.stable
  have re := Carries.of_closed (e.closed hs.closed)
  have rd := Carries.of_closed (d.closed ht.closed)
  have rc := Carries.of_closed (c.closed hw.closed)
  have hx' : (P.act d x).HasDegree i := hx _
  rw [act_part hs.closed, act_bind hs ht hw h _ _ d c, act_bind hs ht hw h _ _ d c,
    act_part hw.closed, SupOp.bind_apply, SupOp.bind_apply,
    Op.part_after rd.rep rc.rep hx', Op.part_post _ _ re.rep]
  exact BProper.of_comp (by erw [map_incl]; exact rc.proper.comp rd.proper) re.rep

end OAI.NumberTheory.Langlands.AG.EO
