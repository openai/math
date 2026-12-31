module

public import OAI.NumberTheory.Langlands.AG.Classifier
public import OAI.NumberTheory.Langlands.AG.BranchBasic
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull
public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
import OAI.NumberTheory.Langlands.AG.PairDescent
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Equivariant envelopes and their descent to a free quotient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k]
variable {X Y Z : Space k}
variable {E : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}
variable {G : GD X}

/-- The action under consideration is on a classifying envelope and the
support is the marked branch. -/
def IsShell (P : G.Action p) (s : Set E.Pt) : Prop :=
  ∃ (Z : Space k) (f : Z ⟶ X) (i : Z ⟶ E) (F : G.Action f),
    IsClassifier f i p ∧ F.Equivariant P G.refl i ∧ Set.range (ptMap i) = s

lemma IsShell.pull {P : G.Action p} {s} (h : IsShell P s) {H : GD Y} {g : Y ⟶ X}
    (D : GD.Map H G g) :
    IsShell (P.pull D) (ptMap (pb.fst p g) ⁻¹' s) := by
  obtain ⟨Z,f,i,F,c,e,rfl⟩ := h
  refine ⟨_,_,_,F.pull D,c.baseChange (pb.isPullback ..),?_,
    (c.sq_baseMark _).flip.range_ptMap⟩
  refine ⟨fun _ => rfl,?_⟩
  intro _ a z t
  exact Subtype.ext (Prod.ext (e.act (D.arr.app a) z.val.1 _) rfl)

private lemma src_sq (P : G.Action p) : IsPullback P.gd.src P.map.arr p G.src :=
  (pb.isPullback ..).flip

private lemma tgt_sq (P : G.Action p) : IsPullback P.gd.tgt P.map.arr p G.tgt := by
  refine isPullback_of_app (hom_ext fun _ _ => P.app_act ..) ?_ ?_
  · rintro _ ⟨⟨a,x⟩,h⟩ ⟨⟨b,y⟩,h'⟩ e eq
    obtain rfl : a = b := eq
    change P.act a x h = P.act a y h' at e
    refine Subtype.ext (Prod.ext rfl ?_)
    exact P.inv_act.symm.trans ((P.act_congr rfl e
      (a := G.inv.app a) (h := by simp) (h' := by simp)).trans P.inv_act)
  · intro _ x a e
    have h : G.src.app (G.inv.app a) = p.app x := by simp [e]
    refine ⟨⟨⟨a,P.act _ _ h⟩, show G.src.app a = p.app (P.act _ _ h) by simp⟩,?_,rfl⟩
    exact (P.act_comp _ a _ (by simp) h).symm.trans (by simp)

variable [TargetLocal (k := k) Branch] [ClassifierExists k]

lemma IsShell.descend_pair {W : Space k} [Zariski W]
    {q : X ⟶ W} {P : (GD.pair q).Action p} {s} (h : IsShell P s) (hq : ZarSurj q) :
    ∃ (Z' E' : Space k) (f' : Z' ⟶ W) (i' : Z' ⟶ E') (p' : E' ⟶ W) (v : E ⟶ E'),
      IsClassifier f' i' p' ∧ IsPullback v p p' q ∧
      P.gd.src ≫ v = P.gd.tgt ≫ v ∧ ptMap v ⁻¹' Set.range (ptMap i') = s := by
  obtain ⟨Z,f,i,F,c,e,rfl⟩ := h
  obtain ⟨Z',a,f',z,r,eqn⟩ :=
    F.descend_pair c.branch.finiteMap.affine.representable.relZariski
  have hf' : Branch f' := TargetLocal.of_surj Branch z hq
    (BaseStable.factor Branch r c.branch (pb.isPullback ..) (𝟙 _) rfl)
  obtain ⟨E',i',p',c'⟩ := ClassifierExists.out hf'
  obtain ⟨v,t,u⟩ := c'.compare c r
  refine ⟨_,_,_,_,_,v,c',t,?_,u.flip.range_ptMap.symm⟩
  have rs : IsPullback F.gd.src e.map.arr i P.gd.src :=
    .of_bot (by rw [c.w]; exact src_sq F) rfl (src_sq P)
  have rt : IsPullback F.gd.tgt e.map.arr i P.gd.tgt :=
    .of_bot (by rw [c.w]; exact tgt_sq F) (hom_ext fun _ x => (e.map.tgt x).symm) (tgt_sq P)
  refine c'.unique ?_ (rs.paste_horiz u) (by rw [eqn]; exact rt.paste_horiz u)
  have b : (GD.pair q).src ≫ q = (GD.pair q).tgt ≫ q := pb.condition ..
  rw [Category.assoc,Category.assoc,t.w,← Category.assoc,(src_sq P).w,
    Category.assoc,b,← Category.assoc,← (tgt_sq P).w,Category.assoc]

/-- After pulling an equivariant envelope back along an approximation carrying a
free action, it is again pulled back from an envelope on the quotient. -/
lemma IsShell.descend {P : G.Action p} {s} (h : IsShell P s)
    {W : Space k} [Zariski W] {q : Y ⟶ W} {g : Y ⟶ X}
    (D : GD.Map (GD.pair q) G g) (hq : ZarSurj q) :
    ∃ (Z' E' : Space k) (f' : Z' ⟶ W) (i' : Z' ⟶ E') (p' : E' ⟶ W) (v : pb p g ⟶ E'),
      IsClassifier f' i' p' ∧ IsPullback v (pb.snd p g) p' q ∧
      (P.pull D).gd.src ≫ v = (P.pull D).gd.tgt ≫ v ∧
      ptMap v ⁻¹' Set.range (ptMap i') = ptMap (pb.fst p g) ⁻¹' s :=
  (h.pull D).descend_pair hq

end OAI.NumberTheory.Langlands.AG
