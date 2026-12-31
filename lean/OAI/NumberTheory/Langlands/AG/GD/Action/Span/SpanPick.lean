module

public import OAI.NumberTheory.Langlands.AG.GD.Action.Span
public import OAI.NumberTheory.Langlands.AG.Pick
public import OAI.NumberTheory.Langlands.AG.Classifier
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Picked transport along a span
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Action.Span

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z W : Space k} {G : GD X} {H : GD Y}
  {p : Z ⟶ X} {q : W ⟶ Y} {f : Y ⟶ X}
  {P : G.Action p} {Q : H.Action q} {m : GD.Map H G f} (s : Span P Q m)
variable {E F : Space k} {a : E ⟶ X} {b : F ⟶ Y} {i : Z ⟶ E} {j : W ⟶ F}

lemma pick [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
    (wa : i ≫ a = p) (wb : j ≫ b = q)
    (hp : BRep p) (hq : BRep q) (hi : BProper s.hi) (hr : BFlat s.rel 0)
    (da : OpenImm (diagonal a)) (db : OpenImm (diagonal b))
    {u : F ⟶ E} (lo : u ≫ a = b ≫ f)
    (pu : IsPullback s.lo (s.hi ≫ j) i u)
    (α : Op p) :
    (s.op α).pick wb = ((α.pick wa).base pu).post s.hi rfl := by
  have wp : (s.hi ≫ j) ≫ b = s.proj := by rw [Category.assoc, wb, s.hi_proj]
  rw [op, Op.post_pick _ wb hq db hi _ wp rfl]
  congr 1
  have t := pb.isPullback (pb.snd p f) b
  let d : pb s.proj b ⟶ pb (pb.snd p f) b := pb.lift (pb.fst .. ≫ s.rel) (pb.snd ..)
    (by rw [Category.assoc, s.rel_proj, pb.condition])
  have dp : IsPullback (pb.fst s.proj b) d s.rel (pb.fst ..) :=
    .of_bot (by rw [s.rel_proj]; exact pb.isPullback ..) rfl t
  let g := pickGraph wp ≫ d
  have d0 : d ≫ pb.snd .. = pb.snd .. := rfl
  have g0 : g ≫ pb.snd .. = s.hi ≫ j := rfl
  rw [(α.pick_base_any wa hp da pu (t.paste_horiz (pb.isPullback ..)) lo g rfl g0).2]
  have hd := hr.base dp
  have hg := (openImm_pickGraph wp db).bsmooth
  erw [Op.pick, Op.thenAs_base _ _ (hp.base (pb.isPullback p f)) hr.rep t dp d0,
    flatOp_base hr dp,
    Op.assoc _ _ _ ((hp.base (pb.isPullback p f)).base t) hd.rep hg.rep _ _ rfl g0,
    flatOp_thenAs hd hg.flat, Op.base_base]

lemma envelope (a0 : IsEnvelope p i a)
    (db : OpenImm (diagonal b)) (wb : j ≫ b = q) (hj : ClosedImm j) (v : s.Valid) :
    ∃ u : F ⟶ E, u ≫ a = b ≫ f ∧ IsPullback s.lo (s.hi ≫ j) i u := by
  have wp : (s.hi ≫ j) ≫ b = s.proj := by rw [Category.assoc, wb, s.hi_proj]
  have t := pb.isPullback (pb.snd p f) b
  let d : pb s.proj b ⟶ pb (pb.snd p f) b := pb.lift (pb.fst .. ≫ s.rel) (pb.snd ..)
    (by rw [Category.assoc, s.rel_proj, pb.condition])
  have dp : IsPullback (pb.fst s.proj b) d s.rel (pb.fst ..) :=
    .of_bot (by rw [s.rel_proj]; exact pb.isPullback ..) rfl t
  let g := pickGraph wp ≫ d
  have hg : ClosedImm (g ≫ pb.snd ..) := v.closedImm.comp hj
  have := hg.mono
  have : Mono g := mono_of_mono g (pb.snd ..)
  have he := (openImm_pickGraph wp db).etale.comp (v.etale.base dp)
  exact a0.lift_open (t.paste_horiz (pb.isPullback ..)) g hg he.etale_openImm

lemma branch_rel (hp : Branch p) (hq : Branch q) (v : s.Valid) : Branch s.rel := by
  have branch : Branch (s.rel ≫ pb.snd ..) := by
    rw [s.rel_proj, ← s.hi_proj]
    exact v.closedImm.branch.comp hq
  exact branch.of_comp (hp.pb_snd f).finiteMap.affine.separated

end OAI.NumberTheory.Langlands.AG.GD.Action.Span
