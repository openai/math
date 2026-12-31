module

public import OAI.NumberTheory.Langlands.AG.Cup.SplitAPI.Split
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.IsBlowup.Free
import OAI.NumberTheory.Langlands.AG.Quill
import OAI.NumberTheory.Langlands.AG.Actor
import OAI.NumberTheory.Langlands.AG.EStamp.EDiv
import OAI.NumberTheory.Langlands.QCProd
import OAI.NumberTheory.Langlands.AG.QIdeal.Ops

/-! # Splitting a pair of strokes -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Cup
open Space

variable {k : Type} [Field k]

private lemma shard_step [StampAPI] {X : Space k} {G : GD X}
    (D E : Stroke G) (s : EStamp G) (h : s.stamp.Air G)
    (e : D.quill.stamp.ideal ⊔ E.quill.stamp.ideal = s.stamp.ideal) :
    ∃ A B : Stroke G, (A.mul s.stroke).Same D ∧
      (B.mul s.stroke).Same E ∧ Disjoint A.zeros B.zeros := by
  let d := EStamp.div h D.quill.e (le_sup_left.trans_eq e)
  let b := EStamp.div h E.quill.e (le_sup_right.trans_eq e)
  have hd : d ≫ s.e = D.quill.e := EStamp.div_e ..
  have hb : b ≫ s.e = E.quill.e := EStamp.div_e ..
  refine ⟨_,_,D.shard_mul s d hd,E.shard_mul s b hb,?_⟩
  have q : QC.Surjective (QC.copair d.hom b.hom) := by
    refine h.regular.detect _ (le_antisymm (QC.imageIdeal_comp_le ..)
      (e.ge.trans (sup_le ?_ ?_)))
    · rw [show D.quill.stamp.ideal = QC.imageIdeal D.quill.e.hom from rfl, ← hd]
      simpa only [EQC.comp_hom,← Category.assoc,QC.inl_copair] using!
        QC.imageIdeal_comp_le (QC.inl _ _) (QC.copair d.hom b.hom ≫ s.e.hom)
    · rw [show E.quill.stamp.ideal = QC.imageIdeal E.quill.e.hom from rfl, ← hb]
      simpa only [EQC.comp_hom,← Category.assoc,QC.inr_copair] using!
        QC.imageIdeal_comp_le (QC.inr _ _) (QC.copair d.hom b.hom ≫ s.e.hom)
  rw [Set.disjoint_left]
  intro x
  induction x using Pt.inductionField with
  | point K x =>
    rw [Stroke.zeros,Stroke.zeros,QC.Sec.zeroSet_field,QC.Sec.zeroSet_field]
    intro hx hy
    obtain ⟨c⟩ := QC.Line.Frame.nonempty s.L.val x
    obtain ⟨z,hz⟩ := q x c.vec
    change d.hom.app x z.1 + b.hom.app x z.2 = _ at hz
    erw [D.shard_vanish s.L d hx, E.shard_vanish s.L b hy,add_zero] at hz
    exact zero_ne_one (α:=K) ((c.coeff_zero.symm.trans (congrArg _ hz)).trans c.coeff_vec)

public lemma split_ready (k : Type) [Field k] [BlowupAPI] [ChartedAPI k] : SplitAPI k := by
  constructor
  intro X G hx ha U ho hd D E hu _
  let I := D.quill.stamp.ideal ⊔ E.quill.stamp.ideal
  have hi : G.KeepsIdeal I := by
    unfold I GD.KeepsIdeal
    rw [QIdeal.pull_sup,QIdeal.pull_sup,D.quill.invariant,E.quill.invariant]
  obtain ⟨Y,f,h⟩ := hx.exists_blowup (I:=I) (D.quill.stamp.fg.sup E.quill.stamp.fg)
  let P := h.action ha hi
  obtain ⟨t,eq,_⟩ := h.exists_stamp
  have ht : t.Air P.gd :=
    ⟨h.domain,ha.action _,eq ▸ h.dense,eq ▸ hi.map P.map⟩
  obtain ⟨A,B,u,v,z⟩ := shard_step (D.pull P.map) (E.pull P.map) ht.linearize ht eq.symm
  refine ⟨_,_,P,A,B,_,h.domain,h.proper,h.free.mono ?_,h.dense_preimage hd,u,v,z⟩
  unfold I
  rw [QIdeal.good_sup,D.good_quill]
  exact fun _ hx => .inl (Set.disjoint_left.mp hu hx)

end OAI.NumberTheory.Langlands.AG.Cup
