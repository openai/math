module
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.TensR
import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdMap
import OAI.NumberTheory.BSD.RADCOM.Pencil.JointOps
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Vertical
import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens

/-!
# Slot spectator isomorphism, with deck translation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

open Pen Sheet CategoryTheory AG.Space

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {h : Color} {v : VMark T h W P}
    [Coh.MarkerAPI] [VMark.JointTheory] [Pen.Laws]

variable {y z z' : Finset ℕ} {c : HMat ℕ} {t : pt KB ⟶ T.E.world}

omit [VMark.JointTheory] [Pen.Laws] in
lemma deck_iso (ht : IsOfFinAddOrder t) :
    (W.marker T z).IsoOn (W.marker T z) (fun a => W.deck T.E a t) (pdDom z) where
  on _ := W.deck_on ..
  natural ha ha' hs := (W.deck_mark T ha ha' hs ht).symm
  isIso ha := W.deck_iso _ ha ht

private theorem integrated (hv : v.Actions y)
    (hd : Disjoint y (z ∪ z')) (hz : Disjoint z z') (hc : c.PD z')
    (ht : IsOfFinAddOrder t) (B : Box) (w : ℝ) :
    ∃ e, ((v.slot z B w).tensR (W.horiz T.E c)).Iso
      ((v.slot (z ∪ z') B w).slice (y ∪ z) c) e ∧
      ∀ ⦃a d : HMat ℕ⦄, a.PD y → d.PD z →
        e (a+d) = ((v.vertical B w).obj a).id * (W.deck T.E d t * (W.horiz T.E c).id) := by
  have h := hv.jointLaw (hd.mono_right Finset.subset_union_left)
  have k := hv.jointLaw hd
  let S := W.horiz T.E c
  have hvp := hv.vertical_pd B w
  have j := (h.slot_product B w).toJoint.tensR S
  have j' := (k.slot_product B w).toJoint.slice_snd hvp.toWidths
    (show z ⊆ z ∪ z' from Finset.subset_union_left) c
  rw [hvp.supp] at j'

  have hl := (h.slot_pd B w).toLex.tensR (W.neutral_horiz T.E hc).bundle.flat
  have hl' := (k.slot_pd B w).toLex.slice
    (show y ∪ z ⊆ _ by
      rw [(k.slot_pd B w).supp]
      exact Finset.union_subset_union Finset.Subset.rfl Finset.subset_union_left) c
  have vb := hvp.toDomain.board hvp.nonempty

  let L := (W.marker T z).tensR S
  let R := (W.marker T (z ∪ z')).slice z c
  have hp := (W.marker_product T hz).toJoint
  have sub : L.dom ⊆ R.dom :=
    hp.subset_slice_left (W.marker_pd T z).toWidths hc
  have eqn : R.EqOn L (pdDom z) := hp.slice_left (W.marker_pd T z').toAct hc
  have loc : L.Located R := by
    unfold Located
    rw [Set.inter_eq_self_of_subset_left sub]
    exact (pd_domain _).board (pd_nonempty _)
  have iso : L.Iso R (fun d => W.deck T.E d t * S.id) := by
    unfold Pen.Iso
    rw [Set.inter_eq_self_of_subset_left sub]
    exact ((deck_iso ht).tensR (by wt) (Ob.iso_id S)).of_eqOn (.refl ..) eqn
  obtain ⟨he,eq⟩ := j.prodIso j' hl hl' (.of_subset vb Set.Subset.rfl) loc (.refl _) iso
  refine ⟨_, he, fun a d ha hd => ?_⟩
  have ham : a ∈ (v.vertical B w).dom := hvp.dom.symm ▸ ha
  exact eq ⟨ham,ham⟩ ⟨hd,sub hd⟩


/-- Adjoining extra horizontal markers to a slot pencil, with deck twist:
generic isomorphism at common widths. On diagonal widths the formula
uses the literal packet object at the vertical width. -/
theorem spectator (hv : v.Actions y)
    (hd : Disjoint y (z ∪ z')) (hz : Disjoint z z') (hc : c.PD z')
    (ht : IsOfFinAddOrder t) (B : Box) (w : ℝ) :
    let S := W.η.ob (W.horiz T.E c)
    ∃ e, ((v.slot z B w).gen.tensR S).Iso
      ((v.slot (z ∪ z') B w).gen.slice (y ∪ z) c) e ∧
      ∀ ⦃a d : HMat ℕ⦄, a.DP y → d.DP z →
        e (a+d) = (v.q.gS a B w).id * W.η.arr (W.deck T.E d t) * S.id := by
  obtain ⟨e,iso,he⟩ := integrated hv hd hz hc ht B w
  have g := iso.gen
  rw [gen_tensR] at g
  refine ⟨_,g,fun a d ha hd => ?_⟩
  have slot : W.η.ob ((v.vertical B w).obj a) = v.q.gS a B w :=
    congrArg (fun z => W.η.ob ((W.vertex P (.slot B w)).ob z)) (hv.obj ha)
  rw [he ha.toPD hd.toPD, Map.arr_mulT, Map.arr_mulT, Map.arr_idT, Map.arr_idT, slot,
    mul_assoc]

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
