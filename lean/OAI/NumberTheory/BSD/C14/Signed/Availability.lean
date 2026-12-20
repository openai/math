module

public import OAI.NumberTheory.BSD.C14.Signed.Available

import OAI.NumberTheory.BSD.C05.Flags.Dual

import OAI.NumberTheory.BSD.C14.Signed.Reel
import OAI.NumberTheory.BSD.C14.Register.API
import OAI.NumberTheory.BSD.C14.Register.Laws
import OAI.NumberTheory.BSD.C14.Register.Coherence
import OAI.NumberTheory.BSD.C14.Register.UnionAPI
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.Scale

/-!
# Obtaining a gauge from binary data
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C14
open ShaFiniteness Stage Obj AddFun Link BinaryData OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor]

section Transport

variable {C : Stage} [C.Tensor] [C.Full]
variable {G : C.AddFun A.G} [G.Monoidal] (b : Binary C)

abbrev bundle (B : A.Bundle) (s : Finset ℕ) := AC.Bundle.tensor (fun _ : s => B)

abbrev page {B : A.Bundle} (l : G.Link b.bit B.fiber) (s : Finset ℕ) :
    G.Link (powObj b.bit s) (bundle B s).fiber :=
  Link.tensor (fun _ => l)


lemma merge_rel {B : A.Bundle} (l : G.Link b.bit B.fiber)
    {s t u} (d : Disjoint s t) (h : s ∪ t = u) :
    ((page b l s).tens (page b l t)).relIso (page b l u)
      (b.merge d h) (tensorUnion (fun _ => B.fiber) d h) :=
  rel_tensorUnion (fun _ => l) d h

variable [G.Exact] [G.Vol] [C.TensorVol]

lemma hasGauge (w : Word A) (l : G.Link b.bit w.bit.fiber)
    (hact : ∀ (s : Finset ℕ) (g : Gate) (hg : g.On s),
      (page b l s).relIso (page b l s) (b.gate hg) (w.act s g hg).fiber)
    (hclean : ∀ s U, (w.page s).Clear ((page b l s).cut U))
    (F : Frames w) : Nonempty (Gauge F.B) := by
  suffices Nonempty (Reel b F.B) from ⟨this.some.needle.gauge⟩
  refine ⟨{
    put s U := (F.page s).send (toDual ((page b l s).cut (ofDual U)))
    embed := ?_
    here s _ := (F.page s).send_here _
    neutral s _ := ((F.page s).send_neutral _).mpr (hclean s _)
    gate := ?_
    left := ?_
    right := ?_ }⟩
  · intro s
    have hv : (w.page s).rank = 1 :=
      (page b l s).vol.trans (b.vol_pow b.good.vol_bit s)
    have hp := (F.page s).send_embed
    rw [hv, inv_one] at hp
    exact one_mul (1 : ℝ) ▸ hp.comp (page b l s).embed.dual
  · intro s g hg U
    simp only [ofDual_toDual]
    rw [((hact s g hg).hom.map ((page b l s).rel_cut U)).eq]
    exact F.handles_page hg _
  · intro s t u d h U
    simp only [ofDual_toDual, leftCut]
    rw [((merge_rel b l d h).hom.map
      (((page b l s).rel_cut U).tens (page b l t).rel_top)).eq]
    have p := F.send_tensorUnion d h (toDual ((page b l s).cut U)) ⊤
    rw [Frames.Generic.send_top, inf_top_eq, DCut.tens, ofDual_toDual,
      ofDual_top, Cut.cross_bot] at p
    exact p
  · intro s t u d h U
    simp only [ofDual_toDual, rightCut]
    rw [((merge_rel b l d h).hom.map
      ((page b l s).rel_top.tens ((page b l t).rel_cut U))).eq]
    have p := F.send_tensorUnion d h ⊤ (toDual ((page b l t).cut U))
    rw [Frames.Generic.send_top, top_inf_eq, DCut.tens, ofDual_toDual,
      ofDual_top, Cut.bot_cross] at p
    exact p

lemma assemble (B : A.Bundle) (hB : B.Neutral) (l : G.Link b.bit B.fiber)
    (act : ∀ (s : Finset ℕ) (g : Gate), g.On s → bundle B s ≅ᵦ bundle B s)
    (ha : ∀ (s : Finset ℕ) (g : Gate) (hg : g.On s),
      (page b l s).relIso (page b l s) (b.gate hg) (act s g hg).fiber)
    (hc : ∀ s U, (bundle B s).Clear ((page b l s).cut U)) :
    ∃ w : Word A, ∀ F : Frames w, Nonempty (Gauge F.B) := by
  let w : Word A := {
    bit := B
    neutral := hB
    pos := zero_lt_one.trans_eq (l.vol.trans b.good.vol_bit).symm
    act := act
    act_one s := (ha s 1 (Gate.on_one _)).congr_eq (page b l s).rel_refl (b.gate_one s)
    act_mul s {g k} hg hk := (ha s _ (hg.mul hk)).congr_eq ((ha s _ hk).trans (ha s _ hg)) (b.gate_mul hg hk)
    act_addr s {g} hg e he := (ha s _ hg).congr_eq (rel_tensorEquiv e (fun _ => l))
      (b.gate_addr hg e he)
    act_union {s t u} d h {g} hg hu :=
      let mer := merge_rel b l d h
      (((ha s g hg).tens (page b l t).rel_refl).trans mer).congr_eq
        (mer.trans (ha u g hu)) (b.gate_union d h hg hu)
  }
  exact ⟨w, hasGauge b w l ha hc⟩

end Transport

lemma realize [A.Ntensor] (b : Binary A.N) :
    ∃ w : Word A, ∀ F : Frames w, Nonempty (Gauge F.B) := by
  have e (s) :
      page b (B := A.nb b.bit) (A.nG.root b.bit) s = A.nG.root (powObj b.bit s) :=
    A.nG_root_tensor (fun _ : s => b.bit)
  refine assemble b (A.nb b.bit) (A.nb_neutral _) (A.nG.root b.bit)
    (fun _ _ hg => A.nbIso (b.gate hg)) ?_ ?_
  · intro s g hg
    rw [e]
    exact A.nG.root_rel_mapIso (b.gate hg)
  · intro s U
    rw [e, A.nG.root_cut]
    exact A.clear_nG_cut U

public theorem gaugeProof : Gauge.Theorem where
  available h := realize h.some

end OAI.NumberTheory.BSD.C14
