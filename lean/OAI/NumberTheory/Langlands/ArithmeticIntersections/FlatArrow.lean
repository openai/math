module

public import OAI.NumberTheory.Langlands.MegaLaws
public import OAI.NumberTheory.Langlands.RawPP.PPOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CutBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomOps

/-!
# Realizing flat arrows

If the represented relation is the graph of an isomorphism (as witnessed
by surjective projections and rank) and it has height zero, realize it
as an actual integral isomorphism. For epoch amplification.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Packet
open scoped Ac

variable {R : Arith}

namespace Arith.Bundle

variable {A B Z : R.Bundle}

private theorem isIso {f : Mor Z.obj A.obj} (hr : Z.rank = A.rank) (hd : A.deg ≤ Z.deg)
    (hf : (Z.map A f).range = ⊤) : f.IsIso := by
  have hr' : R.rk Z.obj = R.rk A.obj :=
    (R.rank_iso Z.iso).trans (hr.trans (R.rank_iso A.iso).symm)
  apply R.isIso_of_deg _ hr' hd
  rw [← Z.monic_map_iff A, (len_faithful R.G).monic_iff, Length.rk, hf, Length.sb_top]
  exact hr.symm

theorem realizeIso (h : A.Neutral) (f g : Mor B.obj A.obj)
    (P : B.Cut) (hd : 0 ≤ B.d P) (hr : R.rank P.obj = A.rank)
    (hf : (B.map A f).push P = ⊤) (hg : (B.map A g).push P = ⊤) :
    ∃ e : IsoA A.inB A.inB, ∀ x : A.Cut,
      (Port.ofIso e).cut x = (B.map A g).push (P ⊓ (B.map A f).pull x) := by
  rw [← EReal.coe_zero] at hd
  obtain ⟨Z,i,hi,rfl,hdi⟩ := le_d_iff_monic.mp hd
  have hr' : Z.rank = A.rank :=
    ((len R.G).rk_monic ((Z.monic_map_iff B _).mpr hi)).symm.trans hr
  have hd' : A.deg ≤ Z.deg := h.deg.trans_le hdi
  let s := (isIso (f := i ≫ₐ f) hr' hd' (by rw [map_seq, Mor.range_seq]; exact hf)).iso
  let t := (isIso (f := i ≫ₐ g) hr' hd' (by rw [map_seq, Mor.range_seq]; exact hg)).iso
  let e := s.symm.trans t
  have he : (i ≫ₐ f) ≫ₐ e.hom = i ≫ₐ g := s.hom_inv_seq t.hom
  refine ⟨Arith.isoObj e, fun x => ?_⟩
  rw [Port.cut_ofIso, inf_comm, ← Mor.push_pull, ← Mor.seq_pull, ← Mor.seq_push]
  change (A.map A e.hom).push x = _
  rw [← map_seq, ← map_seq, ← he, map_seq, Mor.seq_push, Mor.push_pull]
  rw [map_seq, Mor.range_seq, hf, inf_top_eq]

end Arith.Bundle

theorem Packet.Mega.Realizes.realizeIso {W : Wires R} {M : Mega W}
    {g : M.space.Gauge} (h : M.Realizes g) (v : M.Valid)
    (p : M.space.pred (bip Mat.one Mat.one))
    (hg : g p = 0) (hr : M.space.len p = 1)
    (hf : M.space.map bip.fst p = ⊤) (hs : M.space.map bip.snd p = ⊤) :
    ∃ e : IsoA M.hub.inB M.hub.inB, ∀ x : M.space.pred Mat.one,
      (Port.ofIso e).cut (M.repCut x) = M.repCut (M.space.image p x) := by
  let B := M.hub.array (bip Mat.one Mat.one)
  have hd : 0 ≤ B.d (M.rep p) := by
    have hx : B.height (M.rep p) = 0 := (h.rep p).trans hg
    erw [← neg_neg (B.d _), EReal.neg_nonneg]
    exact EReal.toENNReal_eq_zero_iff.mp hx
  obtain ⟨e,he⟩ := Arith.Bundle.realizeIso v.neutral
    (B := B) (M.hub.arrays.map bip.fst) (M.hub.arrays.map bip.snd) _ hd
    ((v.len_rep p).trans (hr.trans v.rank.symm))
    ((M.rep.app_map bip.fst p).symm.trans (by rw [hf]; exact M.rep.app_top))
    ((M.rep.app_map bip.snd p).symm.trans (by rw [hs]; exact M.rep.app_top))
  refine ⟨e, fun x => ?_⟩
  rw [Mega.repCut, M.rep.app_image]
  exact he _

end OAI.NumberTheory.Langlands.ArithmeticIntersections
