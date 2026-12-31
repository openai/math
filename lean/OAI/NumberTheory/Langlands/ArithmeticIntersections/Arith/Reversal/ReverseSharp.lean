module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReverseWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp

/-!
# Sharpness under reversal
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac
open Arith

variable {R : Arith}

variable {S : Arith} {v : R.Place} {w : S.Place} {r : Reversal R S}
  (h : r.Reflects v w) {a b c d : ℝ} (had : a + d = 0) (hbc : b + c = 0)
  (A B C : R.Bundle)

variable {f : Mor A.obj B.obj}

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.genericIso_map (r : Reversal R S) (A B : R.Bundle)
    {g : Mor A.obj B.obj} (hg : (R.η.map g).IsIso) :
    (S.η.map (r.map A B g)).IsIso := by
  have hh : ((r.bundle B).map (r.bundle A) (r.map A B g)).IsIso := by
    rw [map_map]
    exact r.g.map_isIso ((IsoA.inv_isIso _).seq (hg.seq (IsoA.hom_isIso _)))
  simpa [Bundle.map] using (r.bundle B).iso.hom_isIso.seq
    (hh.seq (r.bundle A).iso.inv_isIso)

private lemma loss :
    S.deg (r.bundle A).obj - S.deg (r.bundle B).obj = R.deg B.obj - R.deg A.obj := by
  change (r.bundle A).deg - (r.bundle B).deg = B.deg - A.deg
  rw [deg_bundle, deg_bundle, neg_sub_neg]

include h

include had hbc in
lemma kerDeg_map (hf : (R.η.map f).IsIso) :
    w.kerDeg c d (r.map A B f) = v.kerDeg a b f := by
  unfold Place.kerDeg
  rw [← h.windowMap_map had hbc, windowMap_ker, ← rk_sb, rk_windowCut, rk_sb]
  rw [Place.deg_reduce, ← Place.rk_isogeny hf, ← Place.deg_reduce,
    R.deg_exact (((v.reduce a b).map f).short_factor)]
  abel

lemma sharp_map (hf : v.Sharp f) : w.Sharp (r.map A B f) where
  generic := r.genericIso_map A B hf.generic
  approx ε hε := by
    obtain ⟨x,y,le,hk⟩ := hf.approx ε hε
    refine ⟨-y,-x,neg_le_neg le,?_⟩
    rw [h.kerDeg_map (add_neg_cancel x) (add_neg_cancel y) A B hf.generic, loss]
    exact hk

lemma vanishesTo_map (hf : v.VanishesTo f d) : w.VanishesTo (r.map A B f) d := by
  intro x y le hd
  rw [← h.windowMap_map (neg_add_cancel y) (neg_add_cancel x),
    hf (neg_le_neg le) (by linarith), windowMap_zero]

lemma capturesLoss_map (hf : (R.η.map f).IsIso) (hd : 0 ≤ d) :
    w.CapturesLoss (r.map A B f) d ↔ v.CapturesLoss f d := by
  rw [Place.CapturesLoss, h.kerDeg_map (neg_add_cancel d) (neg_add_cancel 0) A B hf,
    loss, v.kerDeg_eq_iff hf (neg_le_neg hd), v.capturesLoss_iff hf hd]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
