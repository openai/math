module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Stage
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.CategoryTheory.Langlands.FBWin

/-! # Limits on a frame -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low

variable [Wires.ExtensionKit.{0,0}]
  {B D : Cloud} [B.Central] [D.Central] {I : Type}

namespace Frame

open CategoryTheory.Langlands

variable {S : Stage D} {R : Stage B} {U : UFrame I} {f : I → TFun D.N B.N}
  (G : Frame S R U f) {d : ℝ} {X : D.N} (p q : Raw R f d X)

lemma gap_lim :
    Tendsto (fun i => gap (p i) (q i)) U.f (𝓝 (gap (G.stitch p) (G.stitch q))) := by
  rw [gap, ← G.inf]
  exact (G.length p).sub (G.length _)

lemma dist_lim :
    Tendsto (fun i => dist (p i) (q i)) U.f (𝓝 (dist (G.stitch p) (G.stitch q))) :=
  (G.gap_lim p q).add (G.gap_lim q p)

include G in
lemma rank_lim (X : D.N) :
    Tendsto (fun i => rank R.F (f i X)) U.f (𝓝 (rank S.F X)) := by
  have h := G.length (⊤ : Raw R f 1 X)
  rw [G.top, Length.sb_top] at h
  exact h.congr (fun i => (len R.C).sb_top _)

lemma eq_iff :
    G.stitch p = G.stitch q ↔ Tendsto (fun i => dist (p i) (q i)) U.f (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ G.dist_lim p q, tendsto_nhds_unique (G.dist_lim p q)⟩

lemma tau_push (s) :
    G.stitch (fun i => (tau s _).push (p i)) = (tau s _).push (G.stitch p) := by
  rcases le_total s 0 with h|h
  · simp only [tau_nonpos h, Mor.aid_push]
  have le := sub_le_self d h
  simpa only [← Mor.seq_push, down_up, sub_sub_cancel] using
    (G.up_push le _).trans (congrArg _ (G.down_push le p))

lemma tau_pull (s) :
    G.stitch (fun i => (tau s _).pull (p i)) = (tau s _).pull (G.stitch p) := by
  rcases le_total s 0 with h|h
  · simp only [tau_nonpos h, Mor.aid_pull]
  have le := sub_le_self d h
  simpa only [← Mor.seq_pull, down_up, sub_sub_cancel] using
    (G.down_pull le _).trans (congrArg _ (G.up_pull le p))

end Frame
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
