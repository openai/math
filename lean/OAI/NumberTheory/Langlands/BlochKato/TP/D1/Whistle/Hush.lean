module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Twirl

/-!
# Suppressing wind at bad places
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]

namespace Whistle
variable {S : Finset (Place ℚ)} {k c : ℝ} {f : Flint K} {g : Gauge K} {l h H : ℝ}
    (w : Whistle S k c f g l h H)
    {x y : ℕ}

lemma hushguard (v : w.Shore) (bad : v.val ∈ S) (n : x ≠ y)
    {R : Type} [Ring R] {A : Fabric R (Paint K)} (ch : A.Chord) :
    A.Guard (insert (w.reef x v) (Curl.cuts x y f g))
      (mark y (freshPole K v.val (g.δ/2))) := by
  have sub : ({seam y x g.F.flip, w.reef x v} : Set _) ⊆ insert (w.reef x v) (Curl.cuts x y f g) :=
    Set.insert_subset
      (Set.mem_insert_of_mem _ ((Set.subset_insert (f.mark x y) _)
        (g.sub x y ∅ (Set.mem_singleton _)))) (by simp)
  apply (A.covers_subset sub).guard
  refine ch n.symm w.sash.flip.nonneg (lo := -h) (sub_nonneg.mpr w.sash.lo_hi) ?_
    w.sash.flip.le v.val (by norm_num : (0:ℝ) < 1/2) (by norm_num) w.depth_pos.le (w.hush _ bad) ?_
  · intro z p
    rw [show -h + (h-l) = -l by ring]
    exact w.sash.flip.span z p.ne'
  · rw [neg_neg,show (1:ℝ)-1/2=1/2 by norm_num]
    exact w.still

variable {E : Point} {D : Day K E}

include w

lemma half (y) : toll K S y (g.δ/2) ≤ g.fee S y :=
  toll_mono y (half_le_self w.toGlare.pos.le)

lemma bad_note (n : x ≠ y) (v : w.Shore) (bad : v.val ∈ S)
    (m : ℕ) (ch : ((D.bulb y g.δ).F m).Chord)
    (disc : ∃ o, Fabric.Op.pay o (w.half y) = (g.arrow S x y D c ∅).op m)
    (pos : 0 < k) :
    w.OnNote pos D x y v m := by
  obtain ⟨o,e⟩ := disc
  unfold OnNote
  rw [note, noteAt_zero _ bad, zero_smul,
    Curl.op,Fabric.Op.cut_comp,Fabric.Op.cut_cut,← e,Fabric.Op.cut,Fabric.Op.restrict_pay,
    (w.hushguard v bad n ch).pay_zero _,Fabric.Op.zero_comp]
  change tack K y _ + tack K y _ ≤ tack K y _
  rw [← map_add,tack_le_tack]
  intro z
  change Pixel.stamp S (g.δ/2) z + g.δ/2 * Pin.base v.val z ≤ _
  by_cases t : z.rational = v.val
  · simp [t,bad,Pixel.stamp_apply]
  · simp [t,Pixel.stamp_apply]
    split <;> linarith [w.toGlare.pos]

end Whistle

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
