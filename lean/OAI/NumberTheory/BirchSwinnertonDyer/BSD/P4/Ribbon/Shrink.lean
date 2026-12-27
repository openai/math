module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TimeClip

/-!
# Shrink with spectators
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory Limits P2 Time
variable {C : Context} {X X' Y Y' : Ribbon} {D : C.R.Rect}

namespace More

variable (h : More C X D Y) (h' : More C X' D Y') {s : Set (ℝ → ℝ)}
include h

lemma times : Y.times = X.times := by rw [Ribbon.times,Ribbon.times,h.star]

lemma short_iff {ℓ : ℝ} : Y.Short ℓ ↔ X.Short ℓ := by
  unfold Ribbon.Short
  rw [h.leaves,h.star]

lemma shortAt {p} (hp : X.ShortAt p) : Y.ShortAt p := h.short_iff.mpr hp

include h'

lemma shrink (g : X.Shrink X') : Y.Shrink Y' where
  face := by rw [h.star, h'.star, g.face]
  root := by rw [h.root, h'.root, g.root]
  base := funext fun i => by rw [h.base, h'.base, g.base]
  coeff := by rw [h.coeff, h'.coeff, g.coeff]
  scale := by rw [h.scale, h'.scale, g.scale]
  spoke := by rw [h.leaves, h.star, h'.star]; exact g.spoke

lemma shrink_iff : Y.Shrink Y' ↔ X.Shrink X' := by
  refine ⟨fun g => ?_, h.shrink h'⟩
  exact {
    face := by rw [← h.star, ← h'.star, g.face]
    root := by rw [← h.root, ← h'.root, g.root]
    base := funext fun i =>
      add_right_cancel ((h.base i).symm.trans ((congrFun g.base i).trans (h'.base i)))
    coeff := by rw [← h.coeff, ← h'.coeff, g.coeff]
    scale := by rw [← h.scale, ← h'.scale, g.scale]
    spoke := by rw [← h.leaves, ← h.star, ← h'.star]; exact g.spoke }

lemma clip (g : X.Clip X' s) : Y.Clip Y' s where
  toShrink := h.shrink h' g.toShrink
  sector := by rw [h.star]; exact g.sector
  plateau := by rw [h.times, h.leaves, h.star, h'.star]; exact g.plateau

lemma clip_iff : Y.Clip Y' s ↔ X.Clip X' s := by
  refine ⟨fun g => ⟨(h.shrink_iff h').mp g.toShrink, ?_, ?_⟩, h.clip h'⟩
  · rw [← h.star]; exact g.sector
  · rw [← h.times, ← h.leaves, ← h.star, ← h'.star]; exact g.plateau

end More

lemma Shrink.crop (g : X.Shrink X') (C s) :
    (X.crop C s).Shrink (X'.crop C s) :=
  ⟨g.face, g.root, funext fun i => by classical rw [base_crop,base_crop,g.base],
    g.coeff, g.scale, g.spoke⟩

lemma Clip.crop {s} (g : X.Clip X' s) (C t) :
    (X.crop C t).Clip (X'.crop C t) s :=
  ⟨g.toShrink.crop C t, g.sector, g.plateau⟩

lemma Shrink.fringe (g : X.Shrink X') (hx : X.Valid C) (hx' : X'.Valid C) (s) :
    X.fringe C s = X'.fringe C s := by
  refine Box.ext fun i => ?_
  by_cases hi : i ∈ s
  · rw [fringe_mem _ _ hi, fringe_mem _ _ hi]
  · rw [hx.fringe_notMem hi, hx'.fringe_notMem hi, g.base]

namespace More
variable (h : More C X D Y) (h' : More C X' D Y') {p : Nat.Primes} {s : Set (ℝ → ℝ)}
include h

lemma after_shrink (g : Y.Shrink Y') (hy' : Y'.Valid C) :
    More C (Y'.crop C (X.axes C)) D Y' := by
  have hs : (Y'.star.face : Set ℝ) ⊆ X.axes C := by
    rw [← g.face, h.star]
    exact fun _ => Or.inl
  simpa only [← g.fringe h.tgt hy', h.fringe (fun _ => id) h.disjoint]
    using hy'.more hs

end More
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
