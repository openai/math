module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunBasic
public import OAI.NumberTheory.Langlands.FlagScore
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.FlagSlice

/-!
# Solar interactions on finite chains

J on an ordered chain is linear in the ordered coefficients.
This follows at once from the aperture formula on bounded test
points, then density.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope.Valid

variable {L W : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W]
  [RoomAPI] [SunAPI] {R : Scope L W} (h : R.Valid) (w : PosReal)
  {n : ℕ} (C : FlagChain L n) {f : Fin n → ℝ}

/-- Flag in an aperture. -/
def viewFlag : FlagChain (R.Win w) n :=
  C.map _ (h.fm.color_mono w) (h.vf w).color_bot (h.vf w).color_top

theorem view_point (f) : R.view w (C.point f) = (h.viewFlag w C).point f := by
  ext t : 2
  rw [(h.vf w).ge, FlagChain.ge_point, FlagChain.ge_point]
  rfl

omit [RoomAPI] [SunAPI] in
private theorem pairing_point (hf : Antitone f) (z : Score2 L) :
    pairing (C.point f) z =
      ∑ i, f i * (pairing (Score2.ind (C.hi i)) z - pairing (Score2.ind (C.lo i)) z) := by
  simp only [Score2.pairing_eq, Score2.toScore_ind]
  rw [C.pair_point_left z hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Score.mean_slice z.l2.l1, Score.pair_comm z.toScore, Score.pair_comm z.toScore]

include h

private theorem J_point_win (hf : Antitone f) (p : R.Win w) :
    R.J (C.point f) p.val.val =
      ∑ i, f i * (R.J (.ind (C.hi i)) p.val.val - R.J (.ind (C.lo i)) p.val.val) := by
  simp_rw [(h.vf w).J_view, (h.vf w).ind]
  rw [h.view_point, pairing_point _ hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [viewFlag, FlagChain.hi_map, FlagChain.lo_map]
  ring

theorem J_point (hf : Antitone f) (p : R.Room) :
    R.J (C.point f) p = ∑ i, f i * (R.J (.ind (C.hi i)) p - R.J (.ind (C.lo i)) p) := by
  induction p using (dense_isScalarBound (0 : R.Room)).induction with
  | isClosed =>
    exact isClosed_eq (h.sf.lip_J_right _).continuous (continuous_finsetSum _ fun _ _ =>
      continuous_const.mul ((h.sf.lip_J_right _).continuous.sub (h.sf.lip_J_right _).continuous))
  | mem p hp =>
    obtain ⟨t,lb,ub⟩ := hp
    let w' : PosReal := ⟨max (t+t) 1, zero_lt_one.trans_le (le_max_right ..)⟩
    have high : shift p t ≤ shift (0 : R.Room) w' := by
      apply le_trans (shift_mono ub le_rfl)
      rw [shift_shift]
      exact shift_mono le_rfl (le_max_left ..)
    let z : R.Win w' := ⟨⟨shift p t, le_shift_iff.mpr lb, high⟩⟩
    have hz := h.J_point_win w' C hf z
    rw [show z.val.val = shift p t from rfl] at hz
    simp only [h.sf.J_shift, C.mean_point hf, Finset.mul_sum, Score2.toScore_ind, Score.mean_ind] at hz
    apply add_right_cancel
    refine hz.trans ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold FlagChain.mass
    ring

end Scope.Valid

end OAI.NumberTheory.Langlands.BlochKato.Section
