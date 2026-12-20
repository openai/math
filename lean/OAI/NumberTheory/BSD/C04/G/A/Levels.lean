module

public import OAI.NumberTheory.BSD.C04.G.A.Cases
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Direct.Restr

/-!
Two ways to compare levels: rank-support estimates for predictions (before
lifting), and restricted gap estimates for area bounds (after lifting).
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Move

open HeckeWeil.AR Set MeasureTheory


section
variable {X : Type*} [Flags X] {f g : X} {U V : Obj X}

private lemma carrier (hf : InCap 0 1 f)
    (hu : ∀ t, 0 < t → cut f t ≤ U) : f ≤ ind U := by
  apply le_iff_cut.mpr
  intro t
  rw [cut_ind]
  split_ifs with h k
  · exact le_top
  · exact hu t (not_le.mp h)
  · exact (hf.cut_bot (not_le.mp k)).le

variable [CutTheory X]

lemma pair_bound_level {a : ℝ}
    (hf : InCap 0 1 f) (hg : InCap 0 1 g)
    (ha : 0 < a) (cov : ∀ t, 0 < t → cut g t ≤ cut f a) :
    a * len g ≤ pair f g := by
  let U := cut f a
  have h := pair_mono_diff (ind_le_one U) (carrier hg cov)
  rw [pair_anchor_left, pair_anchor_left, pair_ind, inf_idem, len_ind] at h
  have cmp : dil a (ind U) ≤ f := (dil_ind_le ha (by simpa using hf.1)).mpr le_rfl
  apply le_trans _ (pair_mono_left cmp (by simpa using hg.1))
  rw [pair_dil_left ha.le]
  cash only [ha, h]

lemma pair_disjoint (hf : InCap 0 1 f) (hg : InCap 0 1 g) (dis : Disjoint U V)
    (hu : ∀ t, 0 < t → cut f t ≤ U)
    (hv : ∀ t, 0 < t → cut g t ≤ V) :
    pair f g ≤ 0 :=
  (pair_mono_left (carrier hf hu) (by simpa using hg.1)).trans
    ((pair_mono_right (ind_nonneg _) (carrier hg hv)).trans_eq
      (by rw [pair_ind, dis.eq_bot, len_bot]))
end

variable {L : Type*} [RankLat L]

lemma area_le_gap (V : L) (f g : ShaFiniteness.F L) {a b : ℝ} (hab : a ≤ b) :
    area V f a b - area V g a b ≤ gap (ShaFiniteness.restr V f) (ShaFiniteness.restr V g) := by
  have hi := @integrable_gap_cut _ inferInstance _ (ShaFiniteness.restr V f) (ShaFiniteness.restr V g)
  unfold area
  rw [← @integral_gap_cut _ inferInstance _ (ShaFiniteness.restr V f) (ShaFiniteness.restr V g),
    ← intervalIntegral.integral_sub (intArea V f a b) (intArea V g a b)]
  apply le_trans _ (setIntegral_le_integral (s := Ioc a b) hi
    (Filter.Eventually.of_forall fun _ => gap_nonneg ..))
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_mono_on hab ((intArea V f a b).sub (intArea V g a b)) hi.intervalIntegrable
  intro t _
  apply le_trans _ (sub_le_gap ..)
  rw [ShaFiniteness.cut_restr, ShaFiniteness.cut_restr]
  exact le_rfl

end OAI.NumberTheory.BSD.C04.G.Move
