module

public import OAI.NumberTheory.Beal.Cyclic.Directions
public import OAI.NumberTheory.Beal.Cyclic.LocalInactive

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

namespace Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime] {s : Shape} {b : Bool}
  {w x z M : PadicAlgCl p} {F : Flag}

namespace TargetRow

theorem cross_eq (h : s.TargetRow w x b F M) (z : PadicAlgCl p) :
    M * F.cross (s.row w z) = s.det w * (z - x) := by
  rw [Flag.cross, row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc M,
    ← h.left, ← h.right]
  ring

theorem pivot_err (h : s.TargetRow w x b F M) (hw : s.Root w)
    {t : ℝ} (hz : JBound (z - x) t (t - 1)) :
    JBound (F.pivot (s.row w z) - M) t (t - 1) := by
  have he : F.pivot (s.row w z) - M =
      (z - x) * (-(F.β 1 : PadicAlgCl p) - s.vel w * F.β 0) := by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
      M * F.det_cast (R := PadicAlgCl p)
  have hi (i) : JBound (F.β i : PadicAlgCl p) 0 (0 - 1) :=
    (JBound.intCast _).mono le_rfl (by norm_num)
  have hv : JBound (s.vel w) 0 (0 - 1) :=
    hw.jet_vel.mono le_rfl (by linarith [s.vd_le p])
  have hr := hv.mul_loss (hi 0)
  rw [add_zero] at hr
  rw [he]
  simpa only [add_zero] using hz.mul_loss ((hi 1).neg.sub hr)

private theorem denom {P : PadicAlgCl p} {t r δ : ℝ}
    (h : Content M r δ) (he : JBound (P - M) t (t - 1)) (hr : r ≤ δ) (ht : δ < t) :
    JExact (M * P) (2*r) (2*r - 1) := by
  rw [show M * P = M^2 + M * (P - M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

theorem slope (h : s.TargetRow w x b F M) (hw : s.Root w)
    {m : ℝ} (hz : JBound (z - x) (m - s.wild p) (m - s.wild p - 1))
    (ht : s.vd p < m - s.wild p) :
    JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have hd := denom h.content (h.pivot_err hw hz) (s.vf_le p b) ht
  rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, h.cross_eq, mul_comm (s.det w)]
  exact (hz.mul_loss hw.jet_det.bound).div_loss hd

end TargetRow

private theorem active_slope (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1))
    (ht : s.vd p < m - s.wild p) (hne : z ^ s.n ≠ ε b) :
    s.corr w z = s.vf p b * log p ∧ ‖z ^ s.n - ε b‖ < 1 ∧
    ∃ F : Flag, s.penalty F = s.weightLog b ∧
      F.pivot (s.row w z) ≠ 0 ∧ F.cross (s.row w z) ≠ 0 ∧
      JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have ht' := (s.vd_nonneg p).trans_lt ht
  obtain ⟨x', F', M', h, hx⟩ := exists_near_target hw hz (sub_pos.mp ht')
  have hs := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt (h.pivot_err hw hx).val ((s.vf_le p b).trans_lt ht)
  have hu := (exact_target h.pow).val.add_of_lt hx.val ht'
  rw [add_sub_cancel] at hp hu
  refine ⟨?_, ?_, F', h.penalty, hp.ne, ?_, hs⟩
  · have hc := (hs.val.mono (s.depth_pos p b ht).le).mul hp.bound
    rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hc
    simpa using corr_eq hu hp hc
  · simpa using VExact.one.norm_lt hz.val (by linarith [s.wild_nonneg p])
  · intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm

end Shape

open Shape

theorem localBridge : LocalBridge := by
  intro s p q hq w z t g hw he _ h₁ h₂ h
  subst t
  change s.Witness hq w z g
  have hn (b : Bool) : z ^ s.n ≠ ε b := by cases b <;> assumption
  cases h with
  | inactive hz _ hg => exact witness_inactive hq hw h₁ hz hg
  | active b c d hz ht hc hd hd₀ hdc hg =>
    obtain ⟨hcorr, hcl, F, hσ, hp, hne, hs⟩ := active_slope hw hz ht (hn b)
    rw [← hσ] at hg
    exact Witness.mark hq hcorr (s.vf_le p.val b) F hp hne
      (hσ.ge.trans' (s.weightLog_nonneg b)) hd₀ hdc (hs.mono hc hd) hg b hcl
  | light b hz ht hg =>
    obtain ⟨hcorr, _, F, _, hp, _, hs⟩ := active_slope hw hz ht (hn b)
    rw [← sub_le_iff_le_add', le_min_iff] at hg
    exact Witness.zero hq hcorr (s.vf_le p.val b) F hp hg.1
      (hs.mono (s.depth_pos p.val b ht).le hg.2)

end OAI.NumberTheory.Beal.Cyclic
