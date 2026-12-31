module

public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.Param
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.Analysis.AsymptoticField.StandardScale.Elem
public import OAI.Analysis.AsymptoticField.Patches
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic


@[expose] public noncomputable section
open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Feather

open Analysis.AsymptoticField Set Filter
open scoped Topology FastCol

variable [Scale]

/-! ## A regular positive part -/

section
variable {x : 𝓡}

/-- Positive part with a smooth ramp of slope in `[0,1]`. -/
def spill (x : 𝓡) : 𝓡 := intervalIntegral 0 x cstep

private theorem cstepNI {S} : NearlyInternalOn cstep S :=
  regular_cstep.ni.mono (subset_univ S)

theorem spill_zero (hx : x ≤ 0) : spill x = 0 := by
  apply intervalIntegral_eq_zero_of_uIcc
  rw [uIcc_of_ge hx]
  exact fun _ h => cstep_zero_of_nonpos h.2

theorem spill_nonneg (x) : 0 ≤ spill x := by
  rcases le_total x 0 with h | h
  · rw [spill_zero h]
  · exact intervalIntegral_nonneg h cstepNI fun _ _ => cstep_nonneg _

theorem spill_le (hx : 0 ≤ x) : spill x ≤ x := by
  refine (intervalIntegral_mono hx cstepNI (.const 1) (fun _ _ => cstep_le_one _)).trans ?_
  rw [intervalIntegral_const, sub_zero, smul_eq_mul, mul_one]

theorem le_spill (x) : x - 1 ≤ spill x := by
  rcases le_total x 1 with h | h
  · exact (sub_nonpos.mpr h).trans (spill_nonneg x)
  have e : intervalIntegral 1 x cstep = x - 1 := by
    rw [intervalIntegral_congr (g := fun _ => 1), intervalIntegral_const, smul_eq_mul, mul_one]
    rw [uIcc_of_le h]
    exact fun _ ht => cstep_one_of_one_le ht.1
  unfold spill
  rw [← intervalIntegral_add_adjacent (b := 1) cstepNI cstepNI, e]
  exact le_add_of_nonneg_left (spill_nonneg _)

theorem regular_spill : Regular spill := regular_intervalIntegral_right regular_cstep 0

theorem hasDerivAt_spill (x) : HasDerivAt spill (cstep x) x :=
  hasDerivAt_intervalIntegral cstepNI 0 x

theorem cjet_spill (hx : ‖x‖ ≤ 1) : JetBound {v | ‖v‖ ≤ 1} spill x 1 := by
  refine .of_deriv (regular_spill.regAt univ_mem) (cjet_cstep x)
    (Eventually.of_forall hasDerivAt_spill) ?_ ?_
  · rcases le_total 0 x with h | h
    · exact (norm_mono (spill_nonneg _) (spill_le h)).trans hx
    rw [spill_zero h, norm_zero]
    exact zero_le_one
  · exact fun v hv => (mul_one _).trans_le hv

/-- Soft low-speed floor. At and below this floor we freeze the gain;
we never use the floor in wide day. -/
def low : 𝓡 := cpowN 0.02

theorem low_pos : 0 < low := cpowN_pos _
theorem norm_low : ‖low‖ = Real.exp 0.02 := norm_cpowN _
theorem one_lt_norm_low : 1 < ‖low‖ := by
  rw [norm_low, Real.one_lt_exp_iff]
  norm_num

def startClip (x : 𝓡) : 𝓡 := 2 - x * low⁻¹
def clip (x : 𝓡) : 𝓡 := x + low * spill (startClip x)

theorem le_clip (x) : x ≤ clip x :=
  le_add_of_nonneg_right (mul_nonneg low_pos.le (spill_nonneg _))

private theorem startClip_mul (x) : low * startClip x = 2 * low - x := by
  rw [startClip, mul_sub, mul_comm low 2, mul_left_comm low x, mul_inv_cancel₀ low_pos.ne', mul_one]

theorem low_le_clip (x) : low ≤ clip x := by
  have h := mul_le_mul_of_nonneg_left (le_spill (startClip x)) low_pos.le
  rw [mul_sub, startClip_mul, mul_one, sub_right_comm, two_mul, add_sub_cancel_right] at h
  exact sub_le_iff_le_add'.mp h

theorem clip_pos (x) : 0 < clip x := low_pos.trans_le (low_le_clip x)

theorem clip_eq (h : 2 * low ≤ x) : clip x = x := by
  have hn : startClip x ≤ 0 := (mul_le_mul_iff_right₀ low_pos).mp
    (by rw [startClip_mul, mul_zero]; exact sub_nonpos.mpr h)
  rw [clip, spill_zero hn, mul_zero, add_zero]

theorem regular_clip : Regular clip :=
  RegularOn.id.add ((RegularOn.const _).mul (regular_spill.after (by unfold startClip; fun_prop)))

theorem clip_deriv (x) : HasDerivAt clip (1 - cstep (startClip x)) x := by
  have h : HasDerivAt startClip (-low⁻¹) x := by
    simpa only [one_mul, zero_sub] using!
      ((hasDerivAt_const x 2).sub ((hasDerivAt_id' x).mul_const low⁻¹))
  have d := (hasDerivAt_id' x).add (((hasDerivAt_spill _).comp x h).const_mul low)
  rw [mul_left_comm low, mul_neg, mul_inv_cancel₀ low_pos.ne', mul_neg, mul_one] at d
  exact d

theorem norm_clip_le (x) : ‖clip x‖ ≤ max ‖low‖ ‖x‖ := by
  rcases le_total x (2 * low) with h | h
  · apply le_max_of_le_left
    have hn : 0 ≤ startClip x := (mul_le_mul_iff_right₀ low_pos).mp
      (by rw [mul_zero, startClip_mul]; exact sub_nonneg.mpr h)
    have h := mul_le_mul_of_nonneg_left (spill_le hn) low_pos.le
    rw [startClip_mul] at h
    apply (norm_mono (clip_pos _).le (le_sub_iff_add_le'.mp h)).trans
    rw [norm_mul, norm_ofNat_col, one_mul]
  rw [clip_eq h]
  exact le_max_right ..

theorem norm_clip (hx : 0 ≤ x) : ‖clip x‖ = max ‖low‖ ‖x‖ :=
  (norm_clip_le x).antisymm (max_le (norm_mono low_pos.le (low_le_clip _))
    (norm_mono hx (le_clip _)))

theorem eventually_clip_eq (hx : 0 ≤ x) (h : ‖low‖ < ‖x‖) :
    clip =ᶠ[𝓝 x] fun y => y := by
  have hm : 2 * low < x := lt_of_not_ge fun he =>
    h.not_ge ((norm_mono hx he).trans (by rw [norm_mul, norm_ofNat_col, one_mul]))
  filter_upwards [lt_mem_nhds hm] with y hy using clip_eq hy.le

theorem cjet_clip (hx : 0 ≤ x) :
    JetBound {v | ‖v‖ ≤ max 1 ‖x‖} clip x ‖clip x‖ := by
  rw [norm_clip hx]
  let Q := {v : 𝓡 | ‖v‖ ≤ max 1 ‖x‖}
  have ji : JetBound Q (fun y => y) x (max ‖low‖ ‖x‖) := .id (le_max_right ..) fun _ hv =>
    le_trans hv (max_le_max_right _ one_lt_norm_low.le)
  rcases lt_or_ge ‖low‖ ‖x‖ with h | h
  · exact ji.congr (eventually_clip_eq hx h)
  rw [max_eq_left h] at ji ⊢
  have j : JetBound Q startClip x 1 := ((JetBound.const 2).sub (ji.mul (.const low⁻¹))).mono
    (max_le (norm_ofNat_col 2).le
      (by rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr low_pos.ne')]))
  exact (ji.add ((JetBound.const low).mul ((cjet_spill j.norm).comp_ball j))).mono
    (by rw [mul_one, max_self])

end

/-! ## Safe shoulders of a log-speed gap -/

variable [Selected]

def center (k : 𝓡) := grid.origin + k * grid.pitch
def count (s : 𝓡) := (s - grid.origin) / grid.pitch
def cell (s : 𝓡) := cfloor (count s)
def brim : 𝓡 := 10000 + 1

/-- Left, right tags for interpolation. -/
def left (k s) := s - spill (s - (center k + brim))

def right (k s) := s + spill (center (k + 1) - brim - s)

/-- Closed interval from one grid center to the next. -/
structure Gap (k s : 𝓡) : Prop where
  whole : k ∈ cInt
  lo : center k ≤ s
  hi : s ≤ center (k + 1)

/-- Reasonable log-speed range. -/
structure Band (s : 𝓡) : Prop where
  ok : ExpOK s
  fast : 1 < ‖cexp s‖
  bound : ‖cexp s‖ ≤ grid.top

/-- Safe tag for interpolation. -/
structure Tag (s r : 𝓡) : Prop where
  ok : ExpOK r
  size : ‖cexp r‖ = ‖cexp s‖
  safe : grid.Safe (cexp r)

variable {k s r : 𝓡}

theorem gap_mk (hw : k ∈ cInt) (hs : count s ∈ Icc k (k + 1)) : Gap k s :=
  ⟨hw, le_sub_iff_add_le'.mp ((le_div_iff₀ grid.pitch_pos).mp hs.1),
    sub_le_iff_le_add'.mp ((div_le_iff₀ grid.pitch_pos).mp hs.2)⟩

theorem gap (s) : Gap (cell s) s :=
  gap_mk (cfloor_mem _) ⟨cfloor_le _, (lt_cfloor_add_one _).le⟩

theorem center_count (s) : center (count s) = s := by
  rw [center, count, div_mul_cancel₀ _ grid.pitch_pos.ne', add_sub_cancel]

theorem center_step (k) : center (k + 1) - center k = grid.pitch := by
  unfold center
  rw [add_mul, one_mul, ← add_assoc, add_sub_cancel_left]

omit [Selected] in
theorem brim_pos : 0 < brim := add_pos (by norm_num) zero_lt_one

theorem left_le (k s) : left k s ≤ s := sub_le_self _ (spill_nonneg _)

theorem le_right (k s) : s ≤ right k s := le_add_of_nonneg_right (spill_nonneg _)

theorem left_eq (h : s ≤ center k + brim) : left k s = s := by
  rw [left, spill_zero (sub_nonpos.mpr h), sub_zero]

theorem right_eq (h : center (k + 1) - brim ≤ s) : right k s = s := by
  rw [right, spill_zero (sub_nonpos.mpr h), add_zero]

theorem Gap.left_lo (h : Gap k s) : center k ≤ left k s := by
  rcases le_total s (center k + brim) with h' | h'
  · rw [left_eq h']; exact h.lo
  exact le_sub_comm.mp ((spill_le (sub_nonneg.mpr h')).trans
    (sub_le_sub_left (le_add_of_nonneg_right brim_pos.le) _))

theorem Gap.right_hi (h : Gap k s) : right k s ≤ center (k + 1) := by
  rcases le_total (center (k + 1) - brim) s with h' | h'
  · rw [right_eq h']; exact h.hi
  exact le_sub_iff_add_le'.mp ((spill_le (sub_nonneg.mpr h')).trans
    (sub_le_sub_right (sub_le_self _ brim_pos.le) _))

theorem left_hi (k s) : left k s - center k ≤ brim + 1 := by
  rw [left, sub_le_iff_le_add', sub_le_comm, ← add_assoc, ← sub_sub]
  exact le_spill _

theorem right_lo (k s) : center (k + 1) - right k s ≤ brim + 1 := by
  rw [right, sub_le_comm, ← sub_sub, ← sub_le_iff_le_add', sub_right_comm]
  exact le_spill _

theorem pitch_lower : clog clogN ≺ₐ grid.pitch := by
  ctrop [grid.pitch_lower, clog_clogN_archLT (s := 0.125) (by norm_num)]

theorem pitch_upper : grid.pitch ≺ₐ clogN := by ctrop [grid.pitch_upper]

theorem gap_size (k s) :
    grid.pitch ≼ₐ right k s - left k s := by
  have h : grid.pitch ≤ (right k s - left k s) + ((brim + 1) + (brim + 1)) := by
    rw [← center_step k, ← sub_le_iff_le_add', sub_sub_sub_comm]
    rw [sub_eq_add_neg _ (center k - _), neg_sub]
    exact add_le_add (right_lo ..) (left_hi ..)
  unfold brim at h
  ctrop [h, grid.pitch_pos, pitch_lower, one_archLT_clog_clogN]

theorem gap_large (k s) : clog clogN ≺ₐ right k s - left k s := by
  ctrop [pitch_lower, gap_size k s]

theorem gap_one (k s) : 1 ≤ right k s - left k s := by
  have h := sub_nonneg.mpr ((left_le k s).trans (le_right k s))
  ctrop [gap_large k s, one_archLT_clog_clogN, h]

theorem gap_pos (k s) : 0 < right k s - left k s :=
  zero_lt_one.trans_le (gap_one ..)

theorem Band.pos (h : Band s) : 0 < cexp s :=
  lt_of_le_of_ne' (cexp_nonneg _) (norm_pos_iff.mp (zero_lt_one.trans h.fast))

theorem Band.log (h : Band s) : clog (cexp s) = s :=
  clog_cexp_of_ne_zero h.ok h.pos.ne'

theorem Band.unit (h : Band s) : ‖s‖ ≤ 1 := h.log ▸ norm_clog_le _

theorem Tag.log (h : Tag s r) : clog (cexp r) = r :=
  clog_cexp_of_ne_zero h.ok h.safe.pos.ne'

theorem Tag.unit (h : Tag s r) : ‖r‖ ≤ 1 := h.log ▸ norm_clog_le _

theorem Band.tag (h : Band s) (hd : |r - s| ≤ grid.pitch)
    {z} (hz : grid.Center z) (hc : r - z ≺ₐ jump) : Tag s r := by
  have hs : s ≼ₐ clogN := h.log ▸ av_clog_arch _
  have ht : r - s ≺ₐ clogN := by ctrop [hd, pitch_upper]
  have hr : r ≼ₐ clogN := by ctrop [hs, ht]
  have ho := exp_ok_of_arch hr
  have hp := cexp_pos ho (exp_ok_of_arch (by ctrop [hr]))
  have he := clog_cexp_of_ne_zero ho hp.ne'
  have hn : ‖cexp r‖ = ‖cexp s‖ := by
    rw [eq_comm, norm_eq_iff_clog h.pos hp, h.log, he]
    exact ht
  exact ⟨ho, hn, hp, hn.symm ▸ h.fast, hn.symm ▸ h.bound, z, hz, by rwa [he]⟩

theorem Gap.tag_left (g : Gap k s) (h : Band s) : Tag s (left k s) := by
  apply h.tag _ (z := center k) ⟨k, g.whole, rfl⟩
  · have q := left_hi k s
    unfold brim at q
    unfold jump
    ctrop [q, sub_nonneg.mpr g.left_lo]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (left_le ..)), ← center_step k]
    exact sub_le_sub g.hi g.left_lo

theorem Gap.tag_right (g : Gap k s) (h : Band s) : Tag s (right k s) := by
  apply h.tag _ (z := center (k + 1)) ⟨k + 1, add_mem g.whole (one_mem _), rfl⟩
  · have q := right_lo k s
    unfold brim at q
    rw [← neg_sub]
    unfold jump
    ctrop [q, sub_nonneg.mpr g.right_hi]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_right ..)), ← center_step k]
    exact sub_le_sub g.right_hi g.lo

theorem Gap.separated (g : Gap k s) (h : Band s) :
    cexp (left k s) ≺ₚ cexp (right k s) := by
  have a := g.tag_left h
  have b := g.tag_right h
  rw [polyLogLT_iff_clog a.safe.pos b.safe.pos, a.log, b.log]
  exact ⟨sub_pos.mp (gap_pos ..), gap_large k s⟩

/-! ## Tag jets and edge matching -/

omit [Selected] in section

theorem unit_brim : ‖brim‖ ≤ 1 := um_add (norm_ofNat_col _).le norm_one.le

abbrev capOne := {v : 𝓡 | ‖v‖ ≤ 1}

end

theorem Gap.norm_gap (g : Gap k s) (h : Band s) :
    ‖right k s - left k s‖ = 1 :=
  (um_sub (g.tag_right h).unit (g.tag_left h).unit).antisymm
    (norm_one.symm.trans_le (norm_mono zero_le_one (gap_one ..)))

theorem pitch_unit : ‖grid.pitch‖ ≤ 1 := by
  have h : VScale.arch.le grid.pitch clogN := by
    change grid.pitch ≼ₐ clogN
    ctrop [pitch_upper]
  exact h.norm.trans_eq norm_clogN

theorem Band.jet (h : Band s) : JetBound capOne (fun y => y) s 1 :=
  .id h.unit (fun _ => id)

theorem Gap.jet_left (g : Gap k s) (h : Band s) : JetBound capOne (left k) s 1 := by
  have u : ‖center k‖ ≤ 1 := by
    rw [← sub_sub_self s (center k)]
    exact um_sub h.unit ((norm_mono (sub_nonneg.mpr g.lo)
      ((sub_le_sub_right g.hi _).trans_eq (center_step _))).trans pitch_unit)
  have j := (h.jet.sub (.const (center k + brim))).mono (max_le le_rfl (um_add u unit_brim))
  exact (h.jet.sub ((cjet_spill j.norm).comp_ball
    (f := fun y => y - (center k + brim)) j)).mono (max_self _).le

theorem Gap.jet_right (g : Gap k s) (h : Band s) : JetBound capOne (right k) s 1 := by
  have u : ‖center (k + 1)‖ ≤ 1 := by
    rw [← sub_add_cancel (center (k + 1)) s]
    exact um_add ((norm_mono (sub_nonneg.mpr g.hi)
      ((sub_le_sub_left g.lo _).trans_eq (center_step _))).trans pitch_unit) h.unit
  have j := ((JetBound.const (center (k + 1) - brim)).sub h.jet).mono
    (max_le (um_sub u unit_brim) le_rfl)
  exact (h.jet.add ((cjet_spill j.norm).comp_ball j)).mono (max_self _).le

def leftD (k s) := 1 - cstep (s - (center k + brim))
def rightD (k s) := 1 - cstep (center (k + 1) - brim - s)

theorem leftD_mem (k s) : leftD k s ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (cstep_le_one _), sub_le_self _ (cstep_nonneg _)⟩
theorem rightD_mem (k s) : rightD k s ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (cstep_le_one _), sub_le_self _ (cstep_nonneg _)⟩

theorem leftD_spec (k s) : HasDerivAt (left k) (leftD k s) s := by
  have i := hasDerivAt_id' s
  have d := i.sub ((hasDerivAt_spill _).comp s (i.sub_const (center k + brim)))
  rw [mul_one] at d
  exact d

theorem rightD_spec (k s) : HasDerivAt (right k) (rightD k s) s := by
  have i := hasDerivAt_id' s
  have d := i.add ((hasDerivAt_spill _).comp s (i.const_sub (center (k + 1) - brim)))
  rw [mul_neg, mul_one] at d
  exact d

theorem left_regular : Regular (fun z : 𝓡 × 𝓡 => left z.2 z.1) := by
  unfold left center
  apply RegularOn.id.fst.sub
  exact regular_spill.after (by fun_prop)

theorem right_regular : Regular (fun z : 𝓡 × 𝓡 => right z.2 z.1) := by
  unfold right center
  apply RegularOn.id.fst.add
  exact regular_spill.after (by fun_prop)

theorem count_regular : Regular count := by
  unfold count
  simp only [div_eq_mul_inv]
  fun_prop

theorem seam (s) : ∀ᶠ z in 𝓝 s,
    left (count s) z = z ∧ right (count s - 1) z = z := by
  filter_upwards [Ioo_mem_nhds (sub_lt_self s brim_pos) (lt_add_of_pos_right s brim_pos)]
    with z hz
  exact ⟨left_eq (by rw [center_count]; exact hz.2.le),
    right_eq (by rw [sub_add_cancel, center_count]; exact hz.1.le)⟩

def Deep (s : 𝓡) : Prop :=
  ∃ m ∈ cInt, s ∈ Ioo (center m - brim) (center m + brim)

theorem Deep.nhds (h : Deep s) : ∀ᶠ z in 𝓝 s, Deep z := by
  obtain ⟨m, hm, hs⟩ := h
  exact (isOpen_Ioo.eventually_mem hs).mono fun _ hz => ⟨m, hm, hz⟩

theorem Deep.eq (h : Deep s) (wk : k ∈ cInt) :
    left k s = s ∨ right k s = s := by
  have mono : Monotone center := fun _ _ hlt =>
    add_le_add_right (mul_le_mul_of_nonneg_right hlt grid.pitch_pos.le) _
  obtain ⟨m, wm, hs⟩ := h
  rcases lt_or_ge m (k + 1) with l | l
  · have e := (cInt_lt_succ_iff wm wk).mp l
    exact .inl (left_eq (hs.2.le.trans (add_le_add_left (mono e) _)))
  exact .inr (right_eq ((sub_le_sub_right (mono l) _).trans hs.1.le))

theorem deep_cbar
    (h : |cbar grid.pitch (s - grid.origin)| ≤ 10000) : Deep s := by
  have h' : |cbar grid.pitch (s - grid.origin)| < brim :=
    h.trans_lt (lt_add_one _)
  rw [cbar, ite_eq_left grid.pitch_pos, sub_sub] at h'
  obtain ⟨l, r⟩ := abs_sub_lt_iff.mp h'
  exact ⟨_, cfloor_mem _, sub_lt_comm.mp r, sub_lt_iff_lt_add'.mp l⟩

end OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Feather
