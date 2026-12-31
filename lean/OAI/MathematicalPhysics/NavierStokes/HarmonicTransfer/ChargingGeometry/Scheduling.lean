module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.Patches
import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Schedule for the geodesic regime switch (Paper II A4.2)

Given two geometric programs (loop expansion and neck motion), we time
them by smooth clocks `disk, neck` (`Schedule`). The disk clock counts
log length expansion: `len` compares to its exponential (see `Timed`).

Outward from the join on either side, track

* duration gauge h (decreasing), with log-duration scale d = jump
* clock (increasing), with log-speed scale p = grid pitch, larger than d.

The clock runs as a smooth staircase against the index
r = -log(h) / d - 3. At each plateau center r (integer plus phase),
the clock is (p - d)r (unless clipped to fit the program). Phase is
chosen so these centers correspond to the given log-speed lattice:
for an exact grid speed V we want

    log V = p r + (3 - 1/8)d .

At that (unclipped) center, for disk-program expansion = exp(clock),
the speed indicator h V / expansion has log -d/8. This allows the
switch of regimes: very small at center, but already large a
quarter-step of r towards the join,
still within the plateau; i.e., the loop motion is at rest during
the transition window. We allow speed uncertainty small compared to
d on log scale.

We also need shrinkage of h at rests (see `rest` and use in `Dynamics`);
and quantitative control to keep the programs tame.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField Set Filter
open scoped Topology

variable [Scale]

public section

/-- Clock for a program of duration k. Quantitative jet control
in steps h/jump (the value itself bounded separately). -/
structure Tame (k : 𝓡) (κ : 𝓡 → 𝓡) : Prop where
  duration : k ≼ₐ clogN
  mem : ∀ t, κ t ∈ Icc 0 k
  reg : Regular κ
  jet : ∀ t, VJetOffset .arch (VScale.arch.ball (jump⁻¹ * h t)) κ t 1

lemma Tame.arch {k κ} (h : Tame k κ) (t : 𝓡) : κ t ≼ₐ clogN := by
  obtain ⟨hl, hu⟩ := h.mem t
  ctrop [hl, hu, h.duration]

/-- Input to the scheduling construction: lengths for the programs. -/
structure Schedule (G : Grid) where
  kd : 𝓡
  kn : 𝓡
  d_one : 1 ≤ kd
  n_one : 1 ≤ kn
  disk_bound : kd ≼ₐ clogN
  n_bound : kn ≼ₐ clogN
  d_large : G.top < ‖cexp kd‖

end

namespace Clockwork

variable {x y k : 𝓡}

abbrev Steps (a : 𝓡) : Set 𝓡 := VScale.arch.ball a

/-! ## Clockwork

### Smooth staircase -/

def stairPiece (p : 𝓡 × 𝓡) : 𝓡 :=
  p.2 + cstep (3 * (p.1 - p.2) - 1)

def stair (x : 𝓡) : 𝓡 :=
  stairPiece (x, cfloor x)

lemma flat_left (hx : k - 1 / 3 ≤ x) : stairPiece (x, k - 1) = k := by
  dsimp [stairPiece]
  rw [cstep_one_of_one_le (by tiny_linarith), sub_add_cancel]

lemma flat_right (hx : x ≤ k + 1 / 3) : stairPiece (x, k) = k := by
  dsimp [stairPiece]
  rw [cstep_zero_of_nonpos (by tiny_linarith), add_zero]

lemma stair_flat (hk : k ∈ cInt) (lo : k - 1 / 3 ≤ x) (hi : x ≤ k + 1 / 3) :
    stair x = k := by
  unfold stair
  rcases le_or_gt k x with h | h
  · rw [cfloor_eq_of_Ico hk ⟨h, by tiny_linarith⟩, flat_right hi]
  · rw [cfloor_eq_of_Ico (sub_mem hk (one_mem _)) ⟨by tiny_linarith, by tiny_linarith⟩,
      flat_left lo]

lemma stair_mem (x : 𝓡) : stair x ∈ Icc (cfloor x) (cfloor x + 1) :=
  ⟨le_add_of_nonneg_right (cstep_nonneg _), add_le_add le_rfl (cstep_le_one _)⟩

lemma mono_stair : Monotone stair := by
  intro x y h
  have : cfloor x ≤ cfloor y := (le_cfloor (cfloor_mem _)).mpr ((cfloor_le x).trans h)
  rcases this.lt_or_eq with h' | he
  · exact (stair_mem x).2.trans
      (((cInt_succ_le_iff (cfloor_mem _) (cfloor_mem _)).mpr h').trans (stair_mem y).1)
  · unfold stair stairPiece
    dsimp only
    rw [he]
    exact add_le_add le_rfl (monotone_cstep (by tiny_linarith))

lemma stair_seam (k : 𝓡) :
    ∀ᶠ x in 𝓝 k, stairPiece (x, k - 1) = stairPiece (x, k) := by
  filter_upwards [Ioo_mem_nhds (by tiny_linarith : k - 1 / 3 < k) (by tiny_linarith : k < k + 1 / 3)]
    with x hx
  rw [flat_left hx.1.le, flat_right hx.2.le]

lemma regular_stair : Regular stair :=
  RegularOn.id.floor_comp (by unfold stairPiece; fun_prop) isOpen_univ isOpen_univ
    (subset_univ _) (fun x _ _ => stair_seam x)

lemma jet_stair (x : 𝓡) : VJetOffset .arch (Steps 1) stair x 1 := by
  have he := eventually_floor_comp continuousAt_id (fun _ => stair_seam x)
  refine VJetOffset.congr ?_ he
  dsimp [stairPiece]
  apply (VJetOffset.const _).add
  apply VJet.offset
  apply VJetOffset.cstep
  refine VJetOffset.sub ?_ (.const _)
  have i : VJetOffset .arch (Steps 1) (fun y => y) x 1 := .id Subset.rfl
  exact ((i.sub (.const _)).const_smul _).mono (show _ ≼ₐ _ by ctrop)

/-! ### Smooth clamps -/

lemma jet_toe {a l : 𝓡} (h : l - a = 1) (x : 𝓡) :
    VJetOffset .arch (Steps 1) (ctoe a l) x 1 := by
  have p : a < l := by tiny_linarith
  have i : VJetOffset .arch (Steps 1) (fun y => y) x 1 := .id Subset.rfl
  rcases lt_or_ge x a with hl | hl
  · refine (VJetOffset.const a).congr ?_
    filter_upwards [gt_mem_nhds hl] with y hy using ctoe.left p hy.le
  rcases lt_or_ge l x with hu | hu
  · refine i.congr ?_
    filter_upwards [lt_mem_nhds hu] with y hy using ctoe.right p hy.le
  refine (VJetOffset.const _).add ?_
  have j := i.sub (.const a)
  have k := j.vjet (VScale.scalar.mpr (VScale.of_le _ (sub_nonneg.mpr hl) (by tiny_linarith)))
  simpa [cramp, h] using (j.cstep.mul k).offset

def clip (k : 𝓡) := cclip 0 1 (k - 1) k

lemma upper : k - 1 < k := sub_lt_self _ zero_lt_one

lemma jet_clip (k x : 𝓡) : VJetOffset .arch (Steps 1) (clip k) x 1 :=
  ((jet_toe (by tiny_linarith) _).comp (jet_toe (sub_zero _) x).neg.map).neg

/-- Smoothly protect the log against nonpositive time durations
(won't come into play until the program has stopped). -/
def duration := ctoe (budget / 2) budget

lemma lower : budget / 2 < budget := half_lt_self budget_pos

lemma duration_pos (x : 𝓡) : 0 < duration x :=
  (half_pos budget_pos).trans_le (ctoe.lower lower x)

/-! ### Clock formula -/

def index (x : 𝓡) : 𝓡 := jump⁻¹ * (-clog (duration x)) - 3

def phase (G : Grid) : 𝓡 := (G.origin - (3 * jump - jump / 8)) / G.pitch

def raw (G : Grid) (r : 𝓡) : 𝓡 :=
  (G.pitch - jump) * (phase G + stair (r - phase G))

def clock (G : Grid) (k x : 𝓡) : 𝓡 :=
  clip k (raw G (index x))

variable (G : Grid)

lemma clock_mem (hk : 1 ≤ k) (x : 𝓡) : clock G k x ∈ Icc 0 k :=
  cclip.mem zero_lt_one upper (zero_le_one.trans hk) _

lemma pitch_big : 1 ≤ G.pitch - jump := by
  rw [le_sub_iff_add_le]
  unfold jump
  ctrop [G.pitch_lower, G.pitch_pos]

lemma anti_index : Antitone index :=
  fun _ _ h => sub_le_sub
    (mul_le_mul_of_nonneg_left (neg_le_neg
      (clog_le_clog (duration_pos _) (ctoe.monotone lower h))) (inv_pos.mpr jump_pos).le) le_rfl

lemma anti_clock (k : 𝓡) : Antitone (clock G k) :=
  fun _ _ h => cclip.monotone zero_lt_one upper (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mono_stair (sub_le_sub (anti_index h) le_rfl)))
    (zero_le_one.trans (pitch_big G)))

lemma regular_index : Regular index :=
  ((RegularOn.const _).mul (((ctoe.reg _ _).clog (fun x _ => (duration_pos x).ne')).neg)).sub
    (.const _)

lemma regular_clock (k : 𝓡) : Regular (clock G k) := by
  have h := regular_stair.after (regular_index.sub (.const (phase G)))
  exact (cclip.reg _ _ _ _).after ((RegularOn.const _).mul ((RegularOn.const _).add h))

/-- Convert between log and index coordinates. -/
lemma index_eq (hx : budget ≤ x) : index x * jump + 3 * jump = -clog x := by
  rw [← add_mul, index, duration, ctoe.right lower hx, sub_add_cancel]
  field_simp [jump_pos.ne']

lemma index_small (hx : 1 / 20 ≤ x) : index x ≤ -1 := by
  have hb : budget ≤ x := le_trans (by ctrop [budget_small]) hx
  have hx' := budget_pos.trans_le hb
  have hh : - clog x ≤ 20 := by
    rw [← clog_inv]
    exact (clog_le_sub_one_of_pos (inv_pos.mpr hx')).trans
      ((sub_le_self _ zero_le_one).trans ((inv_le_comm₀ hx' (by norm_num)).mpr
        (by simpa [one_div] using hx)))
  have hj : 20 ≤ jump := by unfold jump; ctrop
  apply le_of_mul_le_mul_right _ jump_pos
  tiny_linarith [index_eq hb]

lemma clock_zero (hk : 1 ≤ k) (hx : 1 / 20 ≤ x) : clock G k x = 0 := by
  have ix := index_small hx
  apply cclip.left zero_lt_one upper (sub_nonneg.mpr hk)
  apply mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (pitch_big G))
  tiny_linarith only [ix, (stair_mem (index x - phase G)).2, cfloor_le (index x - phase G)]

lemma index_far : crpow clogN 0.91 ≤ index (3 * budget) - 1 := by
  have hb := index_eq (by tiny_linarith [budget_pos] : budget ≤ 3 * budget)
  rw [clog_mul (by norm_num) budget_pos.ne', clog_budget] at hb
  have hi : crpow clogN 0.91 * jump + 4 * jump + 2 ≤ crpow clogN 0.99 := by
    unfold jump; ctrop
  apply le_of_mul_le_mul_right _ jump_pos
  rw [sub_mul]
  tiny_linarith only [hb, hi, clog_le_sub_one_of_pos (by norm_num : (0 : 𝓡) < 3)]

lemma clock_top (hk : 1 ≤ k) (hu : k ≼ₐ clogN) (hx : x ≤ 3 * budget) :
    clock G k x = k := by
  have hm : crpow clogN 0.91 ≤ phase G + stair (index x - phase G) := by
    tiny_linarith only [index_far, anti_index hx, (stair_mem (index x - phase G)).1,
      lt_cfloor_add_one (index x - phase G)]
  apply cclip.right zero_lt_one upper hk
  have hp := zero_lt_one.trans_le (pitch_big G)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hp.le)
  unfold jump at *
  ctrop [hp, G.pitch_lower, hu]

/-- Center of a stair plateau. -/
def Center (r : 𝓡) : Prop := r - phase G ∈ cInt

lemma plateau {r : 𝓡} (hr : Center G r) (hx : index x ∈ Ioo (r - 1 / 3) (r + 1 / 3)) :
    ∀ᶠ u in 𝓝 x, clock G k u = clip k ((G.pitch - jump) * r) := by
  have hc : ContinuousAt index x :=
    regular_index.continuousOn.continuousAt univ_mem
  filter_upwards [hc (isOpen_Ioo.mem_nhds hx)] with u hu
  rw [mem_preimage, mem_Ioo] at hu
  have he : stair (index u - phase G) = r - phase G :=
    stair_flat hr (by tiny_linarith) (by tiny_linarith)
  rw [clock, raw, he, add_sub_cancel]

/-! ### Quantitative control

Say h measures duration, d = jump and p = pitch as in the intro.
For derivatives, time increments h/d map to log-duration increments
1/d and so to index increments 1/d², then to clock increments p/d²
(i.e., standard limited). We use jet calculus with this scaling
throughout the composition.
-/

lemma jet_index (hx : budget < x) :
    VJetOffset .arch (Steps (jump⁻¹ * x)) index x (jump⁻¹ * jump⁻¹) := by
  have j := (vjetOffset_clog (v := .arch) (budget_pos.trans hx).ne').shrink_ball
    (show jump⁻¹ ≼ₐ 1 by ctrop [one_small_jump])
  rw [mul_one] at j
  refine ((j.neg.const_smul jump⁻¹).sub (.const 3)).congr ?_
  filter_upwards [lt_mem_nhds hx] with u hu
  rw [index, duration, ctoe.right lower hu.le, smul_eq_mul]

lemma jet_raw (r : 𝓡) :
    VJetOffset .arch (Steps (jump⁻¹ * jump⁻¹)) (raw G) r 1 := by
  have i : VJetOffset .arch (Steps 1) (fun u => u) r 1 := .id Subset.rfl
  have s := (VJetOffset.const (phase G)).add ((jet_stair _).comp (i.sub (.const (phase G))).map)
  have j := (s.const_smul (G.pitch - jump)).shrink_ball
    (show jump⁻¹ * jump⁻¹ ≼ₐ 1 by ctrop [one_small_jump])
  rw [mul_one] at j
  exact j.mono (show _ ≼ₐ _ by unfold jump; ctrop [G.pitch_upper])

lemma jet_clock (hk : 1 ≤ k) (hu : k ≼ₐ clogN)
    (t : 𝓡) (hx : budget ≤ x → h t ≤ x) :
    VJetOffset .arch (Steps (jump⁻¹ * h t)) (clock G k) x 1 := by
  rcases lt_or_ge budget x with h' | h'
  · have j := (jet_clip k _).comp ((jet_raw G _).comp (jet_index h').map).map
    refine j.mono_set (fun d hd => (VScale.scalar (v := .arch)).mpr ?_)
    ctrop [(VScale.scalar (v := .arch)).mp hd, hx h'.le, h_pos t]
  · refine (VJetOffset.const k).congr ?_
    have : x < 3 * budget := by tiny_linarith [budget_pos]
    filter_upwards [gt_mem_nhds this] with u hu' using clock_top G hk hu hu'.le

lemma tame_clock (hk : 1 ≤ k) (hu : k ≼ₐ clogN)
    {f : 𝓡 → 𝓡} (reg : Regular f) (lo : ∀ t, budget ≤ f t → h t ≤ f t)
    (jet : ∀ t R, VJetOffset .arch (Steps R) f t R) :
    Tame k (fun t => clock G k (f t)) where
  duration := hu
  mem _ := clock_mem G hk _
  reg := (regular_clock G k).after reg
  jet t := (jet_clock G hk hu t (lo t)).comp (jet t _).map

end Clockwork

namespace Schedule

open Clockwork

/-! ## The programs -/

variable {G : Grid} (σ : Schedule G) {s t u r V W : 𝓡}

public section

def disk (t : 𝓡) := clock G σ.kd (diskH t)
def neck (t : 𝓡) := clock G σ.kn (neckH t)

lemma disk_ok : Tame σ.kd σ.disk :=
  tame_clock G σ.d_one σ.disk_bound regular_diskH (fun _ => h_le_diskH)
    (fun _ _ => ((VJetOffset.id Subset.rfl).sub (.const _)).add (.const _))

lemma neck_ok : Tame σ.kn σ.neck :=
  tame_clock G σ.n_one σ.n_bound regular_neckH (fun _ => h_le_neckH)
    (fun _ _ => ((VJetOffset.const _).sub (.id Subset.rfl)).add (.const _))

lemma disk_anti : Antitone σ.disk :=
  (anti_clock ..).comp_monotone mono_diskH

lemma neck_mono : Monotone σ.neck :=
  (anti_clock ..).comp anti_neckH

lemma disk_arch (t : 𝓡) : σ.disk t ≼ₐ clogN := σ.disk_ok.arch t

lemma neck_arch (t : 𝓡) : σ.neck t ≼ₐ clogN := σ.neck_ok.arch t

/-- Both clocks are holding. -/
@[expose] def Hold (t a b : 𝓡) : Prop :=
  (σ.disk =ᶠ[𝓝 t] fun _ => a) ∧ (σ.neck =ᶠ[𝓝 t] fun _ => b)

@[expose] def Pause (t : 𝓡) : Prop := ∃ a b, σ.Hold t a b

private lemma before (h : t < join + 1 / 100) : σ.neck =ᶠ[𝓝 t] fun _ => 0 := by
  unfold join at h
  filter_upwards [gt_mem_nhds h] with v hv
  apply clock_zero _ σ.n_one
  unfold neckH calm
  tiny_linarith [budget_pos]

private lemma after (h : join - 1 / 100 < t) : σ.disk =ᶠ[𝓝 t] fun _ => 0 := by
  unfold join at h
  filter_upwards [lt_mem_nhds h] with v hv
  apply clock_zero _ σ.d_one
  unfold diskH entry
  tiny_linarith [budget_pos]

lemma neck_pause (h : t ≤ join) : σ.neck =ᶠ[𝓝 t] fun _ => 0 :=
  before σ (by tiny_linarith)

lemma disk_pause (h : join ≤ t) : σ.disk =ᶠ[𝓝 t] fun _ => 0 :=
  after σ (by tiny_linarith)

lemma hold_join (h : |t - join| < 1 / 100) : σ.Hold t 0 0 :=
  ⟨σ.after (by tiny_linarith [(abs_lt.mp h).1]), σ.before (by tiny_linarith [(abs_lt.mp h).2])⟩

lemma hold_entry (h : t < entry + budget) : σ.Hold t σ.kd 0 := by
  unfold entry at h
  refine ⟨?_, σ.neck_pause (by unfold join; tiny_linarith [budget_tenth])⟩
  filter_upwards [gt_mem_nhds h] with v hv
  exact clock_top _ σ.d_one σ.disk_bound (by unfold diskH entry; tiny_linarith)

lemma hold_calm (h : calm - budget < t) : σ.Hold t 0 σ.kn := by
  unfold calm at h
  refine ⟨σ.disk_pause (by unfold join; tiny_linarith [budget_tenth]), ?_⟩
  filter_upwards [lt_mem_nhds h] with v hv
  exact clock_top _ σ.n_one σ.n_bound (by unfold neckH calm; tiny_linarith)

lemma hold_entry_of_le (h : t ≤ entry) : σ.Hold t σ.kd 0 :=
  σ.hold_entry (h.trans_lt (lt_add_of_pos_right _ budget_pos))

lemma hold_calm_of_le (h : calm ≤ t) : σ.Hold t 0 σ.kn :=
  σ.hold_calm (after_calm h)

end

/-! ### Pauses -/

def idx (t : 𝓡) := index (h t)

lemma idx_mono (out : Outward s t) : idx s ≤ idx t :=
  anti_index out.decrease

lemma lag (s t : 𝓡) : clog (h s) - clog (h t) = (idx t - idx s) * jump := by
  rw [sub_mul]
  unfold idx
  tiny_linarith only [index_eq (budget_le_h s), index_eq (budget_le_h t)]

lemma hit (out : Outward s t) (lo : idx s ≤ r) (hi : r ≤ idx t) :
    ∃ u ∈ uIcc s t, idx u = r := by
  have ni : NearlyInternalOn idx (uIcc s t) := regular_index.ni.after out.duration.ni
  obtain ⟨u, hu, he, -⟩ := ni.hit lo hi
  exact ⟨u, hu, he⟩

lemma disk_hold (ht : t ∈ Icc start join) (hr : Center G r)
    (hx : idx t ∈ Ioo (r - 1 / 3) (r + 1 / 3)) :
    σ.Hold t (clip σ.kd ((G.pitch - jump) * r)) 0 := by
  rw [idx, h_disk ht] at hx
  exact ⟨(deriv_diskH t).continuousAt.eventually (plateau G hr hx), σ.neck_pause ht.2⟩

lemma paused (out : Outward t u) (hr : Center G r)
    (hx : idx t ∈ Ioo (r - 1 / 3) (r + 1 / 3)) : σ.Pause t := by
  rcases out with ⟨hl, m, h⟩ | ⟨hl, m, h⟩
  · exact ⟨_, _, σ.disk_hold ⟨hl.trans m, h⟩ hr hx⟩
  · rw [idx, h_neck ⟨hl, m.trans h⟩] at hx
    exact ⟨_, _, σ.disk_pause hl, (deriv_neckH t).continuousAt.eventually (plateau G hr hx)⟩

/-- Going outward, within a drop 2d of log-duration we encounter
a pause with a drop d/4. -/
public lemma rest (out : Outward s t) (width : 2 * jump ≤ clog (h s) - clog (h t)) :
    ∃ a ∈ uIcc s t, ∃ b ∈ uIcc a t,
      clog (h s) - clog (h b) ≤ 2 * jump ∧ clog (h a) - clog (h b) = jump / 4 ∧
      ∀ v ∈ uIcc a b, σ.Pause v := by
  rw [lag, mul_le_mul_iff_of_pos_right jump_pos] at width
  obtain ⟨r, hr, hl, hu⟩ : ∃ r, Center G r ∧ idx s ≤ r ∧ r < idx s + 1 := by
    refine ⟨_, ?_, sub_le_iff_le_add.mp (le_cceil (idx s - phase G)), ?_⟩
    · simp [Center]
    · tiny_linarith only [cceil_lt_add_one (idx s - phase G)]
  obtain ⟨a, ha, ea⟩ := hit out hl (by tiny_linarith)
  obtain ⟨b, hb, eb⟩ := hit (r := r + 1 / 4) (out.tail ha) (by tiny_linarith) (by tiny_linarith)
  refine ⟨a, ha, b, hb, ?_, ?_, ?_⟩
  · rw [lag, mul_le_mul_iff_of_pos_right jump_pos]; tiny_linarith
  · rw [lag, ea, eb, add_sub_cancel_left]; tiny_linarith
  · intro v hv
    obtain ⟨l, r⟩ := ((out.tail ha).first hb).split hv
    exact σ.paused r hr ⟨by tiny_linarith [idx_mono l], by tiny_linarith [idx_mono r]⟩

/-! ## Switching

A ticket specifies the switch time, with `band` comparing the duration
to the time scale expansion/V. See module docstring for the tuning. -/

structure Ticket (V t : 𝓡) : Prop where
  mem : t ∈ Icc start join
  center : Center G (idx t)
  band : clog (cexp (σ.disk t) / V) - clog (h t) ∈ Icc (jump / 16) (3 * jump / 16)

public def switch (V) := Classical.epsilon (σ.Ticket V)

def Tuned (G : Grid) (V r : 𝓡) : Prop :=
  |clog V - (G.pitch * r + (3 * jump - jump / 8))| ≤ jump / 16

lemma tune (v : G.Safe V) : ∃ r, Center G r ∧ Tuned G V r := by
  obtain ⟨z, ⟨k, hk, hz⟩, hd⟩ := v.near
  refine ⟨k + phase G, by simpa [Center], ?_⟩
  have he : G.pitch * (k + phase G) + (3 * jump - jump / 8) = z := by
    rw [mul_comm, add_mul, phase, div_mul_cancel₀ _ G.pitch_pos.ne']
    tiny_linarith only [hz]
  rw [Tuned, he]
  ctrop [hd, jump_pos]

/-- At the target center the clock is not clipped, since
log V is positive of order clogN but still below the final clock value. -/
lemma center_bounds (v : G.Safe V) (hr : Tuned G V r) :
    1 ≤ r ∧ r ≤ crpow clogN 0.91 ∧
    clip σ.kd ((G.pitch - jump) * r) = (G.pitch - jump) * r := by
  obtain ⟨rl, ru⟩ := abs_le.mp hr
  have lower : G.pitch + 3 * jump ≤ clog V := by
    have vn : ‖(1 : 𝓡)‖ < ‖V‖ := by simpa using v.norm_lower
    have vp := clog_pos (col_lt v.pos.le vn)
    have vg := clog_gap zero_lt_one v.pos vn
    rw [clog_one, sub_zero] at vg
    unfold jump
    ctrop [vg, vp, G.pitch_upper]
  have upper' : clog V ≤ σ.kd := by
    rw [← log_exp_of_arch σ.disk_bound]
    exact clog_le_clog v.pos (col_lt (exp_pos_of_arch σ.disk_bound).le
      (v.norm_upper.trans_lt σ.d_large)).le
  have r1 : 1 ≤ r :=
    le_of_mul_le_mul_left (by tiny_linarith only [lower, ru, jump_pos]) G.pitch_pos
  have rk : G.pitch * r ≤ σ.kd := by tiny_linarith only [upper', rl, jump_pos]
  refine ⟨r1, ?_, cclip.fix zero_lt_one upper ⟨one_le_mul_of_one_le_of_one_le (pitch_big G) r1, ?_⟩⟩
  · refine le_of_mul_le_mul_left (rk.trans ?_) G.pitch_pos
    ctrop [σ.disk_bound, G.pitch_lower, G.pitch_pos]
  · have jp : 1 ≤ jump := by ctrop [one_small_jump, jump_pos]
    rw [sub_mul]
    exact sub_le_sub rk (one_le_mul_of_one_le_of_one_le jp r1)

lemma center_time (rl : 1 ≤ r) (ru : r ≤ crpow clogN 0.91) :
    ∃ t ∈ Icc start join, idx t = r := by
  have w := start_lt.le.trans entry_lt_join.le
  have l : idx join ≤ -1 := by
    apply index_small
    rw [h_disk ⟨w, le_rfl⟩]
    unfold diskH join entry
    tiny_linarith only [budget_pos]
  have u : index (3 * budget) ≤ idx start := by
    apply anti_index
    rw [h_disk ⟨le_rfl, w⟩]
    unfold diskH start
    tiny_linarith only [budget_pos]
  rw [← uIcc_of_ge w]
  exact hit (.inl ⟨le_rfl, w, le_rfl⟩) (by tiny_linarith) (by tiny_linarith [index_far])

lemma ticket (v : G.Safe V) : σ.Ticket V (σ.switch V) := by
  apply Classical.epsilon_spec
  obtain ⟨r, hr, e⟩ := tune v
  obtain ⟨rl, ru, hc⟩ := σ.center_bounds v e
  obtain ⟨t, ht, rfl⟩ := center_time rl ru
  refine ⟨t, ht, hr, ?_⟩
  have stop := σ.disk_hold ht hr ⟨by tiny_linarith, by tiny_linarith⟩
  have hx : idx t * jump + 3 * jump = -clog (h t) := index_eq (budget_le_h _)
  rw [clog_div (exp_pos_of_arch (σ.disk_arch _)).ne' v.pos.ne',
    log_exp_of_arch (σ.disk_arch _), stop.1.eq_of_nhds, hc, sub_mul, mul_comm jump]
  constructor <;> tiny_linarith only [hx, abs_le.mp e]

/-! ### Switch estimates -/

public section

/-- Model crossing time scale at the switch (time for one unit of arclength). -/
abbrev crossing (V : 𝓡) := cexp (σ.disk (σ.switch V)) / V

variable (v : G.Safe V)
include v

lemma switch_mem : σ.switch V ∈ Icc start join := (σ.ticket v).mem

private lemma crossing_pos : 0 < σ.crossing V :=
  div_pos (exp_pos_of_arch (σ.disk_arch _)) v.pos

lemma switch_slow : h (σ.switch V) ≺ₚ σ.crossing V :=
  poly_gap (h_pos _) (σ.crossing_pos v) (σ.ticket v).band.1

lemma switch_mid : ‖σ.crossing V‖ = 1 := by
  refine Eq.trans (Eq.symm ((norm_eq_iff_clog (h_pos (σ.switch V)) (σ.crossing_pos v)).mpr ?_))
    (norm_h _)
  unfold crossing
  have k : jump ≺ₐ clogN := by unfold jump; ctrop
  ctrop [k, jump_pos, (σ.ticket v).band.1, (σ.ticket v).band.2]

private lemma fast (hi : 1 / 4 ≤ idx (σ.switch V) - idx t) :
    σ.crossing V ≺ₚ h t := by
  apply poly_gap (σ.crossing_pos v) (h_pos t)
  unfold crossing
  tiny_linarith only [(σ.ticket v).band.2, lag t (σ.switch V),
    mul_le_mul_of_nonneg_right hi jump_pos.le]

/-- Once we've gone far enough past the switch towards the join,
the crossing estimate flips; until then we're still on the plateau. -/
lemma faster (hl : σ.switch V ≤ t) (hu : t ≤ join) :
    σ.crossing V ≺ₚ h t ∨ σ.Pause t := by
  by_cases hi : 1 / 4 ≤ idx (σ.switch V) - idx t
  · exact .inl (σ.fast v hi)
  have o : Outward t (σ.switch V) := .inl ⟨(σ.switch_mem v).1, hl, hu⟩
  exact .inr (σ.paused o (σ.ticket v).center ⟨by tiny_linarith, by tiny_linarith [idx_mono o]⟩)

lemma switch_paused : σ.Pause (σ.switch V) :=
  (σ.faster v le_rfl (σ.switch_mem v).2).resolve_left (by ctrop [σ.switch_slow v])

/-- Earlier switches have shorter crossing scale. -/
lemma switch_sep (w : G.Safe W) (hst : σ.switch W < σ.switch V) :
    σ.crossing W ≺ₚ σ.crossing V := by
  have hh : h (σ.switch W) < h (σ.switch V) := by
    rw [h_disk (σ.switch_mem w), h_disk (σ.switch_mem v)]
    unfold diskH
    tiny_linarith
  have hp := sub_pos.mpr (clog_lt_clog (h_pos _) hh)
  rw [lag] at hp
  have hi := pos_of_mul_pos_left hp jump_pos.le
  have gap := (cInt_succ_le_iff (σ.ticket v).center (σ.ticket w).center).mpr
    (by tiny_linarith only [hi])
  have f : σ.crossing W ≺ₚ h (σ.switch V) := σ.fast w (by tiny_linarith only [gap])
  ctrop [f, σ.switch_slow v]

end
end Schedule

/-!
## Scheduled metric for geodesic estimates

These are the geometric hypotheses we will need to analyze motion along
a loop. Time is physical slot time, *increasing* towards the quiet
interval; `g` is arclength per unit of label (label has period one).
In particular, the discrepancy control we need is expressible just using
an arclength primitive of strain deviation (`accel`) and its first two time
derivatives (at the duration scale `h`).
-/

open MovingLoop

/-- Additional estimates on the scheduled geometry. -/
public class Timed [Selected] [MovingLoop] where
  schedule : Schedule grid
  len_le (t) : len t ≼ₚ cexp (schedule.disk t)
  len_ge (t) : cexp (schedule.disk t) ≼ₚ len t
  g_expand {t u} (htu : t ≤ u) (hu : u ≤ join) (x) : g (u, x) ≼ₚ g (t, x)
  g_neck {t u} (htu : t ≤ u) (ht : join ≤ t) (x) : g (t, x) ≼ₚ g (u, x)
  g_bound {t} (ht : t ≤ join) (x) : ‖g (t, x)‖ ≤ diskCost * ‖len t‖
  pause {t a b} (h : schedule.Hold t a b) (x) : m (t, x) = 0

  g_s (p : 𝓡 × 𝓡) : dirDerivWithin univ (0, 1) g p ≼ₚ g p ^ 2
  m_bound (p : 𝓡 × 𝓡) : h p.1 * m p ≼ₚ 1
  b_bound (p : 𝓡 × 𝓡) : h p.1 ^ 2 * jacobi p ≼ₐ crpow clogN 1.8
  m_s (p : 𝓡 × 𝓡) : h p.1 * dirDerivWithin univ (0, 1) m p ≼ₚ g p
  mu_bound (t) : h t * mu t ≼ₚ 1
  mu_t (t) : h t ^ 2 * dirDerivWithin univ 1 mu t ≼ₚ 1
  accel_bound (p : 𝓡 × 𝓡) : h p.1 * accel p ≼ₚ 1
  accel_t (p : 𝓡 × 𝓡) : h p.1 ^ 2 * dirDerivWithin univ (1, 0) accel p ≼ₚ 1
  accel_tt (p : 𝓡 × 𝓡) : h p.1 ^ 3 * cds univ [(1, 0), (1, 0)] accel p ≼ₚ 1

end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
