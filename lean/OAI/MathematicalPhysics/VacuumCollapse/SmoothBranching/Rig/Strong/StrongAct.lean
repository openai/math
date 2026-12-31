module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Control
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# From playing data to scalar equations

For an individual player with controls, we associate
`Strings` by taking the transition between incident cuts
at each corner. This is the identity on transverse coordinates.

We organize size assumptions in `Act.Basic`. Adding the
`Checks` (corner and log tests), we get full scalar `Control`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

/-- All playing data at a single setting. -/
structure Act extends Scorecard where
  s : Tune
  k : Seed
  d : Desk
  M : ℝ
  index : Link → ℤ

namespace Act

variable (a : Act)

/-- Guard for two log-frequency terms. -/
def budget : ℝ := 2 * (a.M + 10)

/-- Incoming and outgoing cuts. -/
def lo (t : Tick) : Cut := a.p.cut (a.s.incoming t) .past

def hi (t : Tick) : Cut := a.p.cut (a.s.outgoing t) .future

open Classical in
/-- Transition across a corner. -/
def jump (t : Tick) : Pos → ℝ :=
  if a.s.Corner t then fun p => ((a.hi t).coord ((a.lo t).space p)).1 else Prod.fst

abbrev X : Strings :=
  ⟨a.s.toScore, a.s.ε, a.k, a.d, a.p.E, a.jump⟩

/-- Leg error tolerance meets both tests. -/
def buzz : ℝ := min (a.s.ε ^ 100) (a.s.b ^ 500000)

/-- Basic analytic bounds, independent of the corner checks. -/
structure Basic : Prop where
  tune : a.s.Good
  card : a.toScorecard.Ready a.s a.M a.index a.d
  seed : a.k.Good
  dial : a.d ∈ cube
  coord {t} : a.s.Leg t → ∀ h y, ContDiffAt ℝ 6 (a.p.cut t h).coord y
  space {t} : a.s.Leg t → ∀ h y, ContDiffAt ℝ 6 (a.p.cut t h).space y
  M : 1 ≤ a.M
  cavity : a.s.a < 1/4
  small : a.s.ε ≤ min (a.k.σ / 10) (1/1000)
  window : a.k.R < a.s.b⁻¹
  box : a.s.b⁻¹ < a.s.box
  gain {t} : a.s.Leg t → a.p.gain t ∈ Icc a.M⁻¹ a.M
  quiet {t q} : a.s.Leg t → ‖q‖ ≤ a.s.box → Quiet (a.X.E t) (a.p.gain t) a.buzz q
  shim {t} : a.s.Leg t → |a.X.shim t| = 1 →
    1 + a.M * a.k.R + a.k.R ≤ a.X.shim t * a.X.E t 0

structure Fine : Prop extends a.Basic where
  checks : a.X.Checks a.s.box a.budget

variable {a} {t : Tick}

namespace Basic

variable (h : a.Basic)
include h

theorem score : a.s.toScore.Good := h.tune.score
theorem player : a.p.Valid a.s a.g := h.card.player
theorem ε_pos : 0 < a.s.ε := div_pos h.tune.b_pos h.tune.L_pos
theorem R_small : a.k.R < a.s.box := h.window.trans h.box
theorem tiny : a.s.ε ≤ 1/1000 := (le_min_iff.mp h.small).2

theorem lo_leg (ht : a.s.Corner t) : a.s.Leg (a.s.incoming t) := h.score.incoming_leg ht

theorem hi_leg (ht : a.s.Corner t) : a.s.Leg (a.s.outgoing t) := h.score.outgoing_leg ht

theorem lo_global (ht : a.s.Corner t) : (a.lo t).Global := h.player.charts (h.lo_leg ht) _

theorem hi_global (ht : a.s.Corner t) : (a.hi t).Global := h.player.charts (h.hi_leg ht) _

theorem lo_v (ht : a.s.Corner t) : a.p.v (a.s.incoming t).succ = a.p.v t :=
  (h.player.place_v (h.score.incoming_corner ht).post).symm.trans (by
    rw [Score.place_incoming]; exact h.player.place_v ht.post)

theorem hi_v (ht : a.s.Corner t) : a.p.v (a.s.outgoing t) = a.p.v t :=
  (h.player.place_v (h.score.outgoing_corner ht).post).symm.trans (by
    rw [Score.place_outgoing]; exact h.player.place_v ht.post)

theorem lo_stamp (ht : a.s.Corner t) : a.p.stamp (a.s.incoming t).succ = a.p.stamp t :=
  congrArg (fun v => v.x 0) (h.lo_v ht)

theorem hi_stamp (ht : a.s.Corner t) : a.p.stamp (a.s.outgoing t) = a.p.stamp t :=
  congrArg (fun v => v.x 0) (h.hi_v ht)

theorem lo_T (ht : a.s.Corner t) : a.p.T (a.s.incoming t).succ = a.p.T t :=
  (h.player.place_T (h.score.incoming_corner ht).post).symm.trans (by
    rw [Score.place_incoming]; exact h.player.place_T ht.post)

theorem hi_T (ht : a.s.Corner t) : a.p.T (a.s.outgoing t) = a.p.T t :=
  (h.player.place_T (h.score.outgoing_corner ht).post).symm.trans (by
    rw [Score.place_outgoing]; exact h.player.place_T ht.post)

theorem lo_coord (ht : a.s.Corner t) (y : V 3) :
    a.p.coord a.s (a.s.incoming t) .past y =
      (a.lo t).coord (sp (a.p.z t) + a.s.r • y) := by
  rw [Player.coord, Tick.tip, Drum.z, h.lo_v ht]; rfl

theorem hi_coord (ht : a.s.Corner t) (y : V 3) :
    a.p.coord a.s (a.s.outgoing t) .future y =
      (a.hi t).coord (sp (a.p.z t) + a.s.r • y) := by
  rw [Player.coord, Tick.tip, Drum.z, h.hi_v ht]; rfl

theorem same_x (ht : a.s.Corner t) (z : V 3) :
    ((a.lo t).coord z).2 = ((a.hi t).coord z).2 := by
  have : ∃ y : V 3, z = sp (a.p.z t) + a.s.r • y :=
    ⟨a.s.r⁻¹ • (z - sp (a.p.z t)), by
      rw [smul_inv_smul₀ h.tune.r_pos.ne', add_sub_cancel]⟩
  obtain ⟨y, rfl⟩ := this
  rw [← h.lo_coord ht, ← h.hi_coord ht,
    h.player.coord_T (h.lo_leg ht), h.player.coord_T (h.hi_leg ht),
    Tick.tip, Tick.tip, h.lo_T ht, h.hi_T ht]

omit h in
private theorem jump_eq (ht : a.s.Corner t) :
    a.X.T t = fun p => ((a.hi t).coord ((a.lo t).space p)).1 :=
  ite_eq_left ht

theorem jump_coord (ht : a.s.Corner t) (z : V 3) :
    step (a.X.T t) ((a.lo t).coord z) = (a.hi t).coord z := by
  refine Prod.ext ?_ (h.same_x ht z)
  rw [jump_eq ht, step, ((h.lo_global ht).here z).eq]

theorem jump_space (ht : a.s.Corner t) (p : Pos) :
    (a.hi t).space (step (a.X.T t) p) = (a.lo t).space p := by
  have he := h.jump_coord ht ((a.lo t).space p)
  rw [((h.lo_global ht).there p).eq] at he
  rw [he, ((h.hi_global ht).here _).eq]

theorem jump_phase (ht : a.s.Corner t) (y : V 3) :
    step (a.X.T t) (a.p.coord a.s (a.s.incoming t) .past y)
      = a.p.coord a.s (a.s.outgoing t) .future y := by
  rw [h.lo_coord ht, h.hi_coord ht, h.jump_coord ht]

theorem good : a.X.Good := by
  refine ⟨h.score, h.ε_pos, h.seed, h.dial, h.player.echo_E, ?_, fun ht => ite_eq_right ht⟩
  intro t ht z
  change a.jump (a.s.shift z t) = a.jump t
  unfold jump
  by_cases hc : a.s.Corner t
  · rw [ite_eq_left hc, ite_eq_left ((a.s.corner_shift ..).mpr hc)]
    unfold lo hi
    rw [Score.incoming_shift, Score.outgoing_shift, h.player.echo_cut (h.lo_leg hc),
        h.player.echo_cut (h.hi_leg hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt (a.s.corner_shift ..).mp hc)]

theorem cd_jump (t : Tick) (p : Pos) : ContDiffAt ℝ 6 (a.X.T t) p := by
  by_cases ht : a.s.Corner t
  · rw [jump_eq ht]
    exact ((h.coord (h.hi_leg ht) _ _).comp _ (h.space (h.lo_leg ht) _ _)).fst
  · rw [h.good.gate ht]
    exact contDiffAt_fst

theorem quiet' {q : Ends} (ht : a.s.Leg t) (hq : ‖q‖ ≤ a.s.box) :
    Quiet (a.X.E t) (a.p.gain t) (a.s.ε ^ 100) q :=
  (h.quiet ht hq).mono (min_le_left ..)

theorem buzz_le_one : a.buzz ≤ 1 :=
  (min_le_left ..).trans (pow_le_one₀ h.ε_pos.le (h.tiny.trans (by norm_num)))

theorem note_lt (t : Tick) : ‖a.X.note t‖ < a.k.R / 2 := h.good.note_bound t

theorem σ_small : a.k.σ < a.k.R / 2 :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans_lt h.seed.ordinary

theorem note_small (t : Tick) : ‖a.X.note t‖ < a.k.R :=
  (h.note_lt _).trans (half_lt_self h.good.R_pos)

/-- A shift check at `t` suffices locally. -/
theorem after_lt
    (hs : a.s.Corner t → |(a.X.after t).1 - (a.X.note t).1| ≤ a.k.σ / 10) :
    ‖a.X.after t‖ < a.k.R := by
  by_cases ht : a.s.Corner t
  · apply max_lt
    · apply (norm_le_norm_sub_add _ (a.X.note t).1).trans_lt
      refine (add_le_add (hs ht) (norm_fst_le _)).trans_lt ?_
      linarith only [h.note_lt t, h.σ_small, h.seed.R_big]
    · exact (norm_snd_le (a.X.note t)).trans_lt (h.note_small t)
  · rw [h.good.after_zero ht, norm_zero]
    exact h.good.R_pos

theorem chord_lt
    (hs : a.s.Corner t → |(a.X.after t).1 - (a.X.note t).1| ≤ a.k.σ / 10) :
    ‖a.X.chord t‖ < a.k.R :=
  max_lt (h.after_lt hs) ((norm_snd_le (a.X.note t.succ)).trans_lt (h.note_small t.succ))

end Basic

namespace Fine

variable (h : a.Fine)
include h

theorem after_small (t : Tick) : ‖a.X.after t‖ < a.k.R :=
  h.after_lt (fun ht => h.checks.shift ht)

theorem chord_small (t : Tick) : ‖a.X.chord t‖ < a.k.R :=
  h.chord_lt (fun ht => h.checks.shift ht)

theorem chord_box (t : Tick) : ‖a.X.chord t‖ < a.s.box :=
  (h.chord_small t).trans h.R_small

theorem fits (he : a.X.offset t = 0) : a.X.Fits a.k.R t (a.X.chord t) := by
  refine ⟨(h.chord_small _).le, ?_⟩
  rw [sub_eq_zero.mp he]
  exact (norm_fst_le _).trans (h.note_small _).le

theorem jump_pos {p : Pos} (hp : ‖p‖ ≤ a.s.box) : 0 < dw (a.X.T t) p := by
  by_cases ht : a.s.Corner t
  · exact (show (0:ℝ) < 1/2 by norm_num).trans_le (h.checks.speed ht hp).1
  rw [dw, h.good.gate ht]
  have he := (hasFDerivAt_id (𝕜 := ℝ) p).fst.fderiv
  change fderiv ℝ Prod.fst p = _ at he
  rw [he]; exact zero_lt_one

theorem clean : a.X.Clean a.s.box :=
  ⟨h.good, h.player.cd_E, fun _ => h.cd_jump _, fun ht hq => (h.quiet ht hq).lu_pos,
   fun _ hp => h.jump_pos hp, h.R_small.le, fun _ => (h.chord_box _).le⟩

theorem shim_out (ht : a.s.Leg t) : Out (a.X.shim t) (a.X.offset t) := by
  intro hx
  have hs := h.shim ht hx
  have hd := (h.quiet ht (h.chord_box t).le).defect.trans h.buzz_le_one
  have ha : |a.p.gain t * (a.X.chord t).1.1| ≤ a.M * a.k.R := by
    rw [abs_mul, abs_of_pos (h.player.gain_pos ht)]
    exact mul_le_mul (h.gain ht).2
      ((norm_fst_le (a.X.after t)).trans (h.after_small t).le)
      (abs_nonneg _) (zero_le_one.trans h.M)
  have hn : |(a.X.note t.succ).1| ≤ a.k.R :=
    (norm_fst_le _).trans (h.note_small _).le
  unfold Strings.offset
  rcases (abs_eq zero_le_one).mp hx with he | he <;>
    rw [he] at hs ⊢ <;>
    linarith only [hs, (abs_le.mp hd).1, (abs_le.mp hd).2,
      (abs_le.mp ha).1, (abs_le.mp ha).2, (abs_le.mp hn).1, (abs_le.mp hn).2]

theorem ctrl : a.X.Control a.s.box a.budget :=
  ⟨h.clean, h.checks, (le_min_iff.mp h.small).1, h.tiny,
   by unfold budget; linarith only [h.M], fun ht hq => ⟨_, h.quiet' ht hq⟩, h.shim_out⟩

end Fine

/-- A pulse playing the requested profile. -/
def Sounds (a : Act) (P : Profile) : Prop :=
  a.p.Pulses a.s P a.X.amp a.X.shim

end Act

/-! ## Consequences of tuning -/

open Ultra

abbrev Tempo := Tune.Style

namespace Tempo
open scoped Ultra.Grow

variable {s : Hy Tune} (h : Tempo s)
include h

theorem a_pos : Ev (0 < s.a) := h.good.mono fun hs => hs.a_pos
theorem b_pos : Ev (0 < s.b) := h.good.mono fun hs => hs.b_pos
theorem L_pos : Ev (0 < s.L) := h.good.mono fun hs => hs.L_pos
theorem r_pos : Ev (0 < s.r) := h.good.mono fun hs => hs.r_pos
theorem P_pos : Ev (0 < s.P) := h.good.mono fun hs => hs.P_pos
theorem A_pos : Ev (0 < s.A) := h.good.mono fun hs => hs.A_pos

theorem ε_pos : Ev (0 < s.ε) := h.good.mono fun hs => div_pos hs.b_pos hs.L_pos

theorem L : Std 1 s.L := by unfold Tune.L; ustd [h.a]

theorem L_bound : s.L ≲[Budget.level 1] 1 := h.L.level_bound

theorem b_small : s.b ≺ 1 := h.bend.strict

theorem L_large : 1 ≺ s.L := by unfold Tune.L; ugrow [h.cavity, h.a_pos]

theorem ε_smaller : s.ε ≺ s.b := by unfold Tune.ε; ugrow [h.L_large, h.b_pos]

theorem ε_small : s.ε ≺ 1 := h.ε_smaller.trans h.b_small

theorem ε_same : s.ε ≐[Budget.level 1] s.b := by
  unfold Tune.ε; ugrow [h.L_bound, h.L_large]

theorem box_big : s.b⁻¹ ≺ s.box := by unfold Tune.box; ugrow [h.b_small, h.b_pos]

omit h in
private theorem comparable {x : Hy ℝ} (hx : Std 0 x) (hp : Ev (0 < x)) : x ≐ 1 := by
  obtain ⟨y, hy⟩ := std_zero_iff.mp hx
  ugrow [hp, hy]

theorem A_size : s.A ≐ 1 := comparable h.A h.A_pos

theorem K_size : Int.cast s.K ≐ 1 := by
  refine comparable (h.plan.map (fun p => (p.K : ℝ))) ?_
  filter_upwards [h.good] with _ hs
  exact Int.cast_pos.mpr (lt_of_lt_of_le (by decide) hs.size)

theorem n_size : (s.n : ℝ) * s.ε ≐ 1 := by ugrow [h.A_size, h.count]

theorem N_size : (s.N : ℝ) * s.ε ≐ 1 := by
  simp only [Score.N, Int.cast_mul, mul_assoc]
  simpa only [mul_one] using h.K_size.mul h.n_size

end Tempo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
