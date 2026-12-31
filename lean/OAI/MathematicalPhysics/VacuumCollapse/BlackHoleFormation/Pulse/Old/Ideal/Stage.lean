module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Buffer
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Past

/-!
# Ideal stage: trim and faces (VI §JC2)

Combining past and future. Set up parameters for a single stage,
with its AP gauge aimed at the desired scale and orientation, and
having enough control to cover the layer with a buffer. Cut the
future using the tint label; establish basic slab geometry and
the intended correspondence with the different parts of the
face in AP coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## A single stage

Here we specify common parameters and do the trim on the late side.
Coordinates are still on the canvas, before horizontalization.
-/

structure Stage (a : Canvas) (r : NP.Rig) (m δ : ℝ) (s : Shot) where
  band : a.BandAt δ s.e
  aim : s.Aimed a.R m
  roof (x) : rad x = 1 → 1 / 2 < 2 * m - s.ε * (a.D x + δ)
  past : Past r s
  data : r.data = a.row.leg.seed.d

namespace Stage
open scoped SmoothBranching.RealArith
open SmoothBranching.ADS Canvas SmoothBranching.Coord
variable {a : Canvas} {r : NP.Rig} {m δ : ℝ} {s : Shot}
variable (b : Stage a r m δ s)
variable {p q z : V 4} {x : V 3} {d y w : ℝ}

def trim (_ : Stage a r m δ s) := {p ∈ a.u.K | s.e ≤ a.tint p}

open Classical in
def tag (_ : Stage a r m δ s) (q) :=
  if a.tint q ∈ smallY then s.high (a.tint q) else -1

lemma tag_sign (h : 0 < a.tint q) : b.tag q ≤ 0 ↔ s.e ≤ a.tint q := by
  rw [tag]; split
  · exact s.high_le ‹_›
  · rename_i hn
    exact iff_of_true neg_one_lt_zero.le
      (le_of_not_gt fun g => hn ⟨h, g.trans s.e_small.2⟩)

lemma tag_neg (h : s.e < a.tint q) : b.tag q < 0 := by
  rw [tag]; split
  · exact (s.high_anti s.e_small ‹_› h).trans_eq s.high_e
  · exact neg_one_lt_zero

lemma tag_zero : b.tag q = 0 ↔ a.tint q = s.e := by
  rw [tag]; split
  · exact s.high_eq ‹_›
  · rename_i hn
    exact iff_of_false neg_one_lt_zero.ne (fun e => hn (e.symm ▸ s.e_small))

lemma tint_pos (h : q ∈ b.trim) : 0 < a.tint q := s.e_small.1.trans_le h.2

/-- Later part (after seam) of the AP initial face, in canvas coordinates. -/
def face := {p ∈ b.trim | b.tag p = 0}

lemma face_iff : q ∈ b.face ↔ q ∈ a.u.K ∧ a.tint q = s.e := by
  rw [face, mem_ofPred, tag_zero, and_congr_left_iff]
  exact fun e => ⟨And.left, fun h => ⟨h, e.ge⟩⟩

section
variable [Box.NewsAPI] [Static.API] [CurvatureAPI] [BianchiAPI]

lemma pos (h : q ∈ b.trim) : 0 < a.u.Ω q := a.tint_pos.mp (b.tint_pos h)

variable [Quiet.EdgeAPI]

lemma germ (hq : q ∈ b.face) : b.tag =ᶠ[𝓝 q] s.high ∘ a.tint := by
  obtain ⟨h, e⟩ := b.face_iff.mp hq
  filter_upwards [(a.tint_cd h).continuousAt.eventually
    (isOpen_Ioo.eventually_mem (show a.tint q ∈ smallY from e.symm ▸ s.e_small))]
  exact fun _ hp => ite_eq_left hp

lemma tag_cd (hq : q ∈ b.face) : ContDiffAt ℝ a.n b.tag q := by
  obtain ⟨h, e⟩ := b.face_iff.mp hq
  exact (((s.high_cd (e.symm ▸ s.e_small)).of_le a.n_top).comp q
    (a.tint_cd h)).congr_of_eventuallyEq (b.germ hq)

lemma tag_label : Label a.k b.trim b.tag := by
  intro q h
  refine ⟨(b.tag_sign (b.tint_pos h)).mpr h.2, fun hn => ?_,
    fun e => (b.tag_cd ⟨h, e⟩).of_le a.kn⟩
  have t := h.2.lt_of_ne' (fun e => hn.ne (b.tag_zero.mpr e))
  filter_upwards [(a.tint_cd h.1).continuousAt.eventually (lt_mem_nhds t)]
  exact fun _ => b.tag_neg

lemma local_iff (h : q ∈ b.trim) :
    ∀ᶠ p in 𝓝 q, p ∈ b.trim ↔ 0 ≤ a.u.depth p ∧ a.h p ≤ 0 ∧ b.tag p ≤ 0 := by
  filter_upwards [a.local_iff h.1, a.Ω_pos h.1 (b.pos h)] with p hp ho
  rw [trim, mem_ofPred, hp, and_iff_right ho.le, b.tag_sign (a.tint_pos.mpr ho), and_assoc]

end

/-! ### Appended membership

Along the appended region, the tint label is not in general y;
but one has a formula (wash y) and it is indeed y in the small
range that we care about.
-/

def wash (a : Canvas) (y) := Quiet.edgeWeight a.R y * y / a.R

lemma wash_eq (h : 4 * a.R * y ≤ 1) : wash a y = y := by
  rw [wash, Canvas.edgeWeight h, mul_div_cancel_left₀ _ a.R_pos.ne']

include b in
lemma small : 4 * a.R * s.e < 1 := by rarith [b.aim.narrow.small]

include b in
lemma wash_rel (y) : (s.e ≤ wash a y ↔ s.e ≤ y) ∧ (wash a y = s.e ↔ y = s.e) := by
  rcases le_or_gt (4 * a.R * y) 1 with h | h
  · rw [wash_eq h]; exact ⟨Iff.rfl, Iff.rfl⟩
  let t := a.R * y
  let z := Real.smoothTransition (4 * t - 1)
  let D := 1 + z * (t - 1)
  have hz : 0 ≤ z := Real.smoothTransition.nonneg _
  have hz' : z ≤ 1 := Real.smoothTransition.le_one _
  have ht : 1 < 4 * t := by unfold t; rarith [h]
  have hp : 0 < D := by unfold D; rarith [hz', hz * ht, hz]
  have hh : D < 4 * t := by unfold D; rarith [hz, ht, hz' * ht]
  have hw : wash a y = y / D := by
    change a.R / D * y / a.R = _
    exact (div_eq_iff a.R_pos.ne').mpr (by ring)
  have l : s.e < y := by
    apply lt_of_mul_lt_mul_left _ a.R_pos.le
    rarith [b.small, h]
  have g : s.e < wash a y := by
    apply lt_of_mul_lt_mul_left _ a.R_pos.le
    rw [hw, ← mul_div_assoc]
    apply (lt_div_iff₀ hp).mpr
    unfold t at hh
    rarith [hh, b.small * hp]
  exact ⟨iff_of_true g.le l.le, iff_of_false g.ne' l.ne'⟩

section
variable [Box.NewsAPI] [Static.API] [CurvatureAPI] [BianchiAPI]

lemma wash_germ (hq : a.u.Added q) : a.tint =ᶠ[𝓝 q] fun p => wash a (Far.y (a.bent p)) := by
  filter_upwards [a.adapted.fixed hq.time, (a.span.edge hq).Ω] with p hf ho
  rw [tint, hf, ho]
  rfl

lemma trim_add (hq : a.u.Added q) : q ∈ b.trim ↔ rad (sp q) * s.e ≤ a.bent q 0 := by
  have hz : Static.Zone 1 (a.bent q) := a.span.zone hq
  rw [trim, mem_ofPred, and_iff_right (show q ∈ a.u.K from Or.inr hq),
    (wash_germ hq).eq_of_nhds, (b.wash_rel _).1,
    ← mul_le_mul_iff_right₀ hz.outer.rad_pos, hz.mul_y, sp_bent]

lemma trim_radius (hq : a.u.Added q) (hm : q ∈ b.trim) : rad (sp q) ≤ s.J :=
  (stamp_le (a.outer hq.rad) s.large).mp
    (((b.trim_add hq).mp hm).trans (by simpa using (a.bent_add.mp hq).hi))

lemma base :
    a.u.base x ∈ b.trim ↔ a.sec x ≤ rad x ∧ rad x ≤ s.J := by
  rcases le_total a.R (rad x) with h | h
  · rw [b.trim_add (a.span.edge_base h), a.bent_base (a.outer h), Static.bottom_zero,
      NP.Leg.sp_base, and_iff_right ((a.sec_range x).2.le.trans h)]
    exact stamp_le (a.outer h) s.large
  · rw [trim, mem_ofPred, ← a.base_mem]
    refine and_congr_right fun hx => iff_of_true ?_ (by rarith [h, b.aim.huge, a.R_pos])
    rw [a.span.inner_base h] at hx ⊢
    have hb := a.span.decompose hx le_rfl
    rw [tint, (a.span.seam hb).Ω.eq_of_nhds,
      (a.fold.leg.inner hb.1 h).self_of_nhds.1, (a.adapted.fixed le_rfl).self_of_nhds]
    exact (le_div_iff₀ a.R_pos).mpr (by rarith [b.small])

variable [Quiet.EdgeAPI]

lemma compact : IsCompact b.trim := by
  have c : ContinuousOn a.tint a.u.K :=
    fun _ h => (a.tint_cd h).continuousAt.continuousWithinAt
  have closed : IsClosed b.trim := c.preimage_isClosed_of_isClosed a.span.closed isClosed_Ici
  obtain ⟨t, ht⟩ := a.span.bounded
  refine (isCompact_closedBall (0 : V 4) (max t (max a.u.r s.J))).of_isClosed_subset closed ?_
  intro q h
  rw [mem_closedBall_zero_iff, ← tx_sp q, norm_tx, Real.norm_eq_abs]
  refine max_le_max (ht _ h.1) ((norm_le_rad _).trans ?_)
  rcases h.1 with hb | ha
  · exact le_max_of_le_left (a.span.bound hb).le
  · exact le_max_of_le_right (b.trim_radius ha h)

end

/-!
## The two pieces of the face on the canvas

Use index n for AP angle. The part after seam is covered by Middle
(the static DN region) and Top (the affine collar, in the range
required to recover the retained slab). We also track Wide, which
extends Top to cover a buffered layer even beyond the Cauchy horizon.
Here, last is the depth at horizon; nominal is the limiting value
for shots with this rotation. Our wide layer extends to nominal + δ.
-/

variable {n : V 3}

/-- Coordinates in the tube, for the stage parameter. Here n
denotes the AP unit direction. -/
def slot (_ : Stage a r m δ s) (n) := lift s.e (s.t.act n)
def cell (d) (n) := tx d (b.slot n)
def frame (_ : Stage a r m δ s) (d) (n) := ap 0 (level m s.ε d) n -- AP point

def last (n) := a.root (b.slot n)
def nominal (_ : Stage a r m δ s) (n) := a.D (s.t.act n)

structure Wide (d : ℝ) (n : V 3) : Prop where
  unit : rad n = 1
  range : d ∈ Icc 0 (b.nominal n + δ)

structure Top (d : ℝ) (n : V 3) : Prop where
  unit : rad n = 1
  range : d ∈ Icc 0 (b.last n)

lemma act_unit (t : Turn) (hn : rad n = 1) : rad (t.act n) = 1 := (t.rad_act n).trans hn

lemma slot_dir (hn : rad n = 1) : dir (b.slot n) = s.t.act n :=
  dir_lift (act_unit s.t hn) (add_pos zero_lt_one s.e_small.1)

lemma slot_Y (hn : rad n = 1) : Y (b.slot n) = s.e :=
  y_lift (act_unit s.t hn) (add_pos zero_lt_one s.e_small.1)

lemma slot_cd {k : ℕ∞ω} : ContDiff ℝ k b.slot := (contDiff_const (c := 1 + s.e)).smul s.t.act.contDiff

lemma last_cd (hn : rad n = 1) : ContDiffAt ℝ a.n b.last n :=
  (b.band.root (act_unit s.t hn)).1.comp (f := b.slot) n b.slot_cd.contDiffAt

lemma last_pos (hn : rad n = 1) : 0 < b.last n := (b.band.root (act_unit s.t hn)).2.1

lemma last_lt (hn : rad n = 1) : b.last n < b.nominal n + δ / 4 :=
  (b.band.root (act_unit s.t hn)).2.2

lemma last_top (hn : rad n = 1) : b.Top (b.last n) n := ⟨hn, (b.last_pos hn).le, le_rfl⟩

lemma rim_top (hn : rad n = 1) : b.Top 0 n := ⟨hn, le_rfl, (b.last_pos hn).le⟩

variable {b}

lemma Top.wide (h : b.Top d n) : b.Wide d n :=
  ⟨h.unit, h.range.1, by rarith [b.last_lt h.unit, b.band.margin, h.range.2]⟩

lemma Wide.tube (h : b.Wide d n) : ∀ᶠ p in 𝓝 (b.cell d n), a.GoodTube p :=
  b.band.tube (act_unit s.t h.unit) h.range

lemma Wide.tint (h : b.Wide d n) : a.tint (a.Q (b.cell d n)) = s.e := by
  rw [h.tube.self_of_nhds.tint, cell, sp_tx, b.slot_Y h.unit]

namespace Top
variable (h : b.Top d n)
include h

lemma good : a.GoodTube (b.cell d n) := h.wide.tube.self_of_nhds

lemma boxed : a.Q (b.cell d n) ∈ a.boxed := by
  rw [h.good.boxed, cell, sp_tx, tx_zero, b.slot_Y h.unit]
  exact ⟨s.e_small.1.le, h.range⟩

lemma mem : a.Q (b.cell d n) ∈ b.face :=
  b.face_iff.mpr ⟨Or.inl h.boxed, h.wide.tint⟩

lemma hit : a.h (a.Q (b.cell d n)) = 0 ↔ d = b.last n := by
  rw [← Canvas.hit, h.good.hit.zero, cell, tx_zero, sp_tx, sub_eq_zero, last]

lemma time : a.Q (b.cell d n) 0 ≤ 0 ↔ d = 0 := by
  rw [h.good.time.nonpos, cell, tx_zero]
  exact ⟨fun g => le_antisymm g h.range.1, le_of_eq⟩

end Top

variable (b)

lemma cover_top (hq : q ∈ b.face) (hb : q ∈ a.boxed) :
    ∃ d n, b.Top d n ∧ a.Q (b.cell d n) = q := by
  have g := (b.face_iff.mp hq).2
  obtain ⟨p, rfl, t⟩ := b.band.cover hb g
  rw [t.tint] at g
  let n := s.t.rev (dir (sp p))
  have hn : rad n = 1 := (s.t.rad_rev _).trans (rad_dir t.runs.launch.ne)
  have he : b.slot n = sp p := by
    unfold slot n
    rw [Turn.act_rev, ← g, lift_dir]
  refine ⟨p 0, n, ⟨hn, ?_⟩, by rw [cell, he, tx_sp]⟩
  rw [last, he]; exact (t.boxed.mp hb).2

section
variable [Box.NewsAPI] [Static.API] [CurvatureAPI] [BianchiAPI]

lemma add_face (hq : a.u.Added q) :
    q ∈ b.face ↔ s.Middle a.R (a.bent q) := by
  rw [b.face_iff, and_iff_right (show q ∈ a.u.K from Or.inr hq),
    (wash_germ hq).eq_of_nhds, (b.wash_rel _).2]
  exact ⟨fun e => ⟨a.bent_add.mp hq, e⟩, Shot.Middle.eq⟩

lemma mem_mid (hp : s.Middle a.R p) : a.bent p ∈ b.face :=
  (b.add_face (a.add_bent.mpr hp.toApron)).mpr (by rwa [bent_bent])

lemma cover (hq : q ∈ b.face) :
    (∃ p, s.Middle a.R p ∧ a.bent p = q) ∨
    (∃ d n, b.Top d n ∧ a.Q (b.cell d n) = q) := by
  rcases (b.face_iff.mp hq).1 with h | h
  · exact Or.inr (b.cover_top hq h)
  · exact Or.inl ⟨a.bent q, (b.add_face h).mp hq, a.bent_bent q⟩

variable [Quiet.EdgeAPI]

lemma tag_mid (hp : s.Middle a.R p) :
    b.tag ∘ a.bent =ᶠ[𝓝 p] s.high ∘ Far.y := by
  have ha := a.add_bent.mpr hp.toApron
  have h := hp.zone b.aim
  have c := (a.bent_chart h.outer).cont
  have g := c.eventually (b.germ (b.mem_mid hp))
  have lo : 4 * a.R * Far.y p < 1 := hp.eq.symm ▸ b.small
  filter_upwards [g, c.eventually (wash_germ ha),
    (continuousAt_const.mul (Far.contDiffAt_y (k := a.n) h.sp_ne).continuousAt).eventually
      (gt_mem_nhds lo)] with x hg ht hlo
  change 4 * a.R * Far.y x < _ at hlo
  rw [Function.comp_apply, hg, Function.comp_apply, ht, bent_bent, wash_eq hlo.le]; rfl

end

/-!
## The affine parameter index and the cut in AP coordinates

The affine continuation of the AP coordinates will have
W(d) = 1 / (2 m - ε d) along each generator of v = 0. We now
combine this with the static pieces to specify the full intended
cut in AP, verifying e.g. coverage up to the actual edge in these
coordinates.
-/

def cut : Cut where
  v := 0
  seam _ := s.seam
  edge n := level m s.ε (b.last (dir n))

lemma edge (hn : rad n = 1) : b.cut.edge n = level m s.ε (b.last n) :=
  congrArg (level m s.ε ∘ b.last) (dir_eq hn)

lemma level_zero (s : Shot) : level m s.ε 0 = (2 * m)⁻¹ := by rw [level, mul_zero, sub_zero]

lemma roof_wide (hn : rad n = 1) : b.Wide (b.nominal n + δ) n :=
  ⟨hn, (b.rim_top hn).wide.range.2, le_rfl⟩

lemma below (hn : rad n = 1) (hd : d ≤ b.nominal n + δ) : 1 / 2 < 2 * m - s.ε * d :=
  (b.roof _ (act_unit s.t hn)).trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hd s.pos.le) _)

lemma inv_range (hd : 1 / 2 < d) : d⁻¹ ∈ Ioo 0 2 := by
  have dpos : 0 < d := by rarith [hd]
  exact ⟨inv_pos.mpr dpos, by rw [inv_eq_one_div, div_lt_iff₀ dpos]; rarith [hd]⟩

lemma level_below (hn : rad n = 1) (hd : d ≤ b.nominal n + δ) :
    level m s.ε d ∈ Ioo 0 2 := inv_range (b.below hn hd)

lemma mono (hn : rad n = 1) :
    StrictMonoOn (level m s.ε) (Iic (b.nominal n + δ)) := by
  intro d hd d' hd' h
  exact inv_strictAnti₀ (by rarith [b.below hn hd'])
    (by rarith [h * s.pos])

lemma depth_level (s : Shot) : depth m s.ε (level m s.ε d) = d := by
  rw [depth, level, inv_inv, sub_sub_cancel, mul_div_cancel_left₀ _ s.pos.ne']

namespace Wide
variable {b} (h : b.Wide d n)
include h

lemma low : 1 / 2 < 2 * m - s.ε * d := b.below h.unit h.range.2
lemma pos : 0 < 2 * m - s.ε * d := by rarith [h.low]

lemma levels : level m s.ε d ∈ Ioo 0 2 := inv_range h.low

lemma cd {k} : ContDiffAt ℝ k (level m s.ε) d :=
  (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv h.pos.ne'

lemma frame_W : W (b.frame d n) = level m s.ε d := W_ap _ h.levels.2 h.unit
lemma frame_N : N (b.frame d n) = n := N_ap _ h.levels.2 h.unit

lemma above : (2 * m)⁻¹ ≤ level m s.ε d := by
  rw [← level_zero s]
  exact (b.mono h.unit).monotoneOn (b.rim_top h.unit).wide.range.2 h.range.2 h.range.1

lemma strict (hd : 0 < d) : (2 * m)⁻¹ < level m s.ε d := by
  rw [← level_zero s]
  exact b.mono h.unit (b.rim_top h.unit).wide.range.2 h.range.2 hd

lemma cover (hw : w ∈ Icc ((2 * m)⁻¹) (level m s.ε d)) :
    ∃ t ∈ Icc 0 d, level m s.ε t = w := by
  rw [← level_zero s] at hw
  apply intermediate_value_Icc h.range.1 _ hw
  intro t ht
  exact (Wide.cd (k := 0) (show b.Wide t n from ⟨h.unit, ht.1, ht.2.trans h.range.2⟩))
    |>.continuousAt |>.continuousWithinAt

end Wide

lemma edge_strict (hn : rad n = 1) : (2 * m)⁻¹ < b.cut.edge n := by
  rw [b.edge hn]; exact (b.last_top hn).wide.strict (b.last_pos hn)

lemma rim_frame (hz : z 0 = 0) (hw : W z = (2 * m)⁻¹) :
    ∃ n, rad n = 1 ∧ b.frame 0 n = z := by
  have hu := rad_N (hw.trans_lt b.aim.last_lt)
  exact ⟨_, hu, by rw [frame, level_zero s, ← hw, ← hz, ap_WN]⟩

variable [Static.API]

lemma regular : b.cut.Regular a.k where
  bounds hn := ⟨s.seam_pos, b.aim.seam_strict.trans (b.edge_strict hn),
    by rw [b.edge hn]; exact (b.last_top hn).wide.levels.2⟩
  seam_cd _ := contDiffAt_const
  edge_cd {n} hn := by
    have hu : rad (dir n) = 1 := by rwa [dir_eq hn]
    have h := (b.last_top hu).wide
    exact ((h.cd.comp _ (b.last_cd hu)).of_le a.kn).comp n
      (contDiffAt_dir (rad_pos_iff.mp (hn.symm ▸ zero_lt_one)))

lemma lo : b.cut.lo = s.lower := by
  ext z
  refine ⟨fun h => ⟨h.1.1, h.1.2.2.1, h.2⟩, fun h => ?_⟩
  have hn := rad_N (Shot.lower_lt b.aim.seam_lt h)
  rw [← ap_WN z, h.1]
  exact b.regular.ap_lo hn h.2

lemma middle_hi (hz : z ∈ s.middle m) : z ∈ b.cut.hi := by
  have hn := rad_N (b.aim.middle_lt hz)
  rw [← ap_WN z, hz.1]
  exact b.regular.ap_hi hn ⟨hz.2.1, hz.2.2.trans (b.edge_strict hn).le⟩

lemma fly_hi (hp : s.Middle a.R p) : s.fly .future p ∈ b.cut.hi :=
  b.middle_hi (hp.fly_mem b.aim)

lemma Top.hi {b : Stage a r m δ s} (h : b.Top d n) :
    b.frame d n ∈ b.cut.hi := by
  apply b.regular.ap_hi h.unit ⟨b.aim.seam_strict.le.trans h.wide.above, ?_⟩
  rw [b.edge h.unit]
  exact (b.mono h.unit).monotoneOn h.wide.range.2 (b.last_top h.unit).wide.range.2 h.range.2

lemma hi_cover (hz : z ∈ b.cut.hi) :
    (∃ p, s.Middle a.R p ∧ s.fly .future p = z) ∨
    ∃ d n, b.Top d n ∧ b.frame d n = z := by
  rcases le_total (W z) ((2 * m)⁻¹) with h | h
  · exact Or.inl (b.aim.middle_cover ⟨hz.1.1, hz.2, h⟩)
  have hn := rad_N hz.1.2.1
  obtain ⟨d, hd, e⟩ := (b.last_top hn).wide.cover
    ⟨h, by rw [← b.edge hn]; exact hz.1.2.2.2⟩
  exact Or.inr ⟨d, _, ⟨hn, hd⟩, by rw [frame, e, ← show z 0 = 0 from hz.1.1, ap_WN]⟩

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
