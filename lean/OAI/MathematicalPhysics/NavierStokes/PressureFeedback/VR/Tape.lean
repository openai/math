module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Track
public import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.FrequencyBand

/-!
# Globalization

Smoothly peg time through collars, taper the spatial patch, and
extend the tape to all time and space. We will then have a common
setup for regularization. Crucially, preserve the value prices on
time derivatives (even though the time aperture can be very small).

One extension lemma for both field and derivative. The latter
acquires the playback speed as a scalar gain factor, in addition
to the spatial taper.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VR

open Set Analysis.AsymptoticField Filter
open scoped FastCol Cache Topology

variable [Scale] {I : Set 𝓡}

/-! ## Playback speed -/

structure Gain (g : 𝓡 → 𝓡) : Prop where
  reg : Regular g
  cost : ∀ᶠ r in atTop, ∀ t, JetBound {v | ‖v‖ ≤ Real.exp (-r)} g t 1

theorem Gain.size {g} (h : Gain g) (t) : ‖g t‖ ≤ 1 :=
  let ⟨_, q⟩ := h.cost.exists; (q t).norm

theorem unity : Gain (fun _ => 1) :=
  ⟨.const _, .of_forall fun _ _ => (JetBound.const _).mono norm_one.le⟩

/-- A window with collars to hold the playback still at the ends. -/
structure Hold (I : Set 𝓡) where
  lo : 𝓡
  a : 𝓡
  z : 𝓡
  hi : 𝓡
  l : lo < a
  ord : a < z
  r : z < hi
  sub : Icc lo hi ⊆ I

namespace Hold

variable (u : Hold I)

def live := Icc u.a u.z

def time := cclip u.lo u.a u.z u.hi
def speed := dirDerivWithin univ 1 u.time

theorem reg : Regular u.time := cclip.reg _ _ _ _

theorem lands (t) : u.time t ∈ I :=
  u.sub (cclip.mem u.l u.r (u.l.le.trans (u.ord.le.trans u.r.le)) t)

theorem on {t} (h : t ∈ u.live) : u.time t = t :=
  cclip.fix u.l u.r h

theorem speed_on {t} (h : t ∈ u.live) : u.speed t = 1 := by
  refine (col_uniqueDiffOn_Icc u.ord t h).eq_deriv _
    (hasDerivAt_dirDerivWithin (u.reg.regAt univ_mem).diff).hasDerivWithinAt ?_
  exact (hasDerivAt_id' t).hasDerivWithinAt.congr_of_mem (fun _ hx => u.on hx) h

private theorem rate : ∀ᶠ r in atTop, ∀ t,
    CJetOffset {v | ‖v‖ ≤ Real.exp (-r)} u.time t (Real.exp (-r)) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  have e {a b : 𝓡} (p : a < b) := h.eventually
    (ge_mem_nhds (norm_pos_iff.mpr (sub_pos.mpr p).ne'))
  filter_upwards [e u.l, e u.r] with r rl ru t
  exact cclip.offset u.l u.r (Real.exp_pos _) rl ru

theorem gain : Gain u.speed where
  reg := u.reg.cds_univ isOpen_univ [1]
  cost := u.rate.mono fun _ j t => by
    simpa [(Real.exp_pos _).ne'] using! (j t).dirDerivWithin_ball (Real.exp_pos _) 1

def point (x : Pt) : Pt := (u.time x.1, x.2)

theorem get (o : IsOpen I) {a b} (h : a < b) (s : Icc a b ⊆ I) :
    ∃ u : Hold I, u.live = Icc a b := by
  obtain ⟨l, r, hl, hr, wide⟩ := widen_Icc o h.le s
  obtain ⟨lo, lo₁, lo₂⟩ := exists_between hl
  obtain ⟨hi, hi₁, hi₂⟩ := exists_between hr
  exact ⟨⟨lo, a, b, hi, lo₂, h, hi₁, (Icc_subset_Ioo lo₁ hi₂).trans wide⟩, rfl⟩

theorem live_sub : u.live ⊆ I := fun _ h => u.on h ▸ u.lands _

end Hold

/-! ## Feeding in scalar fields -/

namespace Screen

def glaze (s : Screen) (p : AsymptoticVector3) := cramp (-0.8) 0.1 (-s.C p)

theorem glaze_one {s : Screen} {p} (b : p ∈ lit s) : s.glaze p = 1 := by
  change s.C p ≤ 0.7 at b
  exact cramp.right (by norm_num) ((le_of_eq (by norm_num)).trans (neg_le_neg b))

theorem glaze_zero {s : Screen} {p} (b : 0.8 ≤ s.C p) : s.glaze p = 0 :=
  cramp.left (by norm_num) (neg_le_neg b)

end Screen

open Screen

/-- Playback through the hold interval, with taper at patch
boundary and time gain. -/
def feed (s : Screen) (u : Hold I) (g : 𝓡 → 𝓡) (f : Pt → 𝓡) (x : Pt) :=
  g x.1 * s.glaze x.2.1 * f (u.point x)

abbrev extend (s : Screen) (u : Hold I) := feed s u (fun _ => 1)

variable {s : Screen} {u : Hold I} {g : 𝓡 → 𝓡}
variable {x : Pt} {f : Pt → 𝓡}

theorem feed_on (hx : x ∈ scope u.live (lit s)) (hg : g x.1 = 1) :
    feed s u g f x = f x := by
  rw [feed, Hold.point, u.on hx.1, hg, glaze_one hx.2.1, one_mul, one_mul]

theorem feed_zero (hx : 0.8 ≤ s.C x.2.1) : feed s u g f x = 0 := by
  rw [feed, glaze_zero hx, mul_zero, zero_mul]

variable [k : Params] {Ω : Set AsymptoticVector3} {v B : ℝ}

namespace Patch

variable (P : Patch s Ω)
include P

theorem glaze_cost (p) :
    JetBound {v | ‖v‖ ≤ (bill 600)⁻¹} s.glaze p 1 :=
  JetBound.comp_ball (g := cramp (-0.8) 0.1) (f := fun p => -s.C p)
    (cramp.jetNorm (by norm_num)) (P.screen.c_mark.jet _).neg

theorem lamp : Regular (s.C ∘ lab) :=
  P.screen.c_mark.reg.after (RegularOn.id.clm lab)

theorem black (hx : x.2.1 ∉ Ω) :
    feed s u g f =ᶠ[𝓝 x] fun _ => 0 := by
  have b : 0.8 < s.C x.2.1 :=
    lt_of_not_ge fun h => hx (P.on (h.trans (by norm_num)))
  exact eventually_of_mem ((continuousOn_univ.mp P.lamp.continuousOn).tendsto x
    (le_mem_nhds b)) fun _ h => feed_zero h

/-- Compare on one orbit; only need a comparison where
the input field is used. -/
theorem feed_eq {t p α β}
    (e : p ∈ Ω → f (u.time t, p, α) = f (u.time t, p, β)) :
    feed s u g f (t, p, α) = feed s u g f (t, p, β) := by
  by_cases h : p ∈ Ω
  · exact congrArg (g t * s.glaze p * ·) (e h)
  · exact (P.black h).self_of_nhds.trans (P.black h).self_of_nhds.symm

variable (u) (e : Gain g)
include e

theorem feed_regular (h : RegularOn f (scope I Ω)) :
    Regular (feed s u g f) := by
  refine regularOn_split uniqueDiffOn_univ P.lamp.ni P.lamp.continuousOn
    (show (0.8:𝓡) < 0.9 by norm_num) ?_
    (.congr (.const 0) fun _ hx => feed_zero hx.2.le)
  have glaze : Regular (s.glaze ∘ lab) :=
    (cramp.reg _ _).after P.lamp.neg
  exact ((e.reg.after RegularOn.id.fst).mul (glaze.mono (subset_univ _))).mul
    (h.comp ((u.reg.after RegularOn.id.fst).prod RegularOn.id.snd)
      (fun _ hx => ⟨u.lands _, P.on hx.2.le, trivial⟩))

private theorem feed_price (h : Track s I Ω f B) (b : 0 ≤ B) (x : Pt) :
    StdBandR (fun z => feed s u g f (cycle x z)) ∧
    ∀ m : ℤ, ‖song m (feed s u g f) x‖ ≤ B * fade ^ m.natAbs := by
  by_cases hp : x.2.1 ∈ Ω
  · have size : ‖g x.1 * s.glaze x.2.1‖ ≤ 1 := by
      rw [norm_mul]
      exact ProductBound.le_one (e.size _) (norm_nonneg _) (P.glaze_cost _).norm
    exact h.scaled (x := u.point x) ⟨u.lands _, hp, trivial⟩ size (fun _ => rfl)
  · have z (w) : feed s u g f (cycle x w) = 0 := (P.black (x := cycle x w) hp).self_of_nhds
    simp only [song, z]
    exact ⟨StdBandR.const _, decay_tail (by simpa)⟩

variable [Separated k]

theorem feed_rates {U} (h : Rates s I (Ω ∩ U) v f) (fee : bill 600 ≤ v) :
    Rates s univ U v (feed s u g f) := by
  obtain ⟨r, A, j⟩ := h
  obtain ⟨t, rt, time, cost⟩ := ((eventually_ge_atTop r).and (u.rate.and e.cost)).exists
  refine ⟨t, max A 0, fun x hx => ?_⟩
  by_cases hp : x.2.1 ∉ Ω
  · exact ((JetBound.const 0).mono (by simp)).congr (P.black hp)
  have hv := le_trans (Real.exp_pos _).le fee
  let D := cap s t v x.2.1
  have id : PositiveOrderJetBound D (fun y => y) x D :=
    .id (cap_zero _ _ hv) subset_rfl
  have fst := id.clm (.fst ..) (R := {v | ‖v‖ ≤ Real.exp (-t)}) (fun _ hv => hv.1)
  have m : PositiveOrderJetBound D u.point x D := by
    refine ((((time _).comp fst).toMap.prod
      (id.clm (.snd ..) (mapsTo_image _ _))).mono ?_)
    rintro ⟨_, _⟩ ⟨a, d, b, h⟩
    exact ⟨a, h ▸ b.2⟩
  have weight : JetBound D (fun y => g y.1 * s.glaze y.2.1) x 1 := by
    refine (((cost _).comp (f := Prod.fst) fst).mul
      (JetBound.comp_linear lab (P.glaze_cost _) ?_)).mono
      (by rw [one_mul])
    rintro d ⟨_, a, b, _⟩
    change ‖d.2.1‖ ≤ _
    rw [norm_asymptoticVector3]
    exact max_le (a.trans (by trop [])) (b.trans (by trop [fee]))
  exact (weight.mul ((j (u.point x) ⟨u.lands _, ⟨not_not.mp hp, hx.2.1⟩, trivial⟩).comp
    (m.mono (cap_time rt)))).mono (by rw [one_mul]; exact le_max_left ..)

theorem feed_track (h : Track s I Ω f B) (b : 0 ≤ B) :
    Track s univ univ (feed s u g f) B where
  open_scope := by simp
  reg := (P.feed_regular u e h.reg).mono (subset_univ _)
  rates := P.feed_rates u e (by rw [inter_univ]; exact h.rates) (by trop [])
  quiet t _ _ _ a α β := P.feed_eq fun hp => h.quiet (u.lands t) hp a α β
  period := by
    rintro ⟨t, p, α⟩ _ i
    simp only [Prod.mk_add_mk, add_zero]
    exact P.feed_eq fun hp => by
      simpa only [Prod.mk_add_mk, add_zero] using h.period (u.time t, p, α) ⟨u.lands _, hp, trivial⟩ i
  band x _ := (P.feed_price u e h b x).1
  paid x _ := (P.feed_price u e h b x).2

theorem feed_pose (h : Pose s I Ω f B) (b : 0 ≤ B) :
    Pose s univ univ (feed s u g f) (B * bill 600) where
  toTrack := (P.feed_track u e h.toTrack b).mono (by trop [b])
  bright := by
    unfold Bright
    simp only [mem_univ, true_and]
    exact P.feed_rates u e h.bright (by trop [])
  frame j x _ := by
    by_cases hp : x.2.1 ∈ Ω
    · have hx : u.point x ∈ scope I Ω := ⟨u.lands _, hp, trivial⟩
      have r := h.reg.regAt (h.open_scope.mem_nhds hx)
      let w p := g x.1 * s.glaze p
      have jw : JetBound {v | ‖v‖ ≤ (bill 600)⁻¹} w x.2.1 1 :=
        ((JetBound.const _).mul (P.glaze_cost _)).mono (by rw [mul_one]; exact e.size _)
      have sideW := (jw.map.dirDerivWithin_ball (by trop []) (asymptoticUnitVec j)).norm
      rw [norm_asymptoticUnitVec] at sideW
      rw [side, step, ← label_dirDerivWithin ((P.feed_regular u e h.reg).regAt univ_mem)]
      change ‖dirDerivWithin univ _ (fun p => w p * f (u.time x.1, p, x.2.2)) _‖ ≤ _
      erw [jw.reg.cdr.dirDerivWithin_mul r.holdLeft.holdRight.cdr, label_dirDerivWithin r]
      have cost := h.frame j _ hx
      unfold side step at cost
      change ‖dirDerivWithin univ (asymptoticUnitVec j) w x.2.1 * f (u.point x) +
        w x.2.1 * dirDerivWithin univ (0, asymptoticUnitVec j, 0) f (u.point x)‖ ≤ _
      trop [sideW, jw.norm, cost, h.size hx]
    · have z : side j (feed s u g f) x = 0 :=
        (cds_congr_nhds (P.black hp) [_]).trans (dirDerivWithin_const ..)
      rw [z, norm_zero]
      trop [b]

end Patch

theorem roll_extend (P : Patch s Ω) (u : Hold I) (o : IsOpen (scope I Ω))
    (h : RegularOn f (scope I Ω)) {f'} (e : EqOn (roll f) f' (scope I Ω)) :
    roll (extend s u f) = feed s u u.speed f' := by
  funext x
  by_cases hp : x.2.1 ∈ Ω
  · refine (hasDerivAt_dirDerivWithin_left ((P.feed_regular u unity h).regAt univ_mem).diff).unique ?_
    have hx : u.point x ∈ scope I Ω := ⟨u.lands _, hp, trivial⟩
    have d : HasDerivAt (fun t => f (t, x.2)) (f' (u.point x)) (u.time x.1) :=
      e hx ▸ hasDerivAt_dirDerivWithin_left (h.regAt (o.mem_nhds hx)).diff
    have du : HasDerivAt u.time (u.speed x.1) x.1 :=
      hasDerivAt_dirDerivWithin (u.reg.regAt univ_mem).diff
    rw [feed, mul_assoc, mul_left_comm, mul_comm (u.speed x.1),
      ← one_mul (s.glaze x.2.1)]
    exact (d.comp _ du).const_mul (1 * s.glaze x.2.1)
  · rw [(P.black (x := x) (u := u) (g := u.speed) (f := f') hp).self_of_nhds]
    exact (cds_congr_nhds (P.black hp) [_]).trans (dirDerivWithin_const ..)

/-! ## Global scalar fields -/

/-- A field stays unchanged near each end of time, and lives
on a bounded label patch. -/
structure Boxed (f : Pt → 𝓡) : Prop where
  cut (x : Pt) : f x ≠ 0 → ‖x.2.1‖ ≤ bill 600
  left : ∃ l, ∀ t ≤ l, ∀ q, f (t, q) = f (l, q)
  right : ∃ r, ∀ t ≥ r, ∀ q, f (t, q) = f (r, q)

theorem extend_boxed (hs : s.Ok) (u : Hold I) (f) :
    Boxed (extend s u f) where
  cut _ ne := hs.c_mark.cut _ fun e => ne (feed_zero (by rw [e]; norm_num))
  left := by
    have h {t} (a : t ≤ u.lo) : u.time t = u.lo :=
      cclip.left u.l u.r (u.l.le.trans u.ord.le) a
    exact ⟨u.lo, fun _ a _ => by simp only [extend, feed, Hold.point, h a, h le_rfl]⟩
  right := by
    have h {t} (a : u.hi ≤ t) : u.time t = u.hi :=
      cclip.right u.l u.r (u.ord.le.trans u.r.le) a
    exact ⟨u.hi, fun _ a _ => by simp only [extend, feed, Hold.point, h a, h le_rfl]⟩

namespace Ready

variable {R : 𝓡 → ℝ} {y : Footage} {l : Stage}
variable (r : Ready s I Ω R y l)
include r

theorem op : IsOpen (scope I Ω) := scope_open r.isOpen r.patch.isOpen

theorem play (u : Hold I) (i) :
    roll (extend s u (fun x => y.Y x i)) = feed s u u.speed (fun x => y.dot x i) :=
  roll_extend r.patch u r.op (r.look.Y.reg.apply i)
    (fun _ hx => roll_Y (r.look.Y.reg.regAt (r.op.mem_nhds hx)) i)

variable [Separated k]

theorem global_pose (u : Hold I) (i) :
    Pose s univ univ (extend s u (fun x => y.Y x i)) (price * bill 600) :=
  r.patch.feed_pose u unity (r.look.pose r.op i) (by trop [])

theorem global_vel (u : Hold I) (i) :
    Pose s univ univ (roll (extend s u (fun x => y.Y x i))) (price * bill 600) := by
  rw [r.play]
  exact r.patch.feed_pose u u.gain (r.look.pose_t r.patch.screen r.op i) (by trop [])

/-! ### The static shift -/

theorem u_decay (x) (hx : x ∈ scope I Ω) (i) :
    Decay fun z => y.u (cycle x z) i := by
  have h := r.look.movement x hx
  simp only [h.no_probe]
  exact Decay.const _ ((norm_le_pi_norm _ _).trans (h.u.trans (by trop [])))

theorem u_track (v : Hold I) (i) :
    Track s univ univ (extend s v (fun x => y.u x i)) price :=
  r.patch.feed_track v unity
    ((r.look.u.apply i).track r.op (fun x hx => r.u_decay x hx i)) (by trop [])

omit [Separated k] in
theorem u_out (v : Hold I) (i) {x} (b : i = 2 ∨ -0.9 ≤ s.A x.2.1) :
    extend s v (fun x => y.u x i) x = 0 := by
  by_cases hp : x.2.1 ∈ Ω
  · have d := r.look.movement (v.point x) ⟨v.lands _, hp, trivial⟩
    unfold extend feed
    dsimp only
    rcases b with rfl|b
    · rw [d.horiz, mul_zero]
    · rw [not_ne_iff.mp (fun ne => (d.live ne).not_ge b), Pi.zero_apply, mul_zero]
  · exact (r.patch.black hp).self_of_nhds

theorem u_sharp (v : Hold I) (i) :
    Rates s univ univ (bill 875) (extend s v (fun x => y.u x i)) := by
  have bright : Rates s univ {p | tight s p} (bill 875) (extend s v (fun x => y.u x i)) :=
    r.patch.feed_rates v unity (r.look.u_tight.apply i) (by trop [])
  obtain ⟨d, A, j⟩ := bright
  refine ⟨d, max A 0, fun x _ => ?_⟩
  by_cases b : -0.9 < s.A x.2.1
  · refine ((JetBound.const 0).mono (by simp)).congr ?_
    filter_upwards [lab.continuous.tendsto x (r.patch.screen.hush_open.mem_nhds b)]
      with t (ht : -0.9 < s.A t.2.1)
    exact r.u_out v i (.inr ht.le)
  · exact (j x ⟨trivial, .inl ((le_of_not_gt b).trans (by norm_num)), trivial⟩).mono
      (le_max_left ..)

omit [Separated k] in
theorem u_mean (i) {x} (hx : x ∈ scope I Ω) :
    mean (fun t => y.u t i) x = y.u x i :=
  mean_const fun z => congrFun ((r.look.movement x hx).no_probe z) i

/-! ### Static data -/

omit [Separated k] in
theorem stream_boxed : Boxed (still l.stream) where
  cut x := r.launch.cut x.2
  left := ⟨0, fun _ _ _ => rfl⟩
  right := ⟨0, fun _ _ _ => rfl⟩

variable (u : Hold I)

theorem residual_track (i) :
    Track s univ univ (extend s u fun x => still l.residual x i) price :=
  r.patch.feed_track u unity (((r.focus.signal.apply i).shrink (subset_univ _)).track r.op
    (fun x hx => r.focus.decay x ⟨trivial, hx.2⟩ i)) (by trop [])

omit [Separated k] in
theorem residual_size (i x) :
    ‖extend s u (fun x => still l.residual x i) x‖ ≤ (bill 865)⁻¹ := by
  by_cases hp : x.2.1 ∈ Ω
  · rw [extend, feed, one_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (r.patch.glaze_cost _).norm).trans
      ((norm_le_pi_norm _ _).trans (r.focus.bound x.2 hp))
  · rw [extend, (r.patch.black (x := x) hp).self_of_nhds, norm_zero]
    exact inv_nonneg.mpr (Real.exp_pos _).le

end Ready

theorem Screen.Ok.global_patch (hs : s.Ok) : Patch s univ :=
  ⟨hs, isOpen_univ, fun _ _ => trivial, fun _ => trivial⟩

end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
