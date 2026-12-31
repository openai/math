module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store.Windows

/-!
# How waves hit the wall

Reflecting proof (ADS G end). Near the wall, and for each
wave label, we either
* have a potential impact (`Zone`), at a particular chord;
* have no impact (`Mute`).

These overlap to give wide and liftable control. In a potential impact we
can turn by a rigid motion to identify the region with a patch inside
the badge of a single encounter. Legs and wave fields replay from that
encounter.

* `box`: the alignment
* `bridge`: capsule chart alignment with **both** leg portals
* `impact_phase`, `impact_lift`, `impact_dg`, `impact_cloth`: replay
* `impact_key`, `slope_impact`: alignment of wall potential and pressure

So the compatibility of wall collapse and Yang–Mills response only
needs the one-encounter work and a rigid transport calculation.
We also check phase matching at the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen Drums
open scoped Matrix

variable [Request] [Design] [Block]

/-!
## Nearest snap

Picking a nearest integer and making possible ties harmless.
-/

section

open Ultra

def snap (x : K) : K := K.floor (x + 1/2)

def distZ (x : K) := |x - snap x|

def Candidate (x i : K) := IntK i ∧ |x-i| ≤ 1/2

variable {x i j : K}

lemma Candidate.tie (a : Candidate x i) (b : Candidate x j) (e : i < j) :
    |x-i| = 1/2 ∧ |x-j| = 1/2 := by
  have p := abs_le.mp a.2
  have q := abs_le.mp b.2
  have r := a.1.add_one_le b.1 e
  constructor
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

theorem candidate (y) : Candidate y (snap y) := by
  refine ⟨.floor _, abs_le.mpr ?_⟩
  unfold snap
  constructor
  · linarith [K.floor_le (y+1/2)]
  · linarith [K.lt_floor_add_one (y+1/2)]

theorem Candidate.snap_or (a : Candidate x i) :
    snap x = i ∨ (distZ x = 1/2 ∧ |x-i| = 1/2) := by
  rcases lt_trichotomy (snap x) i with h|h|h
  · exact .inr ((candidate _).tie a h)
  · exact .inl h
  · exact .inr (a.tie (candidate _) h).symm

theorem snap_eq (a : IntK i) (b : |x-i| < 1/2) : snap x = i :=
  (Candidate.snap_or ⟨a, b.le⟩).resolve_right fun h => b.ne h.2

lemma snap_raw {v : Hy ℝ} (e : Reads x v) : ∃ i, Candidate x i ∧ Reads i (↑(round v)) := by
  have m : Moderate (v - ↑(round v)) :=
    (Moderate.const (1/2)).of_bound
      (.of_abs_le (.of_forall ((abs_sub_round _).trans (le_abs_self _))))
  obtain ⟨b, hb⟩ := m.exists_value
  have r : Reads (x-b) (↑(round v)) := (e.sub hb).congr (.of_forall (sub_sub_cancel ..))
  refine ⟨_, ⟨⟨_, r⟩, ?_⟩, r⟩
  rw [sub_sub_cancel]
  exact hb.abs.le (.div .one (.ofNat _) (by norm_num)) (.of_forall (abs_sub_round _))

theorem snap_lift : LiftsOn snap {x | distZ x < 1/2} := by
  refine ⟨fun y => ↑(round y), fun _ a _ e => ?_⟩
  obtain ⟨i, c, r⟩ := snap_raw e
  rw [c.snap_or.resolve_right fun h => (ne_of_lt a) h.1]; exact r

theorem distZ_lift : Lifts distZ := by
  refine ⟨fun y => |y - ↑(round y)|, fun x _ _ e => ?_⟩
  obtain ⟨i, c, r⟩ := snap_raw e
  have h : distZ x = |x-i| := c.snap_or.elim (by rintro rfl; rfl) (fun h => h.1.trans h.2.symm)
  rw [h]
  exact (e.sub r).abs

theorem snap_add {m} (a : IntK m) : snap (x+m) = snap x + m := by
  unfold snap
  apply le_antisymm
  · rw [← sub_le_iff_le_add, ((IntK.floor _).sub a).le_floor_iff, sub_le_iff_le_add,
      add_right_comm x (1/2)]
    exact K.floor_le _
  · rw [((IntK.floor _).add a).le_floor_iff, add_right_comm x]
    exact add_le_add_left (K.floor_le _) _

end

/-!
## Position relative to impacts

Window lag measured with respect to the wall cuts.
-/

section
open scoped RealArith

variable [Aria]

abbrev label := Aria.booth.qWall

def gapWall (j : K) (x : KV 4) := (label x - ticks.center j) / ticks.pitch

variable [Loom] [Dress] [Wire] [Tor.Actual] [Nest] [Nest.OK]

lemma wallStored : Stored (-deposit) deposit ticks.spacePer Aria.booth.wall := by
  have h := Nest.OK.ready.wall
  rw [Nest.OK.booth] at h; exact h

theorem label_lifts : Lifts label :=
  (LiftsOn.id.apply 0).add wallStored.lift

theorem label_shift (x) {n} (a : IntK n) :
    label (shiftT (n*ticks.period) x) = label x + n*ticks.period := by
  let v := vec4 (n*ticks.period) (0:K) 0 0
  have h := wallStored.tile (ticks.space_true.trans
    ((ticks.slides_trueSpace (v:=v)).mpr ⟨_, a, rfl⟩)) x
  rw [label, Booth.qWall, show shiftT (n*ticks.period) x = x+v from ?_, h]
  · change x 0 + (n*ticks.period) + _ = _; exact add_right_comm ..
  · rw [shiftT]
    funext i; fin_cases i <;> simp [v, vec4] <;> rfl

open Metro Cabinet

variable [ArcTheory] {x y : KV 4}

theorem label_slide (a : y ∈ disc R x) :
    High cost (label y - label x) := by
  have w (z) : Token deposit (-deposit) Aria.booth.wall z :=
    ⟨wallStored.hol _, fun y _ => wallStored.price y⟩
  unfold label Booth.qWall; rw [add_sub_add_comm]
  refine ((High.apply a 0).mono gap.le).add ?_
  exact ((w x).hol.high_sub_of_difZ (fun z _ _ h => ((w z).dif h).price)
    (disc_anti (by rarith [allowance, base]) a) mem_disc_self a).mono (by rarith [allowance])

variable [Aurora] [Aria.Sound]

theorem gap_slide (j) (a : y ∈ disc R x) :
    High 0 (gapWall j y - gapWall j x) := by
  rw [gapWall, gapWall, ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
  exact ((label_slide a).mul_price (show Price (-cost) _ from Aria.Sound.frugal.pitch)).mono
    (by rarith)

theorem lag_near [FrameTheory] (i j) (a : x ∈ story) :
    High 0 (lag i j x - gapWall j x) := by
  have b := breach a
  have e : lag i j (edgePoint x) = gapWall j (edgePoint x) := by
    rw [lag, wall_lag _ (edge_wall b.around)]
    rfl
  exact (slide i j b.edge_disc).sub_symm.sub_trans (by rw [e]; exact gap_slide j b.edge_disc)

end

/-!
## Addressing a wave box

Which chord, how close to the impact front.
-/

section

variable [Aria]

/-- Center offset in period units. -/
def pin (l : Label K) (x : KV 4) :=
  (label x - ticks.center l.slot.chord)/ticks.period

def address (l : Label K) (x : KV 4) := l.slot.chord + snap (pin l x) * ticks.beats

def radius (l x) := |gapWall (address l x) x|

variable [Aurora] [Aria.Sound]

theorem wstep : 2 < ticks.step := by
  rw [step]
  exact lt_of_lt_of_le (by norm_num : (2:K) < 0.999 * 3)
    (mul_le_mul good.lam_mem.1 Bed.pi_bounds.1.le (by norm_num) lam_pos.le)

theorem wperiod : 2 < ticks.period := by
  rw [good.period_eq, mul_left_comm, ← step]
  exact wstep.trans_le (le_mul_of_one_le_left (by linarith [wstep]) (by linarith [good.beats_ge]))

theorem gap_small {p b : K} (a : |b / ticks.pitch| ≤ 2) (hp : 2 < p) :
    |b / p| < 1/2 := by
  have hp' : 0 < p := zero_lt_two.trans hp
  rw [abs_div, abs_of_pos good.pitch_pos, div_le_iff₀ good.pitch_pos] at a
  rw [abs_div, abs_of_pos hp', div_lt_iff₀ hp']
  linarith [good.pitch_le]

theorem pin_sub (l x m) :
    pin l x - m = (label x - ticks.center (l.slot.chord + m * ticks.beats)) / ticks.period := by
  rw [pin, center_plus, sub_add_eq_sub_sub, sub_div _ (_*_), mul_div_cancel_right₀ _ period_pos.ne']

theorem radius_formula (l x) :
    radius l x = distZ (pin l x)*ticks.period/ticks.pitch := by
  unfold radius distZ
  rw [pin_sub, abs_div, abs_of_pos period_pos, div_mul_cancel₀ _ period_pos.ne']
  rw [gapWall, abs_div, abs_of_pos good.pitch_pos]; rfl

variable [Loom] [Dress]

section
variable [Wire] [Tor.Actual] [Nest] [Nest.OK]

omit [Aria] [Aurora] [Aria.Sound] [Loom] [Dress] [Wire] [Tor.Actual] [Nest] [Nest.OK] in
theorem chord_lifts : Lifts (fun l : Label K => l.slot.chord) :=
  LiftsOn.id.fst.fst.snd.fst

theorem pin_lifts : Lifts (Function.uncurry pin) :=
  ((LiftsOn.id.snd.post label_lifts).sub ((LiftsOn.const _).add
    ((LiftsOn.id.fst.post chord_lifts).mul (.const _)))).div (.const _) fun _ _ => period_pos.ne'

theorem radius_lifts : Lifts (Function.uncurry radius) :=
  (((pin_lifts.post distZ_lift).mul (.const _)).div (.const _) fun _ _ => good.pitch_pos.ne').congr
    fun _ _ => (radius_formula ..).symm

theorem address_lifts :
    LiftsOn (Function.uncurry address) {x | radius x.1 x.2 ≤ 2} := by
  refine (LiftsOn.id.fst.post chord_lifts).add
    ((snap_lift.comp (pin_lifts.restrict _) ?_).mul (.const _))
  intro x a
  change distZ (pin _ _) < _
  rw [distZ, pin_sub]
  exact gap_small a wperiod
end

variable [Beacon] [Lens] [Aria.OK] {l : Label K} {x y : KV 4} {j : K}

omit [Aria.Sound] in
theorem chord (l x) : Chord l (address l x) :=
  ⟨_, (candidate _).1, by rw [address, Aria.OK.beats]⟩

theorem locate (c : Chord l j) (a : |gapWall j x| ≤ 2) : address l x = j := by
  obtain ⟨m, hm, e⟩ := c
  rw [← Aria.OK.beats] at e; subst j
  rw [address, snap_eq hm]
  rw [pin_sub]; exact gap_small a wperiod

variable [Wire] [Tor.Actual] [Nest] [Nest.OK]

omit [Beacon] [Lens] [Aria.OK] in
theorem address_shift (l x) {n} (a : IntK n) :
    address l (shiftT (n*ticks.period) x) = address l x + n*ticks.beats := by
  unfold address pin
  rw [label_shift x a, add_sub_right_comm, add_div, mul_div_cancel_right₀ _ period_pos.ne',
    snap_add a, add_mul, add_assoc]

omit [Beacon] [Lens] [Aria.OK] in
theorem radius_shift (l x) {n} (a : IntK n) :
    radius l (shiftT (n*ticks.period) x) = radius l x := by
  unfold radius gapWall
  rw [address_shift l x a, center_plus, label_shift x a, add_sub_add_right_eq_sub]

end

/-!
## Impact zones

An overlapping cover with the label and address under control, or definite non-impact.
-/

section

variable [Aria]

/-- The whole disc can use this capsule. -/
structure Zone (l : Label K) (j : K) (x : KV 4) : Prop where
  all {y} : y ∈ disc R x → y ∈ story ∧ address l y = j ∧ |gapWall j y| ≤ 5/4

/-- No impact through this disc. -/
structure Mute (l : Label K) (x : KV 4) : Prop where
  all {y} : y ∈ disc R x → y ∈ story ∧ 3/4 ≤ radius l y

variable {x y : KV 4} {l : Label K} {j : K}

theorem Zone.mem (a : Zone l j x) : x ∈ story := (a.all mem_disc_self).1
theorem Zone.index (a : Zone l j x) : address l x = j := (a.all mem_disc_self).2.1
theorem Zone.bound (a : Zone l j x) : |gapWall j x| ≤ 5/4 := (a.all mem_disc_self).2.2
theorem Zone.radius_eq (a : Zone l j x) : radius l x = |gapWall j x| := by rw [radius, a.index]

theorem Mute.mem (a : Mute l x) : x ∈ story := (a.all mem_disc_self).1
theorem Mute.bound (a : Mute l x) : 3/4 ≤ radius l x := (a.all mem_disc_self).2

theorem Zone.next (a : Zone l j x) (e : y ∈ disc R x) : Zone l j y :=
  ⟨fun f => a.all (disc_subset e f)⟩

theorem Mute.next (a : Mute l x) (e : y ∈ disc R x) : Mute l y :=
  ⟨fun f => a.all (disc_subset e f)⟩

open Filter

theorem Zone.often (a : Zone l j x) : ∀ᶠ y in nhdsZ x, Zone l j y :=
  mem_nhdsZ.mpr ⟨_, fun _ => a.next⟩

theorem Mute.often (a : Mute l x) : ∀ᶠ y in nhdsZ x, Mute l y :=
  mem_nhdsZ.mpr ⟨_, fun _ => a.next⟩

variable [Aurora] [Loom] [Dress] [Beacon] [Lens] [Aria.OK]

theorem Zone.chord (a : Zone l j x) : Chord l j :=
  a.index ▸ Store.chord l x

variable [Aria.Sound] [Nest] [Wire] [Tor.Actual] [Nest.OK] [ArcTheory] [FrameTheory]

theorem covering (a : x ∈ story) (n : Chord l j) (h : |gapWall j x| ≤ 1.1) :
    Zone l j x := by
  refine ⟨fun {y} b => ?_⟩
  have e : |gapWall j y| ≤ 5/4 := by linarith [bump (gap_slide j b)]
  exact ⟨story_disc a b, locate n (by linarith), e⟩

theorem zone (a : x ∈ story) (h : radius l x ≤ 1.1) : Zone l (address l x) x :=
  covering a (chord l x) h

theorem mute (a : x ∈ story) (h : 0.8 ≤ radius l x) : Mute l x := by
  refine ⟨fun {y} b => ⟨story_disc a b, ?_⟩⟩
  by_contra! e
  have k : |gapWall (address l y) x| < 0.8 := by
    unfold radius at e; linarith [bump (gap_slide (address l y) b).sub_symm]
  rw [radius, locate (chord l y) (by linarith)] at h
  exact k.not_ge h

theorem split_zone (a : x ∈ story) (l) : (∃ j, Zone l j x) ∨ Mute l x := by
  rcases le_total (radius l x) 1.1 with h|h
  · exact .inl ⟨_, zone a h⟩
  · exact .inr (mute a (by linarith))

omit [Beacon] [Lens] [Aria.OK] in
theorem Zone.lag_le (a : Zone l j x) (i) :
    |lag i j x| ≤ 3/2 := by
  linarith [a.bound, bump (lag_near i j a.mem)]

theorem Zone.here (a : Zone l j x) (h : radius l x ≤ 0.45) (i) :
    Here l i 0.5 x :=
  here_iff.mpr ⟨_, a.chord, by rw [a.radius_eq] at h; linarith [bump (lag_near i j a.mem)]⟩

theorem radius_here {i b} (a : x ∈ story) (h : Here l i b x) (e : b ≤ 1) :
    radius l x < b + 1/100 := by
  obtain ⟨k, n, p⟩ := here_iff.mp h
  have r := bump (lag_near i k a).sub_symm
  rw [radius, locate n (by linarith)]
  linarith

theorem Mute.off (a : Mute l x) (i) : ¬ Here l i 0.5 x := fun h => by
  linarith [a.bound, radius_here a.mem h (by norm_num)]

end

/-!
## Box turn

A rigid alignment to the capsule.
-/

section

abbrev yaw := Rigid.yaw3

theorem yaw_add (s t) : yaw (s+t) = yaw s * yaw t := by
  apply vecExt3 <;> apply vecExt3 <;>
    simp [yaw, Rigid.yaw3, Matrix.mul_apply, Fin.sum_univ_three, K.cos_add, K.sin_add] <;> ring

theorem yaw_zero : yaw 0 = 1 := by simp [yaw, Rigid.yaw3_poly]

theorem yaw_neg (s) : yaw (-s) = (yaw s)ᵀ := by
  calc
    _ = yaw (-s) * yaw s * (yaw s)ᵀ := by rw [mul_assoc, Rigid.yaw3_mul_transpose, mul_one]
    _ = _ := by rw [← yaw_add, neg_add_cancel, yaw_zero, one_mul]

open Capsule (aim)

variable [Aria]

def clock (x : KV 4) := x 0 / ticks.lam
def angle (x : KV 4) := ticks.yaw * clock x
def backAngle (j : K) := -(ticks.yaw * (j*K.pi))

/-- Body at an impact to capsule. -/
def box (l : Label K) (j : K) : Rigid :=
  Rigid.delay (-(ticks.lam * (j*K.pi))) * Rigid.yaw (backAngle j) * mirror l

abbrev seat (l j) := (box l j).φ

theorem box_ortho (l j) : (box l j).ortho = yaw (backAngle j) * (mirror l).ortho := by
  simp [box, yaw]

theorem box_shift (l j) : (box l j).shift = -(ticks.lam * (j*K.pi)) := by
  simp [box, mirror_time]

omit [Aria] in
theorem story_rigid {x} (h : x ∈ story) (T : Rigid) : T.φ x ∈ story := by
  change High R (z _); rw [Rigid.z_φ]; exact h

def wind (x) := yaw (angle x)

theorem yWall_eq (x) : ticks.yWall x = (wind x)ᵀ *ᵥ sdir x := by
  have e : -ticks.yaw * x 0 / ticks.lam = -angle x := by unfold angle clock; ring
  rw [Ticks.yWall, e, ← Rigid.φ_yaw, Rigid.sdir_φ, Rigid.ortho_yaw, wind, ← yaw_neg]

theorem yWall_space (x) : wind x *ᵥ ticks.yWall x = sdir x := by
  rw [yWall_eq, Matrix.mulVec_mulVec, wind, Rigid.yaw3_mul_transpose, Matrix.one_mulVec]

variable [Aurora] [Aria.Sound]

theorem clock_eq (l j x) : clock (seat l j x) = clock x - j*K.pi := by
  rw [clock, seat, Rigid.φ_zeroCoord, box_shift, clock]
  field_simp [lam_pos.ne']
  ring

theorem wind_through (l j x) :
    (box l j).ortho * wind x = wind (seat l j x) * (mirror l).ortho := by
  rw [box_ortho, mul_assoc]
  unfold wind
  rw [(Rigid.commute_yaw3 (mirror l).comm _).eq, ← mul_assoc, ← yaw_add]
  have e : backAngle j + angle x = angle (seat l j x) := by
    unfold angle backAngle; rw [clock_eq]; ring
  rw [e]

theorem yWall_seat (l j x) :
    ticks.yWall (seat l j x) = (mirror l).ortho *ᵥ ticks.yWall x := by
  rw [yWall_eq, seat, Rigid.sdir_φ, ← yWall_space x,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, wind_through]
  have e : (wind (seat l j x))ᵀ * wind (seat l j x) = 1 :=
    (Rigid.yaw _).transpose_mul
  rw [← mul_assoc, e, one_mul]

theorem box_period (l j) {n} (a : IntK n) :
    box l (j+n*ticks.beats) * Rigid.delay (n*ticks.period) = box l j := by
  apply Rigid.ext
  · rw [Rigid.shift_mul, Rigid.shift_delay, box_shift, box_shift, good.period_eq]
    ring
  · let y := (ticks.yaw * ticks.period / ticks.lam) / (2*K.pi)
    have c : IntK (-n*y) := a.neg.mul good.yaw_int
    have e : backAngle (j+n*ticks.beats) = backAngle j + (-n*y)*(2*K.pi) := by
      unfold backAngle y
      rw [good.period_eq]
      field_simp [lam_pos.ne', K.pi_pos.ne']
      ring
    have b : yaw ((-n*y)*(2*K.pi)) = 1 := by
      rw [yaw, Rigid.yaw3_poly, K.sin_int_mul_two_pi c, K.cos_int_mul_two_pi c]
      simp
    rw [Rigid.ortho_prod, Rigid.ortho_delay, mul_one, box_ortho, box_ortho, e, yaw_add, b, mul_one]

end

/-!
## Badge turn

Landing the box inside the badge.
-/

section

variable {x : KV 4}

theorem tall (a : x ∈ story) : 1 ≤ srad x := by
  have h : High 0 (K.pi/2 - srad x - 0) := by rw [sub_zero]; exact rim a
  have t := bump h
  rw [abs_zero] at t
  linarith [le_abs_self (K.pi/2 - srad x), Bed.pi_bounds.1]

variable [Aria] [Loom] [Dress] [Capsule] [Capsule.Fitted]

theorem clock_t (x) : Capsule.t x = clock x := by
  rw [Capsule.t, Capsule.Fitted.lam]; rfl

theorem aim_eq (a : x ∈ story) : (Capsule.aim x).1 = ticks.yWall x := by
  rw [Ticks.yWall, Capsule.Case.tray, Capsule.aim, Capsule.Fitted.yaw, clock_t, clock,
    mul_div_assoc]
  rw [← Rigid.φ_yaw, Rigid.srad_φ]; exact (zero_lt_one.trans_le (tall a)).ne'

variable [Aurora] [Aria.Sound]

theorem aim_seat (a : x ∈ story) (l j) :
    (Capsule.aim (seat l j x)).1 = (mirror l).ortho *ᵥ ticks.yWall x := by
  rw [aim_eq (story_rigid a (box l j))]
  exact yWall_seat l j x

variable [Lens] [Beacon] [Aria.OK] [AxK.Theory]

omit [Aria.OK] [AxK.Theory] in
theorem cut_seat [Shade] [Spoke] (a : x ∈ story) (l j) :
    Lens.cut (Capsule.aim (seat l j x)) = Lens.cut (Capsule.aim x) := by
  have e := aim_seat a l j
  rw [← aim_eq a, mirror] at e
  cases h : Slices.reverse l
  · congr 1; exact Subtype.ext (by simpa [h] using e)
  · conv_rhs => rw [← Spoke.cut_even]
    congr 1; apply Subtype.ext
    change _ = -(Capsule.aim x).val
    simpa [h, Matrix.neg_mulVec] using e

theorem label_formula (a : x ∈ story) :
    label x = ticks.lam * (clock x + (K.pi/2 - Lens.cut (Capsule.aim x))) := by
  have e : KSph.toSph (Aria.booth.yWall x) = Capsule.aim x := by
    change KSph.toSph (ticks.yWall _) = _
    rw [← aim_eq a, KSph.toSph_val_self]
  rw [label, Booth.qWall, Aria.OK.label x (realm (story_floor a)) (tall a),
    e, ← Aria.OK.lam, mul_add, clock, mul_div_cancel₀ _ lam_pos.ne']

variable [Shade] [Spoke]

theorem offset_seat (a : x ∈ story) (l j) : Capsule.offset (seat l j x) = gapWall j x := by
  rw [Capsule.offset, clock_t, clock_eq, cut_seat a, gapWall, label_formula a, station_tick.2,
    station_tick.1, post, ← mul_sub, mul_div_mul_left _ _ lam_pos.ne']
  ring

theorem Zone.badge {l j} (a : Zone l j x) : seat l j x ∈ Capsule.badge := by
  refine ⟨?_, High.mono (story_rigid a.mem (box l j)) (by unfold R; price [])⟩
  rw [offset_seat a.mem]
  exact scalar_two.of_abs_le (a.bound.trans ((by norm_num : (5:K)/4 ≤ 2).trans (le_abs_self _)))

end

/-!
## Box to portal

Identifying metric and Jacobians at an impact.
-/

section

omit [Request] [Design] [Block] in
theorem tint_eval {A Z B W I : Type} [Tint Z A] [Tint W B] [Hue A Z] [Hue B W]
    (f : A → I → B) (c : Z) (x : I) :
    tint f c x = Tint.pack (f (Tint.re c) x) (f (Tint.im c) x) := rfl

variable [Aria] [Loom] [Dress] [Capsule] [Capsule.Fitted] [Capsule.Chart]
variable [AxK.Theory] [Aurora] [Aria.Sound] {x : KV 4}

theorem bridge (a : x ∈ story) (l i j) :
    Capsule.disk i (seat l j x) = portal l i j x := by
  rw [portal, disk a]
  unfold Capsule.disk
  rw [Rigid.φ, ktx_zero, ksp_ktx, gate]
  congr 1
  · rw [clock_t, clock_t, clock_eq, Rigid.shift_mul, mirror_time, Rigid.shift_delay]
    cases i <;> simp [shift, Capsule.branch] <;> ring
  · rw [aim_seat a, aim_eq a, seat, Rigid.srad_φ, Rigid.ortho_prod, Rigid.ortho_delay,
      one_mul, Matrix.mulVec_smul]

variable [FrameTheory] [ArcTheory]

open Metro Cal

theorem bridge_J (a : x ∈ story) (l i j) :
    Jac (Capsule.disk i) (seat l j x) * (box l j).mat4 = screen l i j x := by
  rw [screen, j_disk a]
  refine jac_square (box l j) _ ⟨_, (Capsule.Chart.shape i _ (rim (story_rigid a _))).hol⟩
    ⟨_, (Capsule.Chart.shape true _ (rim a)).hol⟩ ?_
  refine mem_nhdsZ.mpr ⟨R, fun y b => ?_⟩
  have h := story_disc a b
  simpa only [Set.mem_ofPred, seat, portal, disk h] using bridge h l i j

theorem bridge_cloth (a : x ∈ story) (l i j) (f : Cloth) :
    cover l i j x (f (portal l i j x)) = (box l j).cloth (Capsule.wrap i f (seat l j x)) := by
  have e : factor x = 1 := (congrArg (·^2) (ratio_story a)).trans (one_pow _)
  rw [cover_eq, e, one_smul, ← bridge_J a, ← bridge a, Matrix.transpose_mul, Rigid.cloth_apply]
  simp only [Capsule.wrap, mul_assoc]

theorem bridge_dye (a : x ∈ story) (l i j) (f : KV 4 → Sq 4 KC) :
    dye (cover l i j x) (f (portal l i j x)) =
      dye (box l j).cloth (tint (Capsule.wrap i) f (seat l j x)) := by
  apply Tint.ext
  · rw [re_dye, re_dye, tint_eval, Tint.re_pack]
    exact bridge_cloth a l i j (Tint.re f)
  · rw [im_dye, im_dye, tint_eval, Tint.im_pack]
    exact bridge_cloth a l i j (Tint.im f)

end

/-!
## Impact formulas

Transporting waves to the badge.
-/

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [AxK.Theory] [Aurora] [Aria.Sound] [Aria.OK]
  [Spoke] [Capsule.Fitted] [Capsule.Chart] [Capsule.Theory]

variable {x : KV 4} {l : Label K} {j : K}

theorem hits (a : Zone l j x) (i) : d.Sight l i j x ∧ |d.offset l i j x| ≤ 2 := by
  have h := Capsule.Theory.hits d.vol i (hue i j) a.badge
  rw [bridge a.mem, offset_seat a.mem] at h
  refine ⟨⟨a.chord, h.1⟩, ?_⟩
  have t := bump (h.2.high (by price []))
  unfold offset
  linarith only [t, a.bound]

variable [Capsule.Pin]

theorem wash {A} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (hl : l ∈ d.grid.set) (a : Zone l j x) {i p} {f : Band A} (s : Stitch i true p f) :
    f d.ξ (d.song l) (hue i j) (portal l i j x) = f d.ξ (d.song l) 0 (portal l i j x) := by
  have b := (d.hits a i).1
  refine (Capsule.Pin.neutral (s.strung (d.boll hl)) d.vol b.rect ?_ 0).2.symm
  rw [← bridge a.mem]
  exact (Capsule.Theory.disk i (Capsule.Theory.badge_yard a.badge)).patio.2

theorem impact_phase (hl : l ∈ d.grid.set) (a : Zone l j x) (i) :
    d.phase l i x = d.w.note d.ξ (d.song l) i (seat l j x) := by
  have h := d.hits a i
  rw [h.1.brass hl (story_floor a.mem) h.2, brass, Ribbon.note, bridge a.mem]
  exact d.wash hl a (d.music.phase i)

variable [FrameTheory] [ArcTheory]

theorem impact_lift (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.lift l x = d.bill l • (box l j).cloth
      (Capsule.wrap true (d.w.lift d.ξ (d.song l) 0) (seat l j x)) := by
  rw [(d.hits a true).1.line hl (story_floor a.mem), line, d.wash hl a d.music.lift,
    bridge_cloth a.mem]

theorem impact_dg (hl : l ∈ d.grid.set) (a : Zone l j x) (i) :
    d.dg l i x = d.slider l • dye (box l j).cloth
      (d.w.dgCapsule d.ξ (d.song l) i (seat l j x)) := by
  rw [dg, d.impact_phase hl a, (d.hits a i).1.swell hl (story_floor a.mem),
    smul_comm, Ribbon.dgCapsule, ← bridge_dye a.mem,
    Ribbon.dg, Ribbon.note, bridge a.mem, LinearMap.map_smul,
    swell, d.wash hl a (d.music.geom i)]

omit [Capsule.Pin]
variable [IntegrationTheory] [Capsule.OK]

theorem impact_cloth (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.cloth x = (box l j).cloth (Capsule.cloth d.ξ (seat l j x)) := by
  have c := Capsule.OK.calm d.vol
  have b := Capsule.Theory.badge_yard a.badge
  rw [d.cloth_cover hl a.chord (story_floor a.mem) true, bridge_cloth a.mem,
    Capsule.cloth, ← c.fabric true 0 b, c.fabric true (hue true j) b]

end Lot

/-!
## Tick windows

Bump calibration on impact, and the polarization dyad.
-/

section

theorem bump_zero {x} (a : (3:K)/4 ≤ |x|) : smallBump x = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  nlinarith only [a, sq_abs x]

theorem bump_one {x} (a : |x| ≤ (1:K)/4) : smallBump x = 1 := by
  apply K.smoothTransition.one_of_one_le
  nlinarith only [a, abs_nonneg x, sq_abs x]

variable [Aria] [Aurora] [Aria.Sound]
variable {x : KV 4} {l : Label K} {j : K}

theorem trim (a : Zone l j x) (n : IntK j) :
    ticks.u (label x) = label x - ticks.center j := by
  have p : 0 < ticks.step := zero_lt_two.trans wstep
  have e : snap ((label x - ticks.start)/ticks.step) = j := by
    apply snap_eq n
    have h : (label x - ticks.start)/ticks.step - j = (label x - ticks.center j)/ticks.step := by
      rw [Ticks.center, sub_add_eq_sub_sub, sub_div _ (_*_), mul_div_cancel_right₀ _ p.ne']
    rw [h]
    exact gap_small (a.bound.trans (by norm_num)) wstep
  have r : remainder ticks.step (label x - ticks.start) = label x - ticks.center j := by
    unfold remainder; unfold snap at e; rw [e, Ticks.center, sub_add_eq_sub_sub]
  rw [Ticks.u]; simp only [r]
  rw [bump_one, mul_one]
  have b := a.bound
  rw [gapWall, abs_div, abs_of_pos good.pitch_pos, div_le_iff₀ good.pitch_pos] at b
  linarith [good.pitch_le]

theorem window_eq (l x) :
    ticks.window l.slot.chord (label x) = smallBump (gapWall (address l x) x) := by
  rw [Ticks.window, remainder, gapWall, address, center_plus, sub_add_eq_sub_sub]; rfl

section
omit [Aurora] [Aria.Sound]

def polarization (l : Label K) := l.slot.pol l.leaf

def pol (l x) := wind x *ᵥ polarization l

def dyad (v : KV 3) := Matrix.vecMulVec v v

theorem silk_eq (l x) :
    Aria.booth.silk l.slot l.leaf x = ticks.window l.slot.chord (label x) • dyad (pol l x) := by
  simp only [Booth.silk, ← Rigid.φ_yaw, Rigid.ksp_φ, Rigid.ortho_yaw, ksp_ktx, mul_div_assoc]
  rfl

end

theorem box_dyad (l j x) :
    (box l j).orthoᵀ * dyad (pol l (seat l j x)) * (box l j).ortho = dyad (pol l x) := by
  have e : dyad (pol l (seat l j x)) = dyad ((box l j).ortho *ᵥ pol l x) := by
    unfold pol; rw [Matrix.mulVec_mulVec, wind_through, mirror]
    cases Slices.reverse l <;>
      simp [dyad, Matrix.neg_mulVec, Matrix.neg_vecMulVec, Matrix.vecMulVec_neg]
  rw [e, dyad, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Rigid.transpose_mul, Matrix.one_mulVec, dyad]

end

/-!
## Wall potential through a box

Rigid form for wall data and localization.
-/

section

def clear (T : Rigid) : Potential K →ₗ[K] Potential K where
  toFun := Silk.pullPot T
  map_add' _ _ := by simp [Silk.pullPot, mul_add, add_mul]
  map_smul' _ _ := by simp [Silk.pullPot]; ring

def dyedPot (v : Sq 3 K) : Potential KC := Tint.wash ((0 : K×K), v)

lemma clear_dyedPot (T : Rigid) (v) :
    dye (clear T) (dyedPot v) = dyedPot (T.orthoᵀ * v * T.ortho) := by
  have e : clear T (0, v) = (0, T.orthoᵀ * v * T.ortho) := by simp [clear, Silk.pullPot]
  apply Tint.ext <;> simp [re_dye, im_dye, dyedPot, e]

lemma hard (c : KC) (v : Sq 3 K) :
    (0, c • Tint.wash v) = c • dyedPot v := by
  have e : dyedPot v = (0, Tint.wash v) :=
    Prod.ext (show Tint.wash (0 : K × K) = 0 by apply Tint.ext <;> simp) rfl
  rw [e, Prod.smul_mk, smul_zero]

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

abbrev wallPhase := Aria.booth.wallPhase d.c d.r

abbrev key (l) := Capsule.key d.r (d.song l)
abbrev focal (l) := Capsule.focal d.r (d.song l)

abbrev wavelet := Aria.booth.wavelet d.c d.r d.k

omit [Aria] in
lemma polarization_eq (l) : (d.song l).v = polarization l := by
  unfold song Slices.recipe; cases Slices.reverse l <;> rfl

omit [Aria] in
lemma slider_eq (l) : d.slider l = d.c.labelWeight d.r d.k l := by
  unfold slider Slices.weight; cases Slices.reverse l <;> exact one_smul _ _

variable {x : KV 4} {l : Label K} {j : K}

lemma key_eq [Capsule.Fitted] (l x) :
    d.key l x =
      KC.wave (d.focal l x) • dyedPot (smallBump (Capsule.offset x) • dyad (pol l x)) := by
  simp only [key, Capsule.key, hard, ← Rigid.φ_yaw, Rigid.ksp_φ, Rigid.ortho_yaw, ksp_ktx,
    polarization_eq, Capsule.Fitted.yaw, clock_t]
  rfl

variable [Aurora] [Aria.Sound]

theorem no_wall (a : Mute l x) : d.wavelet l x = 0 := by
  rw [wavelet, Booth.wavelet, Store.silk_eq, window_eq,
    bump_zero (show _ ≤ |gapWall _ _| from a.bound), zero_smul]
  have h : Tint.wash (0 : Sq 3 K) = 0 := by apply Tint.ext <;> simp
  rw [h, smul_zero]; rfl

variable [AxK.Theory] [Aria.OK] [Capsule.Fitted] [Spoke]

theorem focal_match (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.focal l (seat l j x) = d.wallPhase l x := by
  rw [focal, Capsule.focal, offset_seat a.mem, ← exact_pitch, gapWall,
    mul_div_cancel₀ _ good.pitch_pos.ne',
    ← trim a (d.chord_int hl a.chord), aim_seat a.mem, wallPhase, Booth.wallPhase,
    ← d.balance.phase]
  unfold song Slices.recipe mirror
  dsimp only
  cases Slices.reverse l <;>
    simp [Matrix.neg_mulVec, Catalyst.Recipe.phase_turn, ticks, label]

theorem impact_key (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.wavelet l x = d.slider l • dye (clear (box l j)) (d.key l (seat l j x)) := by
  rw [key_eq, map_smul, clear_dyedPot, Matrix.mul_smul, Matrix.smul_mul,
    box_dyad, offset_seat a.mem,
    d.focal_match hl a, slider_eq,
    wavelet, Booth.wavelet, hard, Store.silk_eq, window_eq, a.index, mul_smul]

variable [Capsule.Chart] [Capsule.Theory] [Capsule.Pin]

omit [Capsule.Chart] [Capsule.Theory] [Capsule.Pin] in
theorem impact_kiss (hl : l ∈ d.grid.set) (a : Zone l j x) (b : z x = 0) :
    d.w.Kiss d.ξ (d.song l) d.r (seat l j x) :=
  d.music.kiss d.vol (d.boll hl) a.badge (by rw [seat, Rigid.z_φ, b])

variable [Nest] [Tor.Actual] [Nest.OK] [FrameTheory] [ArcTheory]

theorem wall_phase {i} (hl : l ∈ d.grid.set) (a : z x = 0) (b : Here l i 1 x) :
    d.phase l i x = d.wallPhase l x := by
  have r := radius_here (Bed.wall a) b le_rfl
  have h := zone (l := l) (Bed.wall a) (by linarith)
  rw [d.impact_phase hl h, (d.impact_kiss hl h a).phase]
  exact d.focal_match hl h

end Lot

end

/-!
## Potential to slope

Transporting wavelet stress.
-/

section

open Filter

abbrev knock (d : Drum K) (x) := fun f => d.initial 0 f x

variable [FrameTheory] [ArcTheory] [Silk.Ward] {d : Drum K} {x : KV 4}
variable (h : d.Framed) (a : x ∈ Around)

include h a

theorem knock_congr {f g} (b : HolAt g x) (e : f =ᶠ[nhdsZ x] g) :
    knock d x f = knock d x g := by
  obtain ⟨_, s, -⟩ := Silk.Ward.initial h
  exact s.congr a (b.congr e.symm) b (e.mono fun _ j _ => j) _

theorem knock_zero {f} (e : f =ᶠ[nhdsZ x] 0) :
    tint (knock d x) f = 0 := by
  obtain ⟨_, s, -⟩ := Silk.Ward.initial h
  have z {g} (p : g =ᶠ[nhdsZ x] 0) : knock d x g = 0 :=
    (knock_congr h a (.const _) p).trans (s.zero a)
  apply Tint.ext
  · rw [tint, Tint.re_pack, Tint.re_zero]
    exact z (e.mono fun _ j => (congrArg Tint.re j).trans Tint.re_zero)
  · rw [tint, Tint.im_pack, Tint.im_zero]
    exact z (e.mono fun _ j => (congrArg Tint.im j).trans Tint.im_zero)

variable [Drums.Theory] (T : Rigid)

omit [ArcTheory] in
theorem knock_pull {f} (b : HolAt f (T.φ x)) :
    knock d x (fun y => clear T (f (T.φ y))) = T.paint (knock d (T.φ x) f) := by
  have p := Silk.Ward.stress_pull h a T 0 b
  rw [show Silk.pullCharge d T 0 = 0 by simp [Silk.pullCharge]] at p
  unfold knock Drum.initial
  exact (congrArg (d.slope x) p).trans
    (Drums.Theory.slope_pull (h.velvet.regularAt a) T _)

theorem knock_combo {f g u} (b : HolAt f (T.φ x)) (c : HolAt g (T.φ x)) (s t : K)
    (e : u =ᶠ[nhdsZ x] fun y => s • clear T (f (T.φ y)) + t • clear T (g (T.φ y))) :
    knock d x u = s • T.paint (knock d (T.φ x) f) + t • T.paint (knock d (T.φ x) g) := by
  obtain ⟨_, w, -⟩ := Silk.Ward.initial h
  rw [← knock_pull h a T b, ← knock_pull h a T c]
  have f₁ := (b.comp T.holAt_φ).linear (clear T)
  have g₁ := (c.comp T.holAt_φ).linear (clear T)
  have f₂ := (HolAt.const s).smul f₁
  have g₂ := (HolAt.const t).smul g₁
  rw [knock_congr h a (f₂.add g₂) e]
  unfold knock; rw [← w.smul a f₁, ← w.smul a g₁]
  simp only [smul_zero]
  have z := w.add a f₂ g₂ 0 0; rw [zero_add] at z; exact z

theorem knock_chord {f g} (b : HolAt f (T.φ x)) (s : KC)
    (e : g =ᶠ[nhdsZ x] fun y => s • dye (clear T) (f (T.φ y))) :
    tint (knock d x) g = s • dye T.paint (tint (knock d (T.φ x)) f) := by
  have r : HolAt (Tint.re f) (T.φ x) := b.linear (axis true)
  have i : HolAt (Tint.im f) (T.φ x) := b.linear (axis false)
  apply Tint.ext
  · rw [Tint.re_cmul, re_dye, im_dye, sub_eq_add_neg, ← neg_smul]
    simp only [tint, Tint.re_pack, Tint.im_pack]
    apply knock_combo h a T r i
    refine e.mono fun y k => ?_
    change Tint.re (g y) = _
    rw [k, Tint.re_cmul, re_dye, im_dye, sub_eq_add_neg, ← neg_smul]; rfl
  · rw [Tint.im_cmul, re_dye, im_dye]
    simp only [tint, Tint.re_pack, Tint.im_pack]
    apply knock_combo h a T i r
    refine e.mono fun y k => ?_
    change Tint.im (g y) = _
    rw [k, Tint.im_cmul, re_dye, im_dye]; rfl

end

/-!
## Regularity of key

Wavelet pressure matching.
-/

section

def cmul {A : Type} [AddCommGroup A] [Module KC A] [Module K A]
    [IsScalarTower K KC A] [SMulCommClass KC K A] :
    KC →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K (· • ·)
    (fun _ _ _ => add_smul ..) (fun _ _ _ => smul_assoc ..)
    (fun _ _ _ => smul_add ..) (fun _ _ _ => smul_comm ..)

def tensor : KV 3 →ₗ[K] KV 3 →ₗ[K] Sq 3 K :=
  LinearMap.mk₂ K Matrix.vecMulVec
    (by intros; ext; apply add_mul) (by intros; ext; apply mul_assoc)
    (by intros; ext; apply mul_add) (by intros; ext; apply mul_left_comm)

def castPot : Sq 3 K →ₗ[K] Potential KC where
  toFun := dyedPot
  map_add' _ _ := by apply Tint.ext <;> simp [dyedPot]
  map_smul' _ _ := by apply Tint.ext <;> simp [dyedPot, Tint.re_smul, Tint.im_smul]

section
variable [ElemTheory] [ArcTheory]

lemma pol_hol [Aria] (l x) : HolAt (pol l) x := by
  have a : HolAt angle x := by
    unfold angle clock; simp only [div_eq_mul_inv]
    exact (HolAt.const _).mul ((HolAt.id.apply _).mul (.const _))
  have s := HolAt.comp ⟨_, hol_sin _⟩ a
  have c := HolAt.comp ⟨_, hol_cos _⟩ a
  have w : HolAt wind x := by
    unfold wind yaw; simp only [Rigid.yaw3_poly]
    exact ((HolAt.const _).add (s.smul (.const _))).add
      (((HolAt.const _).sub c).smul (.const _))
  exact w.linear ⟨⟨fun M => M *ᵥ polarization l, fun _ _ => Matrix.add_mulVec ..⟩,
    fun t M => Matrix.smul_mulVec t M (polarization l)⟩

end

namespace Lot

variable [Loom] [Dress] [Beacon] [Lens] [Shade] [Wire] [Capsule] [Aria]
variable (d : Lot)

variable [Capsule.Fitted] [Capsule.Theory] [ElemTheory] [ArcTheory]
variable {x : KV 4} {l : Label K} {j : K}

theorem hol_key (a : x ∈ Capsule.yard) (l) : HolAt (d.key l) x := by
  have u : HolAt Capsule.offset x := ⟨_, Capsule.Theory.offset_regular.hol _ a⟩
  have y : HolAt (fun z => (Capsule.aim z).1) x :=
    ⟨_, fun _ h m => (Capsule.Theory.aim_regular.hol _ a h m).ksph_val⟩
  have f : HolAt (d.focal l) x :=
    ((HolAt.const _).mul ((HolAt.const _).mul u)).add
      ((HolAt.const _).mul (.sum fun i _ => (HolAt.const _).mul (y.apply i)))
  have g := HolAt.comp ⟨_, hol_wave _⟩ f
  have b : HolAt (fun z => smallBump (Capsule.offset z)) x := by
    unfold smallBump
    exact HolAt.comp ⟨_, hol_smoothTransition _⟩ ((HolAt.const _).sub ((HolAt.const _).mul (u.pow _)))
  have p := pol_hol l x
  rw [funext (d.key_eq l)]
  exact g.bilinear ((b.smul (p.bilinear p tensor)).linear castPot) cmul

variable [AxK.Theory] [Aurora] [Aria.Sound] [FrameTheory] [Silk.Ward]

abbrev slope (l x) := tint (knock ticks.drum x) (d.wavelet l)

omit [Capsule.Fitted] [Capsule.Theory] [ElemTheory] [AxK.Theory] in
theorem slope_mute (a : Mute l x) : d.slope l x = 0 :=
  knock_zero framed (rim a.mem) (a.often.mono fun _ b => d.no_wall b)

variable [Aria.OK] [Spoke] [Capsule.Chart] [Drums.Theory]

theorem slope_impact (hl : l ∈ d.grid.set) (a : Zone l j x) :
    d.slope l x = d.slider l • dye (box l j).paint
      (tint (knock Capsule.drum (seat l j x)) (d.key l)) := by
  rw [Capsule.Chart.display]
  exact knock_chord framed (rim a.mem) _ (d.hol_key (Capsule.Theory.badge_yard a.badge) l) _
    (a.often.mono fun _ b => d.impact_key hl b)

end Lot

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Store
