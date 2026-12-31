module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Post
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-! ## The reed -/

namespace Reed

/-- Pulse followed by a delayed negative copy. Thus compact
primitive as well. -/
def head (d R : 𝓡) := visor (2 * d) R d
def pulse (d R x : 𝓡) := head d R x - head d R (x - R)
def echo (d R x : 𝓡) := intervalIntegral (x - R) x (head d R)

/-- Cost and support of one profile. -/
structure Plays (d R : 𝓡) (f : 𝓡 → 𝓡) (A : ℝ) : Prop where
  glide : Glide ‖d‖ f A
  compact : ∀ x ∉ Icc d (3 * R), f x = 0

variable {d R : 𝓡} (hd : 0 < d) (hs : d < R)
include hd

lemma off {x} (hx : x ≤ d) : head d R x = 0 :=
  visor_zero hd (fun h => by linarith [h.1])

lemma pulse_one {x} (hx : x ∈ Icc (2 * d) R) : pulse d R x = 1 := by
  rw [pulse, off hd (show x - R ≤ d by linarith [hx.2]), sub_zero]
  exact visor_one hd hx

include hs

lemma segment {x} (hx : x ∉ Icc d (3 * R)) :
    EqOn (head d R) (fun _ => 0) (uIcc (x - R) x) := by
  rw [uIcc_of_le (by linarith)]
  rintro u ⟨h₁, h₂⟩
  exact visor_zero hd fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩

omit hs in
lemma glide : Glide ‖d‖ (head d R) 1 :=
  Glide.ofJet (norm_pos_iff.mpr hd.ne') (visor_regular _ _ _) (visor_jet _)

omit hs in
lemma slide (u) : MovingDomain.LineExtensionBound (widthPlate ‖d‖) (fun x => head d R (x + u)) 1 :=
  (glide hd).loan.comp ⟨NearlyInternalOn.id.add (.const _), fun _ _ => trivial,
    fun _ v h => ⟨v, h.dir, fun _ _ => add_right_comm ..⟩⟩

lemma prompt : Plays d R (pulse d R) 1 where
  glide := by
    unfold pulse; simp only [sub_eq_add_neg]
    exact (glide hd).loan.add_same (slide hd (-R)).neg
  compact x hx := by
    rw [pulse, segment hd hs hx left_mem_uIcc, segment hd hs hx right_mem_uIcc, sub_self]

lemma slow : Plays d R (echo d R) ‖R‖ where
  glide := by
    have n := (glide hd (R := R)).ni
    have z := LineExtensionBound.ci (a := -R) (b := 0)
      (S := widthPlate ‖d‖) (f := fun x u => head d R (x + u))
      (n.after (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)) (fun _ _ => slide hd _)
    refine (z.mono
      (show ‖0 - -R‖ * 1 ≤ ‖R‖ by simp)).congr fun x _ => ?_
    simpa [echo, sub_eq_add_neg] using
      (intervalIntegral_affine (a := -R) (b := 0) (c := x) (d := 1) (n.mono (subset_univ _))).symm
  compact x hx := intervalIntegral_eq_zero_of_uIcc fun _ hu => segment hd hs hx hu

lemma deriv (x) : HasRegularDerivAlongAt x 1 (echo d R) (pulse d R x) := by
  let F y := intervalIntegral 0 y (head d R)
  have n := (glide hd (R := R)).ni
  have der y : HasDerivAt F (head d R y) y := hasDerivAt_intervalIntegral n 0 y
  have e : echo d R = fun y => F y - F (y - R) :=
    funext fun _ => (n.intervalIntegral_sub_intervalIntegral
      ordConnected_univ trivial trivial trivial).symm
  have slope : HasDerivAt (fun y => F (y - R)) (head d R (x - R)) x := by
    simpa using! (der (x - R)).scomp x ((hasDerivAt_id' x).sub_const R)
  have ds : HasDerivAt (echo d R) (pulse d R x) x := e.symm ▸ (der x).sub slope
  let v := (((slow hd hs).glide.reg (norm_pos_iff.mpr hd.ne')).regAt
    (x := x) Filter.univ_mem).cdat 1
  exact v.of_eq (v.hasDerivAt.unique ds)

end Reed

/-! ## Forming a packet -/

namespace Scroll

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {k : Run X} {x : X} {a t : 𝓡}

variable {X₀ : ℕ → Type} [Model X X₀]

variable {r : Scroll} {D : Set 𝓡} {s : X → Seat} {m : Mesh} {P H : ℝ}

/-- Time derivative on active sheet. -/
def strike (f : 𝓡 × X → 𝓡) := dirDerivWithin univ (1, 0) f

/-- A scalar input to the smoothing. -/
structure Line (r : Scroll) (k : Run X) (f : 𝓡 × X → 𝓡) (A : ℝ) : Prop
    extends Timed k f A where
  quiet : ∀ x ∈ k.land.dom, ∀ t ∈ k.time.dom, t ≤ r.a → f (t, x) = 0

section
variable (r : Scroll) (s : X → Seat) (f : 𝓡 × X → 𝓡)

/-- Increment of profile, integrated in original time u. -/
def ink (reed : 𝓡 → 𝓡) (x : X) (y u : 𝓡) :=
  strike f (u, x) * reed (y - lag s r.a (u, x))

/-- Packet: evaluate at address y. -/
def form (reed : 𝓡 → 𝓡) (x : X) (y : 𝓡) :=
  intervalIntegral r.a r.b (r.ink s f reed x y)

def pulse := Reed.pulse r.delay r.reach

def echo := Reed.echo r.delay r.reach

/-- Approximation read off by pulse. -/
def sound (p : 𝓡 × X) :=
  r.form s f r.pulse p.2 (lag s r.a p)

end

namespace Live
variable (h : r.Live k D s m P H)
include h

lemma air : Air k r.a s D H := ⟨h.stage, h.start, h.old⟩

lemma width : 0 < ‖r.delay‖ := norm_pos_iff.mpr h.stamp.delay_pos.ne'

lemma narrow : ‖r.delay‖ / H < ‖r.delay‖ := by trop [h.width, h.one_lt]

lemma lag_upper (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom) :
    lag s r.a (t, x) ≤ r.reach :=
  (h.shape x hx).window (h.scene x hx) (h.active ht)

lemma lag_nonneg (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom) (e : r.a ≤ t) :
    0 ≤ lag s r.a (t, x) :=
  sub_nonneg.mpr ((h.scene _ hx).time_mono (h.active h.start) (h.active ht) e)

lemma sub : uIcc r.a r.b ⊆ k.time.dom := h.run.ord.uIcc_subset h.start h.last

lemma prompt : Reed.Plays r.delay r.reach r.pulse 1 :=
  Reed.prompt h.stamp.delay_pos h.shorter

lemma delayed : Reed.Plays r.delay r.reach r.echo ‖r.reach‖ :=
  Reed.slow h.stamp.delay_pos h.shorter

lemma pulse_zero {y} (e : y < r.delay) : r.pulse y = 0 :=
  h.prompt.compact y (fun i => e.not_ge i.1)

variable [ModelVectorSpace X X₀]
variable {f : 𝓡 × X → 𝓡} {A} (hf : Line r k f A)
variable {reed B} (hb : Reed.Plays r.delay r.reach reed B)
include hf hb

lemma ink_ni :
    NearlyInternalOn (fun p => r.ink s f reed p.2.1 p.2.2 p.1)
      (k.time.dom ×ˢ k.land.dom ×ˢ univ) := by
  have n : NearlyInternalOn (strike f) k.sheet.dom := hf.rate.ni
  have m : MapsTo (fun p => (p.1, p.2.1)) (k.time.dom ×ˢ k.land.dom ×ˢ (univ : Set 𝓡))
      k.sheet.dom := fun _ hp => ⟨hp.1, hp.2.1⟩
  have q := h.air.clock.ni.comp (by fun_prop) m
  exact (n.comp (by fun_prop) m).mul (hb.glide.ni.after (NearlyInternalOn.id.snd.snd.sub q))

lemma ink_segment (hx : x ∈ k.land.dom) (y) :
    NearlyInternalOn (r.ink s f reed x y) k.time.dom :=
  (h.ink_ni hf hb).holdRight (y := (x, y)) ⟨hx, trivial⟩

lemma form_ni : NearlyInternalOn (fun p => r.form s f reed p.1 p.2) (k.land.dom ×ˢ univ) :=
  NearlyInternalOn.intervalIntegral_const ((h.ink_ni hf hb).swapPair.mono (prod_mono .rfl h.sub))

/-- Fare for any fixed time segment's contribution to the packet;
we allow y itself to move. -/
lemma segment {b c} (ab : b ∈ k.time.dom) (ac : c ∈ k.time.dom)
    {v} (hr : MovingDomain.Ray k.land x v)
    {y W} (hy : Veer y W) (hw : W < ‖r.delay‖) :
    Fare (fun z => intervalIntegral b c (r.ink s f reed (x + z • v) (y z))) (‖c - b‖ * (A * B)) := by
  have sub := h.run.ord.uIcc_subset ab ac
  have yn := hy.full.ni
  have draw : NearlyInternalOn (fun p : 𝓡 × 𝓡 => (p.2, x + p.1 • v, y p.1))
      (MovingDomain.slit ×ˢ uIcc b c) :=
    NearlyInternalOn.id.snd.prod
      ((NearlyInternalOn.add (.const _) (NearlyInternalOn.id.fst.smul (.const _))).prod
      (yn.comp NearlyInternalOn.id.fst (fun _ hp => hp.1)))
  refine LineExtensionBound.ci ((h.ink_ni hf hb).comp draw
    (fun _ hp => ⟨sub hp.2, hr.stays _ hp.1, trivial⟩)) (fun u hu => ?_)
  have sway := (h.air.clock_shift h.lapse (sub hu)).veer hr
  exact ((hf.rate.comp (k.atTime (sub hu))).fare hr).mul
    (hb.glide.pull (hy.sub sway) (max_lt hw h.narrow))

lemma form_fare {v} (hr : MovingDomain.Ray k.land x v)
    {y W} (hy : Veer y W) (hw : W < ‖r.delay‖) :
    Fare (fun z => r.form s f reed (x + z • v) (y z)) (A * B) :=
  (h.segment hf hb h.start h.last hr hy hw).mono (mul_le_of_le_one_left
    (mul_nonneg hf.bill.nonneg hb.glide.nonneg) (h.run.diameter _ h.start _ h.last))

/-- Packet and its price. -/
lemma roll {C} (hc : A * B ≤ C) : Roll r k.land H (r.form s f reed) C where
  ni := h.form_ni hf hb
  fee z zn zs := by
    have n := (h.form_ni hf hb).comp (NearlyInternalOn.id.prod zn) (fun _ hx => ⟨hx, trivial⟩)
    exact (LineExtensionBound.mk' (mul_nonneg hf.bill.nonneg hb.glide.nonneg) n
      (fun _ _ hr => h.form_fare hf hb hr (zs.veer hr) h.narrow)).mono hc
  seed x hx := by
    have row : NearlyInternal (r.form s f reed x) := (h.form_ni hf hb).holdLeft hx
    refine ⟨⟨A * B, Glide.mk h.width row ?_⟩, ?_⟩
    · intro y v hv
      simpa using h.form_fare hf hb (Ray.zero hx) (Veer.affine y v) hv
    · intro y hy
      apply intervalIntegral_eq_zero_of_uIcc
      intro u hu
      have ht := h.sub hu
      rw [uIcc_of_le h.stamp.end_le] at hu
      rw [ink, hb.compact, mul_zero]
      rintro ⟨left, right⟩
      exact hy ⟨left.trans (sub_le_self _ (h.lag_nonneg hx ht hu.1)),
        by linarith [h.lag_upper hx ht, h.shorter, h.stamp.reach_pos]⟩

omit hb
variable [FiniteDimensional 𝓡 X]

/-- Packet from echo differentiates to packet from pulse. -/
lemma form_deriv (hx : x ∈ k.land.dom) (y) :
    dirDerivWithin univ 1 (r.form s f r.echo x) y = r.form s f r.pulse x y := by
  have opt : MapsTo (fun p : 𝓡 × 𝓡 => (p.2, x)) (univ ×ˢ uIcc r.a r.b) k.sheet.dom :=
    fun _ hp => ⟨h.sub hp.2, hx⟩
  have tick := (hf.rate.reg h.run.ok).comp (by fun_prop) opt
  have lag_reg := (h.air.clock.reg h.run.ok).comp (by fun_prop) opt
  have reg := tick.mul ((h.delayed.glide.reg h.width).after (RegularOn.id.fst.sub lag_reg))
  have commute := RegularOn.cds_intervalIntegral_const_open (f := r.ink s f r.echo x) (x := y)
    reg isOpen_univ trivial [1]
  refine commute.trans (intervalIntegral_congr fun u _ => ?_)
  have aff : HasRegularDerivAlongAt y 1 (fun z => z - lag s r.a (u, x)) 1 :=
    (HasRegularDerivAlongAt.id.sub (.const _)).of_eq (sub_zero _)
  have diff := (Reed.deriv h.stamp.delay_pos h.shorter _).comp aff
  exact ((HasRegularDerivAlongAt.const (strike f (u, x))).mul diff).eqn.trans
    (by rw [zero_mul, zero_add]; rfl)

lemma strike_deriv (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom) :
    HasDerivAt (fun u => f (u, x)) (strike f (t, x)) t :=
  h.run.tick (p := (t, x)) ⟨ht, hx⟩ hf.bill

lemma growth (hx : x ∈ k.land.dom) {b c}
    (ab : b ∈ k.time.dom) (ac : c ∈ k.time.dom) :
    intervalIntegral b c (fun u => strike f (u, x)) = f (c, x) - f (b, x) :=
  intervalIntegral_eq_sub_of_deriv h.run.ord (hf.bill.comp (k.row hx)).ni
    (fun _ hu => h.strike_deriv hf hx hu) ab ac

lemma dry (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom)
    (hz : ∀ u ∈ uIcc r.a t, f (u, x) = 0) (profile) (y) :
    intervalIntegral r.a t (r.ink s f profile x y) = 0 := by
  rcases eq_or_ne r.a t with e | e
  · rw [e, intervalIntegral_same]
  apply intervalIntegral_eq_zero_of_uIcc
  intro u hu
  have zero := UniqueDiffWithinAt.eq_deriv _ (col_uniqueDiffOn_uIcc e u hu)
    ((h.strike_deriv hf hx (h.run.ord.uIcc_subset h.start ht hu)).hasDerivWithinAt)
    ((hasDerivWithinAt_const u _ 0).congr_of_mem (fun _ hv => hz _ hv) hu)
  rw [ink, zero, zero_mul]

lemma silence (hx : x ∈ k.land.dom) (hz : ∀ t ∈ k.time.dom, f (t, x) = 0) (profile) :
    r.form s f profile x = 0 :=
  funext fun y => h.dry hf hx h.last (fun _ hu => hz _ (h.sub hu)) profile y

end Live

namespace Live

variable (h : r.Live k D s m P H)
include h

/-! ## Readout error -/

section Fixed
variable (hx : x ∈ k.land.dom) (ht : t ∈ k.time.dom)
variable {y : 𝓡} (hy : ‖y - lag s r.a (t, x)‖ < ‖r.delay‖)
include hx ht hy

/-- Beyond t the reed cannot fire. We can thus freeze the reading
interval even while the time of evaluation varies a little.
Works also if t is just past the data. -/
lemma wait {u} (hu : u ∈ uIcc t r.b) :
    r.pulse (y - lag s r.a (u, x)) = 0 := by
  apply h.pulse_zero
  have mem := h.run.ord.uIcc_subset ht h.last hu
  rcases le_or_gt t u with e | e
  · exact (sub_le_sub_left (h.air.order hx ht mem e) y).trans_lt
      (col_lt h.stamp.delay_pos.le hy)
  have after : r.b ≤ u := (min_le_iff.mp hu.1).resolve_left e.not_ge
  refine (sub_le_sub_left (h.air.order hx h.last mem after) y).trans_lt
    (col_lt h.stamp.delay_pos.le ?_)
  rw [← sub_add_sub_cancel y (lag s r.a (t, x))]
  trop [h.pos, hy, h.air.upper hx ht h.last, h.rest _ (h.active ht) (after.trans e.le)]

/-- Older contribution through t is fully read. -/
lemma old_pulse (cap : y ≤ r.reach) {u} (hu : u ∈ Icc r.a t)
    (dist : H * ‖r.delay‖ < ‖t - u‖) :
    r.pulse (y - lag s r.a (u, x)) = 1 := by
  have mem := h.run.ord.out h.start ht hu
  refine Reed.pulse_one h.stamp.delay_pos
    ⟨?_, (sub_le_self _ (h.lag_nonneg hx mem hu.1)).trans cap⟩
  have e := sub_nonneg.mpr (h.air.order hx mem ht hu.2)
  have gap : 3 * r.delay < lag s r.a (t, x) - lag s r.a (u, x) :=
    col_lt e (by trop [dist, h.air.lower hx ht mem, h.pos])
  have slip : -(y - lag s r.a (t, x)) < r.delay :=
    col_lt h.stamp.delay_pos.le (by rwa [norm_neg])
  linarith

variable [ModelVectorSpace X X₀] {f : 𝓡 × X → 𝓡} {A} (hf : Line r k f A)
include hf

lemma frozen :
    r.form s f r.pulse x y = intervalIntegral r.a t (r.ink s f r.pulse x y) := by
  refine (h.ink_segment hf h.prompt hx y).intervalIntegral_extend h.run.ord h.start h.last ht ?_
  rw [uIcc_comm]
  intro u hu
  rw [ink, h.wait hx ht hy hu, mul_zero]

variable [FiniteDimensional 𝓡 X]

lemma causal (hz : ∀ u ∈ k.time.dom, u ≤ t → f (u, x) = 0) : r.form s f r.pulse x y = 0 := by
  rw [h.frozen hx ht hy hf]
  refine h.dry hf hx ht (fun u hu => ?_) _ _
  have mem := h.run.ord.uIcc_subset h.start ht hu
  exact (le_max_iff.mp hu.2).elim (hf.quiet x hx u mem) (hz u mem)

omit hy in
lemma inaudible (hz : ∀ u ∈ k.time.dom, u ≤ t → f (u, x) = 0) :
    r.sound s f (t, x) = 0 :=
  h.causal hx ht (by simpa using h.width) hf hz

/-- Integral through an earlier time c recovers f there. -/
lemma accumulated (cap : y ≤ r.reach) {c}
    (hc : c ∈ Icc r.a t) (gap : c = r.a ∨ H * ‖r.delay‖ < ‖t - c‖) :
    intervalIntegral r.a c (r.ink s f r.pulse x y) = f (c, x) := by
  have mem := h.run.ord.out h.start ht hc
  have z := hf.quiet x hx _ h.start le_rfl
  rcases gap with rfl | dist
  · rw [intervalIntegral_same, z]
  rw [← sub_zero (f (c, x)), ← z, ← h.growth hf hx h.start mem]
  refine intervalIntegral_congr (fun u hu => ?_)
  rw [uIcc_of_le hc.1] at hu
  rw [ink, h.old_pulse hx ht hy cap ⟨hu.1, hu.2.trans hc.2⟩, mul_one]
  exact dist.trans_le (norm_mono (sub_nonneg.mpr hc.2) (sub_le_sub_left hu.2 _))

end Fixed

/-- Back up from t slightly, to a cut time c where `accumulated` applies. -/
lemma stop (ht : r.a ≤ t) :
    ∃ c ∈ Icc r.a t, (c = r.a ∨ H * ‖r.delay‖ < ‖t - c‖) ∧
      ‖t - c‖ ≤ H ^ 2 * ‖r.delay‖ := by
  obtain ⟨z, zp, zlo, zhi⟩ := height_between (mul_nonneg h.pos.le h.width.le)
    (show _ < H ^ 2 * ‖r.delay‖ by trop [h.one_lt, h.width])
  rcases le_total (t - z) r.a with e | e
  · exact ⟨_, ⟨le_rfl, ht⟩, .inl rfl,
      (norm_mono (sub_nonneg.mpr ht) (sub_le_comm.mp e)).trans zhi.le⟩
  · refine ⟨_, ⟨e, sub_le_self _ zp.le⟩, .inr ?_, ?_⟩
    · simpa using zlo
    · simpa using zhi.le

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {f : 𝓡 × X → 𝓡} {A} (hf : Line r k f A)
include hf

/-- Error on a spatial ray with time frozen, reading with lag y. -/
lemma hold {v} (hr : MovingDomain.Ray k.land x v) (ht : t ∈ k.time.dom)
    {y W} (hy : Veer y W) (hw : W < ‖r.delay‖)
    (low : ∀ z ∈ MovingDomain.slit, ‖y z - lag s r.a (t, x + z • v)‖ < ‖r.delay‖)
    (cap : ∀ z ∈ MovingDomain.slit, y z ≤ r.reach) :
    Fare (fun z => r.form s f r.pulse (x + z • v) (y z) - f (t, x + z • v))
      (H ^ 2 * ‖r.delay‖ * A) := by
  rcases le_total t r.a with e | e
  · refine ((LineExtensionBound.zero MovingDomain.solo).mono
      (mul_nonneg (by positivity) hf.bill.nonneg)).congr
      (fun z hz => ?_)
    have quiet := hf.quiet _ (hr.stays z hz)
    rw [h.causal (hr.stays z hz) ht (low z hz) hf (fun _ hu he => quiet _ hu (he.trans e)),
      quiet _ ht e, sub_zero]
  -- On [a,c], pulse = 1 (or c = a); accumulate f(c).
  -- On short [c,t], pay separately for pulse and for f(t) - f(c).
  obtain ⟨c, hc, gap, cost⟩ := h.stop e
  have mem := h.run.ord.out h.start ht hc
  have seg := h.segment hf h.prompt mem ht hr hy hw
  rw [mul_one] at seg
  have ft := (h.run.short.segment mem ht hf.rate).fare hr
  refine ((seg.sub_same ft).mono (mul_le_mul_of_nonneg_right cost hf.bill.nonneg)).congr
    (fun z hz => ?_)
  have land := hr.stays z hz
  have acc := h.accumulated land ht (low z hz) hf (cap z hz) hc gap
  have grow := h.growth hf land mem ht
  dsimp only
  rw [h.frozen land ht (low z hz) hf,
    ← (h.ink_segment hf h.prompt land _).intervalIntegral_adjacent h.run.ord h.start mem ht,
    acc, ← strike, grow]
  ring

/-- Integrating against a delayed pulse realizes the target up to
a resolution error, through full widths. -/
theorem approximation :
    MovingDomain.LineExtensionBound k.sheet (fun p => r.sound s f p - f p)
      (H ^ 2 * ‖r.delay‖ * A) := by
  have n := (h.form_ni hf h.prompt).comp (NearlyInternalOn.id.snd.prod h.air.clock.ni)
    (fun _ hp => ⟨hp.2, trivial⟩)
  refine LineExtensionBound.mk'
    (mul_nonneg (by positivity) hf.bill.nonneg) (n.sub hf.bill.ni)
    (fun p v hr => ?_)
  have width := h.widths _ hr.mem.1 _ ((Run.rows hr).1.mem_dir h.run.time)
  have diff := h.air.elapsed_time.swing h.run hr
  have land := (Run.rows hr).2.1
  have shift := h.air.clock_shift h.lapse hr.mem.1 _ _ land
  have turn : Veer (fun z => lag s r.a (p + z • v)) (max (‖v.1‖ * H) (‖r.delay‖ / H)) := by
    refine (diff.add shift).congr (fun z _ => ?_)
    simp
  have fee := h.hold hf land hr.mem.1 turn (max_lt width h.narrow)
    (fun _ hz => (diff.bound hz).trans_lt width)
    (fun z hz => h.lag_upper (hr.stays z hz).2 (hr.stays z hz).1)
  -- Pay also for changing the observation time along the ray.
  have cost : ‖v.1‖ * A ≤ H ^ 2 * ‖r.delay‖ * A := by trop [width, h.one_lt, hf.bill.nonneg]
  exact (fee.sub_same ((hf.toTimed.swing h.run hr).mono cost)).congr
    (fun _ _ => (sub_sub_sub_cancel_right ..).symm)

end Live

/-! ## Selecting two packets -/

open Matrix
open scoped Matrix.Norms.Elementwise

section
variable (r : Scroll) (s : X → Seat) (c : 𝓡 × X → Components)

/-- Desired second seed derivative. -/
def blue (p : 𝓡 × X) :=
  -(cpi⁻¹ * ((s p.2).shape p.1).Q⁻¹ * (c p).2)

/-- Desired first seed. -/
def red (p : 𝓡 × X) :=
  cpi⁻¹ * ((s p.2).shape p.1).D⁻¹ * (c p).1 -
  ((s p.2).pool r.a p.1).d * blue s c p

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
lemma dark {p} (e : c p = 0) : r.red s c p = 0 ∧ blue s c p = 0 := by
  simp [red, blue, e]

def rose := r.form s (r.red s c) r.pulse
def bell := r.form s (blue s c) r.echo

end

namespace Live
variable (h : r.Live k D s m P H)
include h

variable {c : 𝓡 × X → Components}

/-- Packing the column is a triangular solve. Thus subtracting the
target column corresponds to subtracting the desired inputs. -/
lemma hues {p : 𝓡 × X} (hp : p ∈ k.sheet.dom) (a b) :
    ((s p.2).pool r.a p.1).channels a b - c p =
      ((s p.2).pool r.a p.1).channels (a - r.red s c p) (b - blue s c p) := by
  have dq := ((h.scene _ hp.2).Q_pos (h.active hp.1)).ne'
  have dp := ((h.scene _ hp.2).D_pos (h.active hp.1)).ne'
  ext <;> dsimp [Pool.channels, Pool.price, red, blue, Seat.pool, PlaneKinematics.Shape.r] <;>
    field_simp <;> ring

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {R : ℝ} (hc : Timed k c R)
variable (hz : ∀ x ∈ k.land.dom, ∀ t ∈ k.time.dom, t ≤ r.a → c (t, x) = 0)
include hc hz

lemma red_line : Line r k (r.red s c) (H ^ 20 * R) where
  toTimed := by
    apply MovingDomain.Duty.timed (ok := h.run.ok)
    unfold red blue
    simp only [Seat.pool]
    jets [hc.bridge h.run.ok, (h.old.timediD h.stage).bridge h.run.ok,
      (h.old.timediQ h.stage).bridge h.run.ok, (h.old.timedd h.stage).bridge h.run.ok]
    trop [hc.bill.nonneg, h.one_lt, norm_cpi]
  quiet x hx t ht he := (r.dark _ _ (hz x hx t ht he)).1

lemma blue_line : Line r k (blue s c) (H ^ 20 * R) where
  toTimed := by
    apply MovingDomain.Duty.timed (ok := h.run.ok)
    unfold blue
    jets [hc.bridge h.run.ok, (h.old.timediQ h.stage).bridge h.run.ok]
    trop [hc.bill.nonneg, h.one_lt, norm_cpi]
  quiet x hx t ht he := (r.dark _ _ (hz x hx t ht he)).2

lemma colors {p} (hp : p ∈ k.sheet.dom) :
    r.readback s (r.rose s c) (r.bell s c) p =
      ((s p.2).pool r.a p.1).channels (r.sound s (r.red s c) p) (r.sound s (blue s c) p) := by
  unfold readback report bell
  dsimp only
  rw [h.form_deriv (h.blue_line hc hz) hp.2]
  rfl

lemma cost :
    MovingDomain.LineExtensionBound k.sheet (fun p => r.readback s (r.rose s c) (r.bell s c) p - c p)
      (H ^ 30 * R * ‖r.delay‖) := by
  suffices hp : MovingDomain.LineExtensionBound k.sheet (fun p => ((s p.2).pool r.a p.1).channels
      (r.sound s (r.red s c) p - r.red s c p)
      (r.sound s (blue s c) p - blue s c p)) (H ^ 30 * R * ‖r.delay‖) from
    hp.congr fun _ i => by rw [h.colors hc hz i, h.hues i]
  simp only [Pool.channels, Pool.price, Seat.pool, PlaneKinematics.Shape.r, div_eq_mul_inv]
  jets [h.approximation (h.blue_line hc hz), h.approximation (h.red_line hc hz),
    h.old.d, h.old.Q, h.old.iD, h.old.D]
  trop [hc.bill.nonneg, h.one_lt, norm_cpi]

lemma win :
    Sale r k D s m c (r.send s (r.rose s c) (r.bell s c)) (r.price H R) (r.error H R) := by
  have pu := h.red_line hc hz
  have ec := h.blue_line hc hz
  refine h.sale (A := H ^ 20 * R * ‖r.reach‖)
    (h.roll pu h.prompt (by trop [pu.bill.nonneg, h.stamp.sizes.2.1]))
    (h.roll ec h.delayed le_rfl) ?_ ?_ hc.bill.ni ?_ ?_ (h.cost hc hz)
  · unfold price; trop [hc.bill.nonneg, h.one_lt]
  · unfold error; trop [hc.bill.nonneg, h.one_lt]
  · intro x hx e
    exact ⟨h.silence pu hx (fun t i => (r.dark _ _ (e t i)).1) _,
      h.silence ec hx (fun t i => (r.dark _ _ (e t i)).2) _⟩
  · intro x hx t ht e
    refine (h.colors hc hz (p := (t, x)) ⟨ht, hx⟩).trans ?_
    rw [h.inaudible hx ht pu (fun u i b => (r.dark _ _ (e u i b)).1),
      h.inaudible hx ht ec (fun u i b => (r.dark _ _ (e u i b)).2)]
    simp [Pool.channels]

end Live

/-- Slow column prescription (§RO.p). -/
theorem Green.sell [FiniteDimensional 𝓡 X] [ModelVectorSpace X X₀] (h : Green r k D s m P H)
    {col : 𝓡 × X → Components} {R}
    (hc : MovingDomain.LineExtensionBound k.sheet col R)
      (hd : MovingDomain.LineExtensionBound k.sheet (dirDerivWithin univ (1, 0) col) R)
    (hz : ∀ x ∈ k.land.dom, ∀ t ∈ k.time.dom, t ≤ r.a → col (t, x) = 0) :
    ∃ f, Sale r k D s m col f (r.price H R) (r.error H R) := by
  by_cases ne : k.land.dom.Nonempty
  · exact ⟨_, Live.win ⟨h, ne⟩ ⟨hc, hd⟩ hz⟩
  have hp : 0 ≤ r.price H R := by unfold price; trop [hc.nonneg, h.old.one_lt]
  have he : 0 ≤ r.error H R := by unfold error; trop [hc.nonneg, h.old.one_lt]
  exact ⟨(fun _ _ _ => 0),
    ⟨NearlyInternalOn.const _,
      fun _ _ _ => (LineExtensionBound.zero _).mono hp, fun _ _ _ _ _ _ => rfl⟩,
    fun _ _ _ => rfl,
    fun _ hx => (ne ⟨_, hx⟩).elim,
    ((LineExtensionBound.zero _).mono he).congr (fun _ hp => (ne ⟨_, hp.2⟩).elim)⟩

end Scroll
end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
