module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HarpGame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy.Toolkit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Safety

Product/retiming/duality lemmas for the safety sectors of the angular
lemma (ADS janchor), in physical strip coordinates. After a carrier
is removed the non-mixed hard safety sectors have narrow *angular*
bandwidth and, except in
the solo case, a simple joint box criterion. In the solo case
`Bank.transmit` helps preserve finer *level* localization through
multiplication by low waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Harp.Radio

set_option autoImplicit false

noncomputable section
@[expose] public section
section

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

open scoped ZoomCalc.ZRead KArith
open Dairy

variable {l k : Label} {a : Plaque} {i : Stamp} {f g : Scalar} {y : K}

def solo : Plaque → Prop
  | .one _ => True
  | _ => False

/-! ## Broadcast and reception

`C`, `X`, `L`, `R` are respectively cost of charge, cost of support
radius, implied level cap, radial bandwidth in each `Channel`
(non-mixed hard safety). -/

def C (N : ℝ) : Plaque → ℝ
  | .one _ | .twin _ | .mix _ _ => N
  | _ => 0

abbrev X (w : ℝ) (a : Plaque) := a.trailCost w

def L (N w : ℝ) (a : Plaque) := C N a + 2 * X w a

def R (N w : ℝ) (a : Plaque) := C N a + X w a

def turn (t : K) := |t| / t

def tone (l : Label) (a : Plaque) := turn l.q * a.center

theorem tone_opp (l : Label) (a : Plaque) : tone (-l) a.opp = - tone l a := by
  unfold tone turn
  rw [show a.opp.center = a.center by cases a <;> rfl]
  change |-l.q| / (-l.q) * _ = _
  rw [abs_neg, div_neg, neg_mul]

theorem turn_pos {x : K} (h : 0 < x) : turn x = 1 := by
  rw [turn, abs_of_pos h, div_self h.ne']

theorem turn_neg {x : K} (h : x < 0) : turn x = -1 := by
  rw [turn, abs_of_neg h, neg_div, div_self h.ne]

theorem turn_eq {N : ℝ} {x y : K} (n : 0 < N) (e : ExactPrice (-N) x)
    (d : Price 0 (y - x)) : turn y = turn x := by
  have c := d.high (neg_lt_zero.mpr n)
  rcases lt_or_gt_of_ne e.ne_zero with h | h
  · have g := neg_pos.mp (Split.upgrade e.neg (neg_pos.mpr h)
      (show High (-N) (-y - -x) by rw [show -y - -x = -(y - x) by karith]; exact c.neg)).2
    rw [turn_neg h, turn_neg g]
  · rw [turn_pos h, turn_pos (Split.upgrade e h c).2]

theorem channel_safe [Request] [Design] [Forecast] {s : Stage} {w : ℝ}
    (hl : l ≠ 0) (plain : ¬a.IsMix) :
    Safety s w l a f ↔ Profile l f ∧
      s.Sector l a.center (a.key s.toPlane l) (a.levelCost s.bandN w) w f := by
  rw [Safety, ite_eq_right hl, ite_eq_right plain]

section
variable [Request] [Design] [Forecast]

structure Channel (s : Stage) (w : ℝ) (c : Cellar) (l : Label) (a : Plaque) : Prop where
  env : Env s w c
  addr : Addr s c l a
  ne : l ≠ 0
  plain : ¬a.IsMix

variable {s : Stage} {w : ℝ} {c : Cellar}

abbrev wave (s : Stage) (l : Label) (a : Plaque) := tilted s.toPlane l (tone l a)

abbrev Box (s : Stage) (w : ℝ) (l : Label) (a : Plaque) :=
  Packed s.toPlane l (X w a) (R s.bandN w a) w (tone l a)

namespace Channel

variable (t : Channel s w c l a)
include t

theorem charge : ExactPrice (-C s.bandN a) l.q := by
  have h := t.addr
  cases a with
  | base | two =>
    have h : Tiny c l := h
    simpa [C] using ((show _ ∨ _ from h).resolve_left t.ne).1
  | one i | twin i => exact Like.charge h
  | mix i j => exact Mix.charge h

theorem center : Price (-L s.bandN w a) a.center := by
  have h := t.addr
  cases a with
  | one i =>
    simp only [L, C, X, Plaque.trailCost, Plaque.center, mul_zero, add_zero]
    exact (t.env.large (Like.family h)).level.price
  | twin i =>
    simp only [L, C, X, Plaque.trailCost, Plaque.center, mul_zero, add_zero]
    zprice [(t.env.large (Like.family h)).level]
  | _ => exact Price.zero

theorem cpos : 0 ≤ C s.bandN a := by cases a <;> first | exact (margins s).n.le | exact le_rfl
theorem cn : C s.bandN a ≤ s.bandN := by cases a <;> first | exact (margins s).n.le | exact le_rfl

theorem xpos : 0 ≤ X w a := by cases a <;> first | exact le_rfl | exact t.env.pos.le

theorem xw : X w a ≤ w := a.trail_le t.env.pos.le

theorem shoulder : Shoulder l (X w a) (R s.bandN w a) w (C s.bandN a) :=
  ⟨t.xpos, t.xw, add_nonneg t.cpos t.xpos, by unfold R; karith [t.xw], t.cpos, t.charge⟩

theorem lpos : 0 ≤ L s.bandN w a := add_nonneg t.cpos (mul_nonneg (by norm_num) t.xpos)

theorem cost_eq (ha : ¬ solo a) : a.levelCost s.bandN w = L s.bandN w a := by
  have := t.plain
  cases a <;> simp_all only [solo, Plaque.IsMix, L, C, Plaque.levelCost, X, Plaque.trailCost, mul_zero,
    add_zero, zero_add, not_true_eq_false]

theorem cost : a.levelCost s.bandN w ≤ L s.bandN w a := by
  by_cases ha : solo a
  · rw [show a.levelCost s.bandN w = 0 by cases a <;> first | rfl | cases ha]
    exact t.lpos
  · exact (t.cost_eq ha).le

theorem bank (hf : Profile l f) : Bank s.toPlane w l 0 f :=
  ⟨t.env.plane, t.charge.ne_zero, .zero, hf⟩

theorem profile (hf : Safety s w l a f) : Profile l f :=
  ((channel_safe t.ne t.plain).mp hf).1

variable [PlaneTheory] [ModeTheory]

theorem safe (hf : Profile l f) :
    Safety s w l a f ↔
      (t.bank hf).Program (tone l a) w (fun h => Price (-a.levelCost s.bandN w) (h - a.center)) := by
  rw [channel_safe t.ne t.plain, and_iff_right hf]
  exact (Bank.program_iff (Bank.aligned_center t.env.plane
    (by rw [tone, turn, sub_self]; exact .zero))).symm

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [ElemTheory] [FourierTheory]

theorem box (hy : Price (C s.bandN a) (l.pitch - y)) (hf : Profile l f) :
    (t.bank hf).Program (tone l a) w (fun h => Price (-L s.bandN w a) h) ↔ Box s w l a y f := by
  rw [(t.bank hf).box t.charge t.lpos le_rfl,
      show (L s.bandN w a - C s.bandN a) / 2 = X w a by unfold L; karith,
      show (L s.bandN w a + C s.bandN a) / 2 = R s.bandN w a by unfold L R; karith]
  exact t.shoulder.pitch t.env.plane hf.flo hy

/-- Joint cap on each safety sector. The key center was chosen
to fit exactly the angular carrier of the channel. -/
theorem broadcast (hf : Safety s w l a f) (hy : Price (C s.bandN a) (l.pitch - y)) :
    Box s w l a y f := by
  refine (t.box hy (t.profile hf)).mp (((t.safe (t.profile hf)).mp hf).mono ?_)
  intro h d
  simpa using (d.mono (neg_le_neg t.cost)).add t.center

theorem receive (ha : ¬solo a) (hy : Price (C s.bandN a) (l.pitch - y)) (hf : Profile l f)
    (h : Box s w l a y f) : Safety s w l a f := by
  rw [t.safe hf, t.cost_eq ha]
  exact ((t.box hy hf).mpr h).mono fun _ d => d.sub t.center

end Channel
end

/-! ## Modulation -/

abbrev Field2 := K × K → KC

section
variable {u v : Field2} {b r w : ℝ}

def Patch (b r w : ℝ) (u : Field2) : Prop :=
  ∀ x, Price (-b) x → ∀ t, Hol u (rect r w x t)

theorem Patch.meet (p : Patch b r w u) (e : -b ≤ r)
    (s : SpanX b v) (h : Width2 r w v) : Width2 r w (u * v) := by
  rintro ⟨x, t⟩
  by_cases hx : Price (-b) x
  · exact (p x hx t).mul (h (x, t))
  refine (Hol.const (0 : KC)).congr ?_
  intro z hz
  have : v z = 0 := by
    by_contra n
    exact hx (by simpa using (s z n).sub ((mem_disc.mp hz.1).price.mono e))
  simp [this]

theorem Patch.mono {b' r'} (p : Patch b r w u) (be : b' ≤ b) (re : r ≤ r') : Patch b' r' w u :=
  fun x hx t => (p x (hx.mono (neg_le_neg be)) t).mono (rect_mono re le_rfl)

theorem patch (h : Width2 r w u) : Patch b r w u :=
  fun x _ t => h (x, t)

/-- Cut off a local modulator on the wider span, at cost zero.
Only used for solo transmission. -/
def gate (w : ℝ) (v : K × K) : KC :=
  (↑(K.smoothTransition (mon (-w) + v.1)) : KC) *
    ↑(K.smoothTransition (mon (-w) - v.1))

theorem gate_on (hw : 0 < w) (z : K × K) (hz : Price 0 z.1) : gate w z = 1 := by
  rw [gate, K.smoothTransition.one_of_one_le, K.smoothTransition.one_of_one_le]
  · simp
  · zprice +sign [hw, hz]
  · zprice +sign [hw, hz]

theorem gate_span : SpanX w (gate w) := by
  intro z ne
  refine (ExactPrice.mon _).price.of_abs_le ?_
  rw [abs_of_pos (mon_pos _), abs_le]
  constructor
  · by_contra! h
    apply ne
    rw [gate, K.smoothTransition.zero_of_nonpos (by karith [h])]
    simp
  · by_contra! h
    apply ne
    rw [gate, K.smoothTransition.zero_of_nonpos (show mon (-w) - z.1 ≤ 0 by karith [h])]
    simp

theorem gate_width [ElemTheory] : Width2 0 w (gate w) := by
  refine Width2.glide_iff.mpr fun x t gx _ =>
    ((glide_iff.mp hol_smoothTransition ((Glide.const _).add gx)).ofK).mul
      ((glide_iff.mp hol_smoothTransition ((Glide.const _).sub gx)).ofK)

theorem extension [ElemTheory] (hw : 0 < w) (p : Patch w 0 w u) (l : Lifts u) (s : SpanX 0 v)
    (t : K) : ∃ m, UniformZ 0 m ∧ ∀ x, (u * v) (x, t) = m x * v (x, t) := by
  refine ⟨fun x => (u * gate w) (x, t), ⟨?_, glide_iff.mpr fun _ gx =>
    (p.meet (by karith [hw]) gate_span gate_width).arc gx (.const t)⟩, ?_⟩
  · simp only [Pi.mul_apply, gate]
    zread [l]
  · intro x
    simp only [Pi.mul_apply]
    by_cases ne : v (x, t) = 0
    · rw [ne, mul_zero, mul_zero]
    · rw [gate_on hw _ (by simpa using s (x, t) ne), mul_one]
end

/-- Slip across a near change of pitch, on one angular slice.
Independent of span. -/
theorem slip_width [PlaneTheory] [ElemTheory]
    {p : Plane} {w C : ℝ} (hp : p.Valid w) (hq : Price (-C) l.q) {δ} (d : Price C δ) (z t : K) :
    UniformZ 0 (fun x => KC.phase (p.slip l z δ (x, t))) := by
  constructor
  · simp only [Plane.slip]
    zread []
  refine glide_iff.mpr fun x g => ?_
  have m : Price 0 (δ * l.q * p.D t) := by zprice [d, hq, (thread_D hp).price t]
  simp only [Plane.slip]
  exact ((Glide.const _).add ((g.sub (.const _)).times m (by karith))).phase

variable [Request] [Design] [Forecast]
variable {s : Stage} {w : ℝ} {c : Cellar}

omit [Request] [Design] [Forecast] in
theorem at_pitch (l : Label) (b : ℝ) : Price b (l.pitch - l.pitch) := by rw [sub_self]; exact .zero

namespace Channel
variable (t : Channel s w c l a)
include t

theorem same_tone (fee : Price 0 (k.q - l.q)) : tone k a = tone l a := by
  by_cases h : C s.bandN a = s.bandN
  · unfold tone
    rw [turn_eq (by rw [h]; exact (margins s).n) t.charge fee]
  · rw [tone, tone, show a.center = 0 by cases a <;> first | rfl | exact (h rfl).elim, mul_zero, mul_zero]

variable [PlaneTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
variable [TransferTheory] [FilterTheory] [ElemTheory] [FourierTheory]

/-- One channel into another at the same plaque.
Used for products and retiming. The modulator is slow on the entire
possible support and a buffer in the (more delicate) solo case. -/
theorem send (r : Channel s w c k a) (step : Price (C s.bandN a) (l.pitch - k.pitch))
    (fee : Price 0 (k.q - l.q)) (hf : Safety s w l a f) (hg : Profile k g)
    {m : Field2} (ml : Lifts m) (mp : Patch w 0 w m)
    (eq : s.strip k k.pitch g = m * s.strip l k.pitch f) : Safety s w k a g := by
  have A := t.broadcast hf step
  have d : wave s k a k.pitch g = m * wave s l a k.pitch f := by
    funext v
    rw [wave, tilted, t.same_tone fee, eq, Pi.mul_apply, mul_left_comm]
    rfl
  have B : Box s w k a k.pitch g := by
    change SpanX _ (wave _ _ _ _ _) ∧ Width2 _ w (wave _ _ _ _ _)
    rw [d]
    exact ⟨fun v h => A.1 _ (right_ne_zero_of_mul h),
      (mp.mono t.xw t.shoulder.r0).meet (by karith [t.xpos, t.shoulder.r0]) A.1 A.2⟩
  by_cases si : ¬solo a
  · exact r.receive si (at_pitch ..) hg B
  replace si : solo a := not_not.mp si
  obtain ⟨i, rfl⟩ : ∃ i, a = .one i := by cases a <;> first | exact ⟨_, rfl⟩ | cases si
  have cap : L s.bandN w (.one i) = s.bandN := by simp [L, C, X, Plaque.trailCost]
  have span : SpanX 0 (wave s l (.one i) k.pitch f) := A.1
  have zero : -(Plaque.one i).levelCost s.bandN w = 0 := neg_zero
  have prog := (t.safe (t.profile hf)).mp hf
  rw [r.safe hg, zero]
  rw [zero] at prog
  refine (t.bank (t.profile hf)).transmit (r.bank hg) (margins s).n t.charge fee
    (cap ▸ t.center) prog ((r.box (at_pitch ..) hg).mpr B).keys ?_
  intro z
  obtain ⟨m₁, h₁, e₁⟩ := extension t.env.pos mp ml span z
  refine ⟨(l.pitch - k.pitch) * s.d z, z, _, ?_, mul_uniform h₁
    (slip_width t.env.plane t.charge.price step k.pitch z), ?_⟩
  · exact Dairy.mul_price_unit step ((thread_d t.env.plane).price z)
  · intro x
    change wave _ _ _ _ _ _ = _
    rw [d, e₁, wave, tilt_transition t.env.plane (t.profile hf).flo _ l.pitch, ← mul_assoc]
    rfl

end Channel

/-! ## Applications -/

theorem mute (hl : l ≠ 0) (ha : a.IsMix) (hf : Safety s w l a f) : f = 0 := by
  rwa [Safety, ite_eq_right hl, ite_eq_left ha] at hf

omit [Request] [Design] [Forecast] in
theorem tilt_pair (p : Plane) (b b' : K) (k l : Label) (y : K) (f g : Scalar) :
    tilted p (k + l) (b + b') y (f * g) = tilted p k b y f * tilted p l b' y g := by
  funext v
  rw [Pi.mul_apply, tilted, p.strip_mul, Pi.mul_apply, add_mul, KC.phase_add, mul_mul_mul_comm]
  rfl

section Unary
variable [PlaneTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
variable [TransferTheory] [FilterTheory] [ElemTheory] [FourierTheory]

theorem off (e : Env s w c) (h : Addr s c l a) (hl : l ≠ 0)
    (hf : Safety s w l a f) : Off f := by
  by_cases mix : a.IsMix
  · rw [mute hl mix hf]; exact fun _ _ => rfl
  have t : Channel s w c l a := ⟨e, h, hl, mix⟩
  intro Y hy
  by_contra ne
  have u : Price (-X w a) (s.xiCoord l.pitch Y) :=
    (t.broadcast hf (at_pitch ..)).1 (_, _) (mul_ne_zero (KC.phase_ne_zero _)
      ((Chart.detect e.plane (t.profile hf).flo _ _).mp ne))
  rw [Chart.position e.plane l.pitch Y] at hy
  exact e.far (h.chamber hl)
    (by zprice [hy, u, t.xw, e.le_n, e.rho.price (Y 3), e.road.xi.unit (Y 3), (margins s).n])

variable [StripTheory]

/-- Dual angular test. Opposite channels cancel carriers;
the integrated product sees only the angular buffer. -/
theorem monitor (e : Env s w c) (h : Addr s c l a) (hl : l ≠ 0)
    (hf : Safety s w l a f) (hg : Safety s w (-l) a.opp g) : Narrow w (f * g) := by
  by_cases mix : a.IsMix
  · rw [mute hl mix hf, zero_mul]
    exact Narrow.zero
  have t : Channel s w c l a := ⟨e, h, hl, mix⟩
  have r : Channel s w c (-l) a.opp := ⟨e, h.opp, neg_ne_zero.mpr hl, by cases a <;> exact mix⟩
  have p : Profile 0 (f * g) := by simpa using (t.profile hf).mul (r.profile hg)
  refine StripTheory.narrow e.plane p l.pitch ?_
  have m := tilt_pair s.toPlane (tone l a) (tone (-l) a.opp) l (-l) l.pitch f g
  rw [show tone l a + tone (-l) a.opp = 0 by rw [tone_opp, add_neg_cancel],
    tilted_zero, add_neg_cancel] at m
  rw [m]
  intro x z
  exact (hol_vertical ((t.broadcast hf (at_pitch ..)).2 (x, z))).mul
    (hol_vertical ((r.broadcast hg (by rw [neg_pitch]; exact at_pitch ..)).2 (x, z)))

variable [EnvTheory]

theorem shift (e : Env s w c) (h : Addr s c l a) (h' : Addr s c k a)
    (d : Shift s l k) (hf : Safety s w l a f) : Safety s w k a (retime l k f) := by
  have env := EnvTheory.laws e
  by_cases mix : a.IsMix
  · change Safety s w k a (carrier l k * f)
    rw [mute d.nonzero mix hf, mul_zero]
    exact env.safe_zero h'
  have t : Channel s w c l a := ⟨e, h, d.nonzero, mix⟩
  have r : Channel s w c k a := ⟨e, h', d.symm.nonzero, mix⟩
  refine t.send r ((h'.shift_pitch d.symm).mono (t.cn.trans (margins s).n_shift))
    (by rw [d.charge, sub_self]; exact .zero) hf
    ((env.safe_jar h hf).retime d.charge).toProfile
    (m := fun v => carrier l k (s.station k.pitch v)) ?_ (patch ?_) ?_
  · exact (reg_carrier l k).lifts.comp (Chart.lifts_station e.plane k.pitch) (mapsTo_univ ..)
  · have e₁ : s.pitchR ≤ s.fy 0.09 := by eprice [s.weight_pos]
    exact StripTheory.retime e.plane _
      (by zprice [e₁, e.reach (h'.chamber r.ne), d.transverse, e.pos])
      (d.twist.mono (by karith [e.pos]))
  · exact s.strip_mul_left d.charge k.pitch (carrier l k) f

end Unary

/-- The repeated atom. Unlike opposed atoms, these two have
closely matching charge, hence identical carriers add into the twin carrier;
the output level window only needs the simple box bound. -/
theorem twin [PlaneTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [FourierTheory]
    (e : Env s w c) (hk : Like s c k i 1) (hl : Like s c l i 1)
    (hm : Like s c (k + l) i 2) (hf : Safety s w k (.one i) f) (hg : Safety s w l (.one i) g) :
    Safety s w (k + l) (.twin i) (f * g) := by
  have t : Channel s w c k (.one i) := ⟨e, hk, q_nonzero hk.charge.ne_zero, id⟩
  have u : Channel s w c l (.one i) := ⟨e, hl, q_nonzero hl.charge.ne_zero, id⟩
  have r : Channel s w c (k + l) (.twin i) := ⟨e, hm, q_nonzero hm.charge.ne_zero, id⟩
  have a := t.broadcast hf hk.pitch
  have b := u.broadcast hg hl.pitch
  have n := (margins s).n
  have d : Price 0 (l.q - k.q) := by simpa using hl.close.sub hk.close
  have d' : Price 0 (2 * k.q - (k + l).q) := by
    rw [show (k + l).q = k.q + l.q by rfl, show 2 * k.q - (k.q + l.q) = -(l.q - k.q) by karith]
    exact d.neg
  have coherence : tone (k + l) (.twin i) = tone k (.one i) + tone l (.one i) := by
    simp only [tone, Plaque.center]
    have e₂ : turn (2 * k.q) = turn k.q := by
      rw [turn, turn, abs_mul, abs_of_pos (show (0 : K) < 2 by karith),
          mul_div_mul_left _ _ (by norm_num : (2 : K) ≠ 0)]
    rw [turn_eq n hk.charge d, ← turn_eq n hm.charge d', e₂]
    karith
  refine r.receive id hm.pitch ((t.profile hf).mul (u.profile hg)) ?_
  rw [Box, Packed, coherence, tilt_pair]
  exact ⟨fun v h => a.1 _ (left_ne_zero_of_mul h), fun v => (a.2 v).mul (b.2 v)⟩

/-! ## Low plaque interface -/

def LowCase (a : Plaque) := a = .base ∨ a = .two

theorem strip_chamber (s : Stage) (hf : Profile 0 f) (y : K) :
    s.strip 0 y f = chamberSlice s y f := by
  rw [Plane.strip_null]
  exact funext fun v => (hf.flo.still.section_eq (s.station y v)).symm

theorem soft : Safety s w 0 a f ↔ Trail s w (X w a) f := by rw [Safety, ite_eq_left rfl]

namespace LowCase
variable (h : LowCase a)
include h

theorem channel (e : Env s w c) (d : Addr s c l a) (hl : l ≠ 0) : Channel s w c l a :=
  ⟨e, d, hl, by rcases h with rfl | rfl <;> exact id⟩

omit [Request] [Design] [Forecast] in
theorem pos (hw : 0 < w) : 0 ≤ X w a := by
  rcases h with rfl | rfl
  · exact le_rfl
  · exact hw.le

theorem box : Box s w l a y f ↔
    SpanX (X w a) (s.strip l y f) ∧ Width2 (X w a) w (s.strip l y f) := by
  have tz : tone l a = 0 := by rcases h with rfl | rfl <;> exact mul_zero _
  have cr : C s.bandN a = 0 := by rcases h with rfl | rfl <;> rfl
  rw [Box, tz, packed_zero, R, cr, zero_add]

theorem step (near : Near l y) (hl : l ≠ 0) : Price (C s.bandN a) (l.pitch - y) := by
  rcases h with rfl | rfl <;> exact Or.resolve_left near hl

variable [PlaneTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
variable [TransferTheory] [FilterTheory] [ElemTheory] [FourierTheory]

theorem hard (e : Env s w c) (d : Addr s c l a) (hl : l ≠ 0)
    (near : Near l y) (hf : Safety s w l a f) :
    SpanX (X w a) (s.strip l y f) ∧ Width2 (X w a) w (s.strip l y f) :=
  h.box.mp ((h.channel e d hl).broadcast hf (h.step near hl))

variable [EnvTheory]

theorem localize (e : Env s w c) (d : Addr s c l a) (hy : c.chamber y)
    (near : Near l y) (hf : Safety s w l a f) :
    Patch (w - X w a) (X w a) w (s.strip l y f) := by
  by_cases hl : l = 0
  · subst l
    have t := soft.mp hf
    rw [strip_chamber _ t.toProfile]
    intro x hx z
    exact (EnvTheory.laws e).trail_chamber t (h.pos e.pos) (a.trail_le e.pos.le) hy
      (by simpa using hx) z
  exact patch (h.hard e d hl near hf).2

theorem accept (e : Env s w c) (d : Addr s c l a) (hy : c.chamber y)
    (near : Near l y) (hf : Profile l f) (span : SpanX 0 (s.strip l y f))
    (width : Width2 (X w a) w (s.strip l y f)) : Safety s w l a f := by
  have xpos := h.pos e.pos
  by_cases hl : l = 0
  · subst l
    rw [strip_chamber _ hf] at width span
    exact soft.mpr ((EnvTheory.laws e).trail_of_chamber hf xpos (a.trail_le e.pos.le) hy
      (fun x t => width (x, t)) (fun x t ne => by simpa using span (x, t) ne))
  exact (h.channel e d hl).receive (by rcases h with rfl | rfl <;> exact id)
    (h.step near hl) hf (h.box.mpr ⟨fun v ne => (span v ne).mono (neg_le_neg xpos), width⟩)

/-- With a hard base factor the span is actually of cost zero.
Thus output (even soft) can be read from the local box. -/
theorem multiply (e : Env s w c) (dk : Addr s c k .base) (dl : Addr s c l a)
    (d : Addr s c (k + l) a) (m : Meet k l) (hk : k ≠ 0)
    (hf : Safety s w k .base f) (hg : Safety s w l a g) : Safety s w (k + l) a (f * g) := by
  obtain ⟨y, n₁, n₂, n⟩ := m
  have hy := e.nearby (dk.chamber hk) (Or.resolve_left n₁ hk)
  have base : LowCase .base := .inl rfl
  obtain ⟨span, width⟩ := base.hard e dk hk n₁ hf
  have xp := h.pos e.pos
  have p := (h.localize e dl hy n₂ hg).mono (sub_nonneg.mpr (a.trail_le e.pos.le)) le_rfl
  have env := EnvTheory.laws e
  refine h.accept e d hy n ((env.safe_jar dk hf).mul (env.safe_jar dl hg)).toProfile ?_ ?_
  · rw [Plane.strip_mul]
    exact fun _ h => span _ (left_ne_zero_of_mul h)
  · rw [Plane.strip_mul, mul_comm]
    exact p.meet (by simpa) span (fun v => (width v).mono (rect_mono xp le_rfl))

end LowCase

theorem bridge (t : Channel s w c l a) (r : Channel s w c k a)
    (n : Near l y) (n' : Near k y) : Price (C s.bandN a) (l.pitch - k.pitch) := by
  cases a with
  | base | two =>
    change Price 0 _
    simpa using (Or.resolve_left n t.ne).sub (Or.resolve_left n' r.ne)
  | one i | twin i =>
    change Price s.bandN _
    simpa using (Like.pitch t.addr).sub (Like.pitch r.addr)
  | mix i j => exact (t.plain trivial).elim

variable [PlaneTheory] [ModeTheory] [IntegrationTheory] [GenericTheory] [ArcTheory]
variable [TransferTheory] [FilterTheory] [ElemTheory] [FourierTheory]
variable [EnvTheory] [StripTheory]

/-- Multiplication by a base wave. Soft multipliers supply
a local modulator on exactly the required span in the output
frame. -/
theorem multiply (e : Env s w c) (dk : Addr s c k .base) (dl : Addr s c l a)
    (d : Addr s c (k + l) a) (m : Meet k l) (or : k ≠ 0 ∨ l ≠ 0)
    (hf : Safety s w k .base f) (hg : Safety s w l a g) : Safety s w (k + l) a (f * g) := by
  by_cases hl : l = 0
  · subst l
    exact LowCase.multiply dl.soft e dk dl d m (or.resolve_right (by simp)) hf hg
  by_cases z : k + l = 0
  · have soft : Addr s c 0 a := z ▸ d
    have hk : k ≠ 0 := by rintro rfl; exact hl (by simpa using z)
    exact LowCase.multiply soft.soft e dk dl d m hk hf hg
  have env := EnvTheory.laws e
  by_cases mix : a.IsMix
  · rw [mute hl mix hg, mul_zero]
    exact env.safe_zero d
  have t : Channel s w c l a := ⟨e, dl, hl, mix⟩
  have r : Channel s w c (k + l) a := ⟨e, d, z, mix⟩
  obtain ⟨y, n₁, n₂, n⟩ := m
  have fee : Price 0 (Label.q (k + l) - l.q) := by
    change Price 0 (k.q + l.q - l.q)
    rw [add_sub_cancel_right]
    rcases dk with rfl | sm
    · exact .zero
    · exact sm.1.price
  have near : Near k (k + l).pitch := by
    rcases n₁ with h | h
    · exact .inl h
    · exact .inr (by simpa using h.sub (Or.resolve_left n z))
  have base : LowCase .base := .inl rfl
  have piece := base.localize e dk (d.chamber z) near hf
  have pf := (env.safe_jar dk hf).toProfile
  exact t.send r (bridge t r n₂ n) fee hg (pf.mul (t.profile hg))
    (StripTheory.laws e.plane pf _).reg.lifts
    (by simpa only [X, Plaque.trailCost, sub_zero] using piece)
    (s.strip_mul ..)

omit [Zoom] [Request] [Design] [Forecast] in
theorem safetyTheory : SafetyTheory where
  laws e := {
    off := off e
    shift := shift e
    moment := monitor e
    mul := multiply e
    mul_twin := fun hk hl h _ => twin e hk hl h
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.Harp.Radio.safetyTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Harp.Radio
