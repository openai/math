module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.KeywayTxn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Lustre
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Functor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Writing and reading a packet

Provider of `Txn.Theory`.

* Writing: a recipe for ink `Writer`, under Legendre calibrations `Clear`;
  axis `billing` reduces by `compensation`; theorem `etch`.
* Reading: lanes at a stage are `clean` and meet the single-side criteria.
  Two legs suffice for `sings`. For full tickets:
  reduce the physical packet to a mean moment in a common band;
  `book` the offsets, read a `pair` (this uses the physical
  response theorem of `Dict.StressTheory`);
  resolve the screen offsets in `speak_of_dual` using one further
  scalar identity to adequate precision;
  finally verify the latter by the polarization `dictionary`.

The writing pays to much higher accuracy than needed in this
reading, and is also for use in other kinds of packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Txn

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc
open scoped Classical Matrix
open Geo Stave Lyre Head DSL Dict

section
open scoped RealArith

variable [Zoom]

/-! ## Chirps

The active launch warp already forms the Legendre pair required by the
inversion formula. The slope gain is positive and of price zero *globally*.
Calibration for writing is only used on the luminous axis.
-/

theorem vertical (f : Coord K → K) (l : Launch K) (v : K) :
    difZ (fun u => f (l, u)) v 1 = difZ f (l, v) (0, 1) := by
  rw [← difZ_line, ← difZ_line (X := Coord K)]
  simp

theorem Coil.air [ArcTheory] [TransferTheory] [FilterTheory]
    {c : Coil} (t : c.Tuned) {r} (fit : c.Fits r) (l) :
    Synth.Air 0 (fun v => c.wing.leg (l, v)) (fun v => c.wing.warp.g (l, v))
      (fun v => difZ c.wing.warp.g (l, v) (0, 1)) := by
  obtain ⟨g, L⟩ := t.fine.crisp l
  refine
    { lift_L := L.lifts
      lift_g := g.lifts
      lift_s := ?_
      hol_L := L.hol
      hol_g := g.hol
      hol_s := ?_
      dif_L := fun v => (vertical _ l v).trans ((t.legal fit (fun _ _ => rfl)).dif_leg _)
      dif_g := vertical _ l
      pos_s := fun v => (t.fine.sensitive _).1
      price_s := fun v => by rw [neg_zero]; exact (t.fine.sensitive _).2.price
      price_s_inv := fun v => (t.fine.sensitive _).2.inv.price }
  · simp_rw [← vertical]
    have h := g.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, g.hol x⟩)
    exact h.comp (f := fun x => (x, 1)) (.pair .id (.const _)) (by simp)
  · intro x
    simp_rw [← vertical]
    exact (g.hol x).hol_difZ_const (.disc _ _) _

-- Pointwise part of the short chord estimate.

theorem Coil.slope {c : Coil} (t : c.Tuned) {a} (h : c.Wavy a) :
    Price 0 (c.wing.warp.slope a) := by
  obtain ⟨y, hy, ha⟩ := h
  have lin := (t.safe hy).toShape.τ_short ha
  have pivot_in : (pivot y, 0) ∈ c.window y :=
    ⟨show High _ (y - y) by rw [sub_self]; exact .zero, .zero⟩
  have d := (t.safe hy).dτ_bound pivot_in
  have dp := (Price.ofNat 2).of_le ((by norm_num : (0 : K) ≤ 0.95).trans d.1)
    (d.2.trans (by norm_num))
  have sec : Price c.fee ((c.chord y).τ a) := by
    have dp' := dp.mul ha.2
    rw [zero_add] at dp'
    simpa only [sub_add_cancel] using
      (lin.mono (le_add_of_nonneg_right t.pattern.buffer_pos.le)).add dp'
  rw [(t.place hy ha).slope]
  have big : Low 0 (1000 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  simpa only [zero_add, sub_self] using sec.div (big.mul t.pattern.length.low)

section

variable [Request] [Design] [Forecast] (i : Issue) (h : Hue i.menu)

abbrev gap := i.y.f * h.band.gap
abbrev cost := i.y.f * h.band.chirp

section
variable [Flute]

abbrev gLine (l : Launch K) (v : K) := (warp i h).g (l, v)
abbrev LLine (l : Launch K) (v : K) := (wing i h).leg (l, v)

/-- Calibrations at every illuminated point. -/
structure Clear : Prop where
  air (l) : Synth.Air 0 (LLine i h l) (gLine i h l) (gainAt i h l)
  g_price (l) {v} : Price 0 v → Price (-gap i h) (gLine i h l v)
  L_price (l) {v} : Price 0 v → Price (-gap i h) (LLine i h l v)
  slope {a} : i.roll.Lit h a → Price 0 ((warp i h).slope a)
  q {a} : i.roll.Lit h a → contract ((wing i h).w 0 a) (i.roll.Q h) =
    gLine i h a.1 ((warp i h).slope a)
  p {a} : i.roll.Lit h a → contract ((wing i h).w 0 a) (i.roll.P h) =
    let u := (warp i h).slope a
    u * gLine i h a.1 u - LLine i h a.1 u

end

variable {i}

theorem cost_eq : cost i h = 32 * gap i h := mul_left_comm _ _ _

theorem buffer_le (pos : 0 < i.y.f) : 1e8 * (i.y.f * Dial.buffer i.menu) ≤ gap i h := by
  have gp := mul_lt_mul_of_pos_left h.band.gap_bounds.1 pos
  eprice [gp, pos]

theorem clear [Flute] [Camera] [Pen.Press] [Heads] [CameraLaw]
    [TransferTheory] [FilterTheory] [ArcTheory]
    (hi : i.Credible) : Clear i h := by
  obtain ⟨a, ha⟩ := CameraLaw.album _ (hi.ready.picture h.band)
  let c := a.coil h.seat
  have t : c.Tuned := ha.tuned _
  have eq : wing i h = c.wing :=
    congrArg Spindle.wing (hi.receipt.spindle h)
  have well : i.roll.Well i.y.f i.ann := hi.receipt.well
  have scale : c.scale = 1 := rfl
  have q (l) : i.roll.Q h = c.wing.q l := by
    rw [well.Q, well.register.dur, t.q, scale, one_pow, one_smul]
    rfl
  have p (l) : i.roll.P h = c.wing.p l := by
    rw [well.P, well.register.dur, t.p, scale, one_pow, one_smul]
    rfl
  have lit {z} (hz : i.roll.Lit h z) : c.Wavy z := by
    apply t.lit.wavy
    rw [← eq]
    obtain ⟨r, pos, le⟩ := hz
    exact lt_of_lt_of_le (by simpa using K.real_strictMono pos) le
  constructor
  · unfold LLine gLine gainAt warp
    rw [eq]
    exact Coil.air t (ha.fits _)
  · unfold gLine warp
    rw [eq]
    intro l v hv
    exact (t.fine.g_price l hv).mono (neg_le_neg (buffer_le h well.register.pos))
  · unfold LLine
    rw [eq]
    intro l v hv
    exact (t.fine.leg_price l hv).mono (neg_le_neg (buffer_le h well.register.pos))
  · unfold warp
    rw [eq]
    exact fun hz => Coil.slope t (lit hz)
  · intro z hz
    unfold gLine warp
    rw [eq, q z.1]
    exact (t.signature (lit hz)).wq
  · intro z hz
    unfold gLine LLine warp
    rw [eq, p z.1]
    exact (t.signature (lit hz)).wp

end

theorem low_two : Low 0 (2 : KC) := by
  have k : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  simpa using k.ofK

/-! ## The written signal -/

/-- Recipes are differential, so preserve the unit support condition. -/
theorem unit_support (e : Synth.Recipe) (s : K → K) {f : K → KC}
    (hf : ∀ v, 1 < |v| → f v = 0) : ∀ v, 1 < |v| → e.run s f v = 0 := by
  induction e with
  | input => exact hf
  | add _ _ ia ib => intro v hv; simp only [Synth.Recipe.run, ia v hv, ib v hv, add_zero]
  | scale _ _ ih | slope _ ih | root _ ih =>
    intro v hv; simp only [Synth.Recipe.run, ih v hv, mul_zero]
  | dif a ih =>
    intro v hv
    simp only [Synth.Recipe.run]
    rw [difZ_congr (g := fun _ => (0 : KC)), difZ_const]
    obtain ⟨p, hp⟩ := exists_low (sub_pos.mpr hv).ne'
    refine Filter.eventually_of_mem (disc_mem_nhdsZ p) (fun w hw => ih w ?_)
    have e := High.abs_lt hw hp
    rw [abs_of_pos (sub_pos.mpr hv), abs_sub_comm] at e
    exact (sub_lt_sub_iff_left _).mp ((abs_sub_abs_le_abs_sub v w).trans_lt e)

/-- Holomorphic at enough bandwidth to absorb the modulating phase. -/
theorem modulate [ArcTheory] [ElemTheory]
    {r w : ℝ} (hw : w ≤ r) (hr : 0 ≤ r)
    {φ : K → K} (lift : Lifts φ) (hol : ∀ x, Hol φ (disc 0 x))
    (price : ∀ x, Price 0 x → Price (-r) (φ x))
    {f : K → KC} (hf : PhaseBand 0 w f) :
    PhaseBand 0 r (fun x => KC.phase (φ x) * f x) where
  lifts := lift.phase.mul hf.lifts
  support x hx := hf.support x (right_ne_zero_of_mul hx)
  hol x := by
    by_cases px : Price 0 x
    · apply Hol.mul _ ((hf.hol x).mono (disc_anti hw))
      intro a arc path
      have path0 := path.mono_right (disc_anti hr)
      refine (hol x arc path0).phase (fun t ht => ?_)
      have bound (y) (hy : y ∈ disc 0 x) : Price (-r) (φ y) :=
        price y (by simpa using (High.price hy).add px)
      have dist : a t ∈ disc r (a 0) := (disc_eq (path zero_mem_delta)).ge (path ht)
      simpa only [neg_add_cancel, sub_zero] using
        ((hol x).high_sub_disc bound (path0 ht) (path0 zero_mem_delta) dist).price
    · apply (Hol.const 0).congr
      intro y hy
      have dy := High.price (disc_anti hr hy)
      have fy : f y = 0 := by
        by_contra h
        have p := hf.support y h
        rw [neg_zero] at p
        exact px (by simpa using p.sub dy)
      simp only [fy, mul_zero]

variable [Request] [Design] [Forecast] {i : Issue} (h : Hue i.menu)

theorem budget (pos : 0 < i.y.f) : 300 * gap i h ≤ fee i := by
  have gp := mul_le_mul_of_nonneg_left h.band.gap_bounds.2 pos.le
  dsimp only [fee, tariff]
  eprice [pos, gp]

theorem cotton : 0 < i.post.cotton h := mon_pos _

theorem cotton_low : Low (gap i h) ((i.post.cotton h)⁻¹) := by
  simpa only [neg_neg] using! (ExactPrice.mon (-gap i h)).inv.low

variable [Flute]

section
variable (reg : i.roll.Register i.y.f)
include reg

theorem pin : Pin.Ready i.roll i.y.f i.post where
  reg := reg
  cotton h := (high_iff_kstrict.mp (Price.one.high
    (neg_lt_zero.mpr (mul_pos reg.pos h.band.gap_pos)))).down

variable [IntegrationTheory]

theorem mass_low :
    Low (gap i h) (Tape.mass i.roll h i.post 24) := by
  apply (cotton_low h).of_abs_le
  rw [abs_of_pos (inv_pos.mpr (cotton h))]
  exact (Tape.mass_lower h (pin reg) (cotton h) _).trans (le_abs_self _)

theorem pair_low :
    Low (fee i) (Tape.pairMass i.roll h i.post) := by
  have t := Tape.teeth_price h reg
  have tp := Tape.teeth_pos h reg
  have s := (cotton_low h).div t.price tp.ne'
  have eq : i.y.f * h.band.grid = 256 * gap i h := mul_left_comm _ _ _
  rw [eq] at s
  have g : 0 < gap i h := mul_pos reg.pos h.band.gap_pos
  apply (s.mono (by rarith [budget h reg.pos, g])).of_abs_le
  rw [abs_of_pos (div_pos (inv_pos.mpr (cotton h)) tp)]
  exact (Tape.pairMass_lower h (pin reg) (cotton h)).trans (le_abs_self _)

end

abbrev target (i : Issue) := (tariff i.menu i.y.f).h

/-- Exponent on the slope integral, after Legendre compensation. -/
def expn (l : Launch K) (u v : K) :=
  i.roll.chirp h * Synth.phase (LLine i h l) (gLine i h l) u v

abbrev mass : KC := Tape.mass i.roll h i.post 24

def finish (e : Synth.Recipe) := e.scale (mass h)⁻¹

/-- Intermediate specification before reading billing. -/
structure Writer (e : Synth.Recipe) : Prop where
  scales : i.roll.Register i.y.f
  clear : Clear i h
  recipe : Synth.Inverts (cost i h) (i.roll.chirp h) (target i + fee i / 2) e

theorem write [SynthTheory]
    (reg : i.roll.Register i.y.f) (c : Clear i h) :
    ∃ e, Writer h e := by
  have big : 0 < cost i h := by
    rw [cost_eq]
    exact mul_pos (by norm_num) (mul_pos reg.pos h.band.gap_pos)
  have bp : 0 < i.roll.chirp h := by rw [reg.chirp]; exact mon_pos _
  have bq : ExactPrice (-cost i h) (i.roll.chirp h) := by rw [reg.chirp]; exact .mon _
  obtain ⟨e, ok⟩ := SynthTheory.invert big bp bq (target i + fee i / 2)
  exact ⟨e, reg, c, ok⟩

namespace Writer

variable {h} {e : Synth.Recipe} (w : Writer h e)
  (l : Launch K) {f : K → KC}
include w

theorem gp : 0 < gap i h := mul_pos w.scales.pos h.band.gap_pos

theorem paid (hf : Wave i h f) :
    Synth.Paid (i.roll.chirp h) (LLine i h l) (gLine i h l) f
      (cost i h) 0 0 (bandwidth i h) (-(fee i / 2))
      (target i + fee i / 2) (stamp i h e l f) := by
  have bd : bandwidth i h = 8 * gap i h := rfl
  apply w.recipe le_rfl _ _ _ (w.clear.air l) hf.band hf.price <;>
    rarith [w.gp, bd, cost_eq h]

theorem ink_price [IntegrationTheory] (hf : Wave i h f) (v) :
    Price (-(fee i)) (ink i h (finish h e) l f v) := by
  have ms : Price (-gap i h) (mass h)⁻¹ := (mass_low h w.scales).ofK.inv
  unfold ink stamp finish
  rw [Synth.Recipe.run]
  exact ((Price.phase _).mul (ms.mul ((w.paid l hf).price v))).mono
    (by rarith [w.gp, cost_eq h, budget h w.scales.pos])

theorem exp_price {u v} (pu : Price 0 u) (pv : Price 0 v) :
    Price (-(48 * gap i h)) (expn h l u v) := by
  have bp : Price (-cost i h) (i.roll.chirp h) := by rw [w.scales.chirp]; exact .mon _
  have Δ := (pu.sub pv).mul (w.clear.g_price l pu)
  rw [zero_add] at Δ
  exact (bp.mul (((w.clear.L_price l pv).sub (w.clear.L_price l pu)).add Δ)).mono
    (by rarith [w.gp, cost_eq h])

variable [ArcTheory] [ElemTheory]

theorem band {u} (pu : Price 0 u) (hf : Wave i h f) :
    PhaseBand 0 (48 * gap i h)
      (fun v => KC.phase (expn h l u v) * stamp i h e l f v) := by
  have le : bandwidth i h ≤ 48 * gap i h := by
    change 8 * gap i h ≤ _
    rarith [w.gp]
  refine modulate le (by rarith [w.gp]) ?_ ?_ (fun _ => w.exp_price l pu) (w.paid l hf).band
  · exact LiftsOn.mul (.const _) (.add
      ((w.clear.air l).lift_L.sub (.const _)) (.mul (.sub (.const _) .id) (.const _)))
  · exact fun x => .mul (.const _) (.add
      (((w.clear.air l).hol_L x).sub (.const _)) (.mul (.sub (.const _) .id) (.const _)))

variable [SynthTheory] [IntegrationTheory]

/-- Reading the waveform back on the slotted tape, after the factored
mass division of `finish`. This combines two operations: averaging at
the fine grid exactly, then paying to undo the integral transform. -/
theorem average {u} (pu : Price 0 u) (hf : Wave i h f) :
    Price (target i)
      ((mass h)⁻¹ * (∫ᶻ t in -Tape.rad i.roll..Tape.rad i.roll,
        let v := Tape.v i.roll h t
        (Tape.weight i.roll h i.post t 0 : KC)^24 *
          (KC.phase (expn h l u v) * stamp i h e l f v)) - f u) := by
  have fine : 48 * gap i h < i.y.f * h.band.grid := by
    have eq : i.y.f * h.band.grid = 256 * gap i h := mul_left_comm _ _ _
    rarith [w.gp, eq]
  have nz : mass h ≠ 0 := (mass_low h w.scales).ofK.ne_zero
  rw [Tape.average h (pin w.scales) 24 fine (w.band l pu hf), inv_mul_cancel_left₀ nz]
  · exact ((w.paid l hf).price_error u).mono (by rarith)
  · intro v hv
    by_contra! big
    refine right_ne_zero_of_mul hv (unit_support e _ ?_ v big)
    exact fun _ h0 => by_contra fun ne => (hf.support ne).not_gt h0

end Writer

/-! ## Billing -/

open Solo (axis)

variable (x : Shot i) {n : ℕ} (g : Ticket i.menu n) (J : SkyInk)

theorem axis_point (r) : x.a (axis r) = atPoint x r := by
  apply Prod.ext
  · funext j
    rw [Shot.a, View.warp_fst, Solo.axis,
      Solo.put_there _ _ (Fin.castSucc_ne_last j), Pi.zero_apply, mul_zero, add_zero]
    rfl
  · exact Solo.put_here 0 _

/-- Color wherever the tint is one. Only depends on launch variables. -/
def dry (t : K) (j : Fin n) (l : Launch K) : KC :=
  Tape.weight i.roll x.h i.post t
    (x.y.psi x.h x.σ l - x.y.psi x.h x.σ x.l) *
  g.ink J j x.σ l (Tape.v i.roll x.h t)

theorem color {z} (hz : Tint x z) (t j) :
    x.p.color i.post g J t j z = dry x g J t j (x.a z).1 := by
  unfold Mount.color Mount.glow
  have e : x.y.tint x.h (x.p.a z) = 1 := hz
  rw [e, one_mul]
  rfl

theorem color_product {r} (ht : Tint x (axis r)) (t) :
    (∏ j, x.p.color i.post g J t j (axis r)) =
    (Tape.weight i.roll x.h i.post t 0 : KC)^n * J x.σ x.l (Tape.v i.roll x.h t) := by
  simp only [color x g J ht, axis_point, atPoint, dry, sub_self,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_eq_single_of_mem g.mark (Finset.mem_univ _)]
  · simp only [Ticket.ink, ↓reduceIte]
  · intro j _ ne
    rw [Ticket.ink, ite_eq_right ne]
    rfl

theorem bill_axis [Camera] [Pen.Press] [Heads]
    {r} (ht : Tint x (axis r)) :
    billing x g J (axis r) =
    ∫ᶻ t in -Tape.rad i.roll..Tape.rad i.roll,
      KC.phase (x.p.reel.chord g t (axis r)) *
        ((Tape.weight i.roll x.h i.post t 0 : KC)^n * J x.σ x.l (Tape.v i.roll x.h t)) := by
  have here : x.p.reel.Here (axis r) := by
    change (i.roll.packet x.h (x.a (axis r))).1 = _
    rw [axis_point]
    rfl
  change (∫ᶻ t in -Tape.rad i.roll..Tape.rad i.roll,
    (∏ j, x.p.reel.theta g t j (axis r)) * ∏ j, x.p.color i.post g J t j (axis r)) = _
  simp only [color_product x g J ht, fun t =>
    x.p.reel.payment g t x.well.ink.balanced here]

abbrev slopeAt (r) := (warp i x.h).slope (atPoint x r)

abbrev shiftAt (r) := contract ((wing i x.h).w 0 (atPoint x r)) (i.roll.shift g.pool)

/-- Detuning by the calibrated moment gives just the exponent
of the Legendre transform plus the slot offset. -/
theorem compensation
    (k : Ticket i.menu 24) (c : Clear i x.h)
    {r} (lit : i.roll.Lit x.h (atPoint x r)) (t) :
    x.p.reel.chord k t (axis r) +
        i.roll.chirp x.h * LLine i x.h x.l (Tape.v i.roll x.h t) =
      shiftAt x k r + expn x.h x.l (slopeAt x r) (Tape.v i.roll x.h t) := by
  have not_solo : ¬ solo k.pool := by simp [k.full]
  rw [Reel.chord, ite_eq_right not_solo]
  change contract ((wing i x.h).w 0 (x.a (axis r)))
    (i.roll.chirp x.h • ((1 : K) • i.roll.P x.h - Tape.v i.roll x.h t • i.roll.Q x.h)
       + (1 : K) • i.roll.shift k.pool) + _ = _
  rw [axis_point, one_smul, one_smul, contract_add, contract_smul, sub_eq_add_neg,
    contract_add, ← neg_smul, contract_smul, c.p lit, c.q lit]
  dsimp only [expn, Synth.phase, shiftAt, slopeAt, atPoint]
  ring

omit [Request] [Design] [Forecast] [Flute] in
theorem combine {a b c d : K} (h : a + b = c + d) (x y z : KC) :
    KC.phase a * (x * (KC.phase b * (y * z))) =
    KC.phase c * (y * (x * (KC.phase d * z))) := by
  rw [mul_left_comm x, ← mul_assoc, ← KC.phase_add, h, KC.phase_add]
  ac_rfl

theorem etched_axis [Camera] [Pen.Press] [Heads]
    {e : Synth.Recipe} (w : Writer x.h e)
    {f} (j : J x.σ x.l = ink i x.h (finish x.h e) x.l f)
    {r} (lit : i.roll.Lit x.h (atPoint x r)) (ht : Tint x (axis r))
    (k : Ticket i.menu 24) :
    billing x k J (axis r) =
      KC.phase (shiftAt x k r) * ((mass x.h)⁻¹ *
        ∫ᶻ t in -Tape.rad i.roll..Tape.rad i.roll,
          let v := Tape.v i.roll x.h t
          (Tape.weight i.roll x.h i.post t 0 : KC)^24 *
            (KC.phase (expn x.h x.l (slopeAt x r) v) * stamp i x.h e x.l f v)) := by
  rw [bill_axis x k J ht, ← integralZ_const_mul_c, ← integralZ_const_mul_c]
  apply congrArg
  funext t
  rw [j]
  exact combine (compensation x k w.clear lit t) _ _ _

theorem etch [Camera] [Pen.Press] [Heads] [CameraLaw]
    [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory] [SynthTheory] [IntegrationTheory]
    (hi : i.Credible) : ∃ e, Etches i h e := by
  obtain ⟨e, w⟩ := write h hi.receipt.well.register (clear h hi)
  refine ⟨finish h e, (fun l {_} hf => w.ink_price l hf), ?_⟩
  intro x hx f hf J j r hr ht k
  subst h
  have lit := x.lit hr
  rw [axis_point] at lit
  rw [etched_axis x J w j lit ht k]
  change Price (target i) (_ - KC.phase (shiftAt x k r) * f (slopeAt x r))
  rw [← mul_sub]
  exact ((Price.phase _).mul (w.average _ (w.clear.slope lit) hf)).mono (zero_add _).ge

/-! ## Each ticket occupies one side of a potential pairing -/

abbrev band := g.band i.roll x.s

section
variable (Y : K → Mount.Track n)

abbrev lane := x.p.strip i.post g J Y

theorem single (t) (j) {z} (ht : Tint x z) :
    ((lane x g J Y).line t).input j z =
      Pi.single (g.word j) (dry x g J t j (x.a z).1) := by
  change x.p.input i.post g J t j z = _
  unfold Mount.input
  rw [color x g J ht]
  funext k
  rw [Pi.smul_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
  split
  · exact mul_one _
  · exact mul_zero _

theorem meanPay (z) :
    Stress.meanPay g.word (lane x g J Y) z = billing x g J z := by
  unfold Stress.meanPay
  apply congrArg (lane x g J Y).avg
  funext t
  unfold Stress.pay
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun _ _ => Mount.input_apply ..

end

variable {x} {g} {J} {Y : K → Mount.Track n}
  {A : Set K4} {q : ℝ}

namespace Stage

variable (a : Stage x A q)
include a

theorem aperture : Stress.Aperture x.s A :=
  ⟨{ a.quiet with nom := fun {_} h => (a.quiet.nom h).mono a.reserve }, a.stable⟩

theorem flat : Stress.Flat A (lane x g J Y) := by
  intro t _ j z hz
  change difZ (((lane x g J Y).line t).input j) z (Pi.single 3 1) = 0
  rw [← difZ_line]
  let c := dry x g J t j (x.a z).1
  rw [difZ_congr (g := fun _ => (Pi.single (g.word j) c : Fin 2 → KC)), difZ_const]
  refine Filter.eventually_of_mem (disc_mem_nhdsZ x.s.p) (fun u hu => ?_)
  have mem : z + u • Pi.single 3 1 ∈ A := by
    apply a.stable hz
    intro k
    change High _ ((z + u • Pi.single 3 1 : K4) k - z k)
    rw [Pi.add_apply, Pi.smul_apply, Pi.single_apply, add_sub_cancel_left]
    split
    · subst k
      rw [smul_eq_mul, mul_one]
      simpa [Solo.rate] using (show High _ (u - 0) from hu)
    · rw [smul_zero]; exact .zero
  have eq : (x.a (z + u • Pi.single 3 1)).1 = (x.a z).1 := by
    funext k
    rw [Shot.a, View.warp_fst, View.warp_fst, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (show k.castSucc ≠ 3 from Fin.castSucc_ne_last k), smul_zero, add_zero]
  dsimp only [c]
  rw [single _ _ _ _ _ _ (a.tint mem), eq]

variable [Camera] [Pen.Press] [Heads] [CameraLaw] [ArcTheory] [ElemTheory] [Solo.Theory]

theorem side (proj : x.p.Projected i.post g J Y) :
    Stress.Side x.s (band x g) g.word A (lane x g J Y) where
  rich := x.room.rich x.ready proj
  flat := a.flat
  single := by
    intro t _ j
    refine ⟨dry x g J t j x.l, fun r hr => ?_⟩
    rw [single _ _ _ _ _ _ (a.tint hr), axis_point]

theorem clean (proj : x.p.Projected i.post g J Y) :
    Clean x A q (energy x g J Y) :=
  let s := a.side proj
  let b := Solo.Theory.lane s.rich.good
  ⟨b.mean.width, fun _ hz => b.div a.quiet s.flat hz⟩

end Stage

/-! ## Two-leg payment -/

section

variable [IntegrationTheory]

theorem solo_low (reg : i.roll.Register i.y.f) :
    Low (fee i) (-2 * (Tape.pairMass i.roll h i.post : KC)) := by
  simpa only [zero_add] using low_two.neg.mul (pair_low h reg).ofK

variable [Camera] [Pen.Press] [Heads] {a : KC}

theorem solo_price (hi : i.Credible) (ha : Price 0 a) :
    Price (-(fee i)) (soloInk i h a) := by
  simpa only [zero_sub] using! ha.div (solo_low h hi.receipt.well.register)

theorem solo_bill {r} (ht : Tint x (axis r)) (d)
    (j : ∀ v, J x.σ x.l v = soloInk i x.h a) :
    -2 * billing x (.pair d) J (axis r) = a := by
  have p (t) : x.p.reel.chord (.pair d) t (axis r) = 0 := rfl
  rw [bill_axis x (.pair d) _ ht]
  simp_rw [j, p, KC.phase_zero, one_mul, ← KC.ofK_pow, ← KC.smul_def]
  rw [integralZ_smul_const, KC.smul_def, ← mul_assoc]
  exact mul_div_cancel₀ a (solo_low x.h x.well.register).ne_zero

end

omit [Request] [Design] [Forecast] [Flute] in
theorem cast_iso (d k) : ((Pen.Print.iso d k : K) : KC) = Pen.Print.iso d k := by
  simp only [Pen.Print.iso]
  split <;> (try split_ifs) <;> simp

section

variable [Camera] [Pen.Press] [Heads] [CameraLaw] [ArcTheory] [ElemTheory]
  [Solo.Theory] [StressTheory] [IntegrationTheory]

theorem sings {d T a} (s : Stage x A q) (run : Run x (.pair d) J T)
    (j : ∀ v, J x.σ x.l v = soloInk i x.h a) :
    Sings x A q (Pen.Print.iso d) a T := by
  obtain ⟨Y, proj, rfl⟩ := run
  have side := s.side proj
  have iso : Stress.Iso x.s (band x (.pair d)) (Pen.Print.iso d)
      (lane x (.pair d) J Y) := by
    refine ⟨side.rich.good, ?_, ?_⟩
    · intro l; funext k
      change (i.roll.vel _ _ k : KC) = _
      rw [x.well.ink.printed.vel]
      exact cast_iso d k
    · change (((1 : K) * i.roll.ref _ _ : K) : KC)^2 = 1
      rw [x.well.ink.printed.ref, one_mul]
      change ((1 : K) : KC)^2 = 1
      rw [KC.ofK_one, one_pow]
  have pos : 0 < i.y.f := x.well.register.pos
  have fee_le : x.s.N - bill i.y ≤ x.s.N - 10^80 * x.s.p := by
    apply sub_le_sub_left
    change 10^80 * (i.y.f * (db i.menu * c 9)) ≤ _
    eprice [pos]
  refine ⟨s.clean proj, ?_, ?_, ?_⟩
  · intro r hr
    have stress := StressTheory.iso iso (s.quiet.sub hr) (s.quiet.taper hr) (by
      intro t ht l
      obtain ⟨b, e⟩ := side.single t ht l
      rw [e _ hr]
      exact Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide) _)
    have m : Stress.meanPay 0 (lane x (.pair d) J Y) (axis r) =
        billing x (.pair d) J (axis r) := meanPay ..
    rw [m, solo_bill (s.tint hr) d j] at stress
    exact stress.mono (by
      change 100 * gain i.y ≤ (i.y.f * (db i.menu * c 11)) / 4
      eprice [pos])
  · exact fun hr => (StressTheory.hold iso s.aperture side.flat hr).1.mono fee_le
  · exact fun hr => (StressTheory.hold iso s.aperture side.flat hr).2.mono fee_le

end

/-! ## Read the moment carried by a full ticket

The differentiated stress will use not just the scalar payout but
also the moment weighted payout. Reduce this already per side, working
modulo the common chirp direction $Q$ (scalar times identity).
-/

section
variable (x) (k : Ticket i.menu 24) (Z : K → Mount.Track 24)

abbrev center : Mat := KC.cmat (i.roll.money x.h k.pool 1 0)

/-- Screen sum agrees with the matrix moment of the dictionary. -/
theorem screen (s : Pen.Weights K) :
    Stress.screen (band x k) (fun j => (s j : KC)) =
      KC.cmat (Pen.momentL (i.roll.vel k.pool) s) := by
  ext a b : 1
  rw [Stress.screen, Matrix.sum_apply]
  change _ = ((∑ j, s j * (i.roll.vel k.pool j a * i.roll.vel k.pool j b) : K) : KC)
  rw [KC.ofK_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (s j : KC) * ((i.roll.vel k.pool (k.vert j) a : KC) *
    (i.roll.vel k.pool (k.vert j) b : KC)) = _
  rw [k.vert_full, KC.ofK_mul, KC.ofK_mul]

variable [Camera] [Pen.Press] [Heads]

theorem conserve :
    Stress.screen (band x k) (band x k).refHz = 0 := by
  have ref : (band x k).refHz = fun j => (i.roll.ref k.pool j : KC) := by
    funext j
    change k.refHz i.roll j = _
    rw [Ticket.refHz, k.vert_full, k.sign_full, one_mul]
  rw [ref, screen, (x.well.ink.balance k.pool k.full).matrix, KC.cmat_zero]

theorem moment (t) :
    Stress.moment x.s (band x k) ((lane x k J Z).line t) =
      KC.cmat (i.roll.money x.h k.pool 1 (x.p.reel.code t)) := by
  have eq : ((lane x k J Z).line t).hz = fun j =>
      (i.roll.weight x.h k.pool j 1 (x.p.reel.code t) : KC) := by
    funext j
    change x.p.reel.hz k t j = _
    rw [Reel.hz, k.sign_full, one_mul, k.vert_full]
    rfl
  have n : (i.roll.hard x.h : KC) = x.s.n := rfl
  rw [Stress.moment, eq, screen, (x.well.ink.detuned k.pool k.full _ _ _).matrix,
    KC.cmat_smul, KC.ofK_inv, n, smul_inv_smul₀ x.good.n.ne_zero]

theorem spread (u) :
    ∃ z : KC, KC.cmat (i.roll.money x.h k.pool 1 u) = center x k + z • (1 : Mat) := by
  let z := -(i.roll.chirp x.h * (i.roll.plot x.h u * (1000 * i.roll.dur x.h)⁻¹))
  have m : i.roll.money x.h k.pool 1 u = i.roll.money x.h k.pool 1 0 + z • 1 := by
    have zero : i.roll.plot x.h 0 = 0 := zero_div _
    unfold Roll.money
    rw [zero, zero_smul, sub_zero, smul_sub, x.well.Q, calibrateQ,
      smul_smul (i.roll.plot x.h u), smul_smul _ (_ * _)]
    rw [sub_add_eq_add_sub]
    dsimp only [z]
    rw [neg_smul, sub_eq_add_neg]
  exact ⟨z, by rw [m, KC.cmat_add, KC.cmat_smul, KC.cmat_one]⟩

theorem center_price :
    Price (-x.s.p) (center x k) := by
  have le : toll i.y.f x.h ≤ x.s.p := by
    rarith [x.scale.tune, x.scale.sign]
  have p : Price 0 (i.roll.plot x.h 0) := by rw [Roll.plot, zero_div]; exact .zero
  exact ((x.well.ink.money x.h k.pool _ _ .one p).cmat).mono (neg_le_neg le)

/-- The identity component is not estimated here. -/
theorem mean_moment (u) :
    ∃ z : KC, Stress.meanMoment x.s (band x k) k.word (lane x k J Z) u =
      billing x k J u • center x k + z • (1 : Mat) := by
  choose a ha using spread x k
  let L := lane x k J Z
  refine ⟨L.avg (fun t => Stress.pay k.word (L.line t) u * a (x.p.reel.code t)), ?_⟩
  rw [← meanPay x k J Z]
  unfold Stress.meanMoment Stress.meanPay Solo.Lane.avg
  simp only [fun t => (moment (J := J) x k Z t).trans (ha _), smul_add, smul_smul]
  rw [integralZ_add, integralZ_csmul_const, integralZ_csmul_const]

end

/-! ## All offsets and words have a common band

This isn't just equality of velocities and reference frequencies.
For example we check that the gauge matches even for a
silent hard knot: the decision about taking the exceptional branch
is identical. (Gauge here is the virtual-channel choice.)
-/

section

omit [Flute] in
theorem sameExc {m : Menu} (d d' : Fin 4) (w w' : Pol) (I) :
    ((Ticket.turn (m := m) d w).hard I 0).exc =
    ((Ticket.turn (m := m) d' w').hard I 0).exc := by
  simp only [Ticket.hard, Ticket.knot_full]
  by_cases h : (Label.ofCounts (Ticket.bit I) : Label K) = 0
  · rw [h, Hard.strike_zero, Hard.strike_zero]
  · unfold Hard.exc
    rw [Hard.pool_strike _ _ h, Hard.pool_strike _ _ h]
    rfl

variable (x)

abbrev common := band x (.turn 0 0)

variable [Pen.Press]

abbrev family := Pen.Press.family false

abbrev velocity (i : Issue) := family.velocities (Pen.Print.yaw i.roll.yaw 0)

abbrev weights := family.weights (0 : K)

variable [Camera] [Heads]

include x in
theorem turn_v (d w) :
    (Ticket.turn d w).v i.roll = fun j k => (velocity i j k : KC) := by
  funext j k
  rw [Ticket.v, x.well.ink.printed.vel]
  rfl

include x in
theorem turn_w (d w) :
    (Ticket.turn d w).refHz i.roll = fun j => (weights j : KC) := by
  funext j
  rw [Ticket.refHz, x.well.ink.printed.ref, Ticket.sign_full, one_mul]
  rfl

theorem same (d w) : band x (.turn d w) = common x := by
  unfold common band Ticket.band Ticket.total
  simp only [turn_v x, turn_w x, sameExc d 0 w 0]

end

/-! ## Linearity -/

section
open scoped ZoomCalc.ZMove
variable [ArcTheory] {T U : MF}

theorem Clean.sub (s : Stage x A q)
    (t : Clean x A q T) (u : Clean x A q U) :
    Clean x A q (T - U) := by
  refine ⟨fun _ hz => (t.1 hz).sub (u.1 hz), fun z hz => ?_⟩
  have dm (k a b) : EE.Spot.dm (T - U) z k a b =
      EE.Spot.dm T z k a b - EE.Spot.dm U z k a b :=
    (((t.1.atZ (s.quiet.sub hz)).apply a).apply b).difZ_sub
      (((u.1.atZ (s.quiet.sub hz)).apply a).apply b) _
  have eq : EE.Spot.divDen x.s.bg (T - U) z =
      EE.Spot.divDen x.s.bg T z - EE.Spot.divDen x.s.bg U z := by
    funext j
    simp only [EE.Spot.divDen, EE.divDen, Pi.sub_apply, dm,
      Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_add_sub_comm ..
  rw [eq]
  exact (t.2 z hz).sub (u.2 z hz)

omit [Request] [Design] [Forecast] [Flute] [ArcTheory] in
theorem metric_arc {F : K → Mat} (f : Arc F) :
    Arc (fun t => SW.Rosen.metric (F t)) := by
  unfold SW.Rosen.metric SW.Rosen.vec
  zmove [f]

theorem Clean.hol (t : Clean x A q T) {r} (hr : axis r ∈ x.s.D) :
    HolAt (fun u => Stress.stress x.s T (axis u)) r := by
  have m : HolAt x.s.m (axis r) :=
    Solo.Width.atZ (fun _ hz _ arc path => metric_arc (x.good.Γ.width hz arc path)) hr
  exact ((m.mul (t.1.atZ hr)).mul m).comp (show HolAt axis r from ⟨0, Solo.hol_put 0⟩)

theorem Says.sub {M N} (s : Stage x A q)
    (t : Says x A q M T) (u : Says x A q N U) :
    Says x A q (M - N) (T - U) := by
  have divide z : Stress.stress x.s (T - U) z =
      Stress.stress x.s T z - Stress.stress x.s U z := by
    simp only [Stress.stress, Pi.sub_apply, mul_sub, sub_mul]
  refine ⟨t.clean.sub s u.clean, ?_, ?_, ?_⟩
  · intro r hr; rw [divide]; exact (t.stress hr).sub (u.stress hr)
  · intro r hr
    rw [Stress.trace, Pi.sub_apply, EE.pair_sub]
    exact (t.trace hr).sub (u.trace hr)
  · intro r hr
    obtain ⟨v, hv⟩ := t.turn hr
    obtain ⟨w, hw⟩ := u.turn hr
    refine ⟨v - w, ?_⟩
    have mem := s.quiet.sub hr
    have eq : Stress.turn x.s (T - U) r =
        Stress.turn x.s T r - Stress.turn x.s U r := by
      ext a b : 1
      simp only [Stress.turn, Matrix.of_apply, divide, Matrix.sub_apply]
      exact (((t.clean.hol mem).apply _).apply _).difZ_sub
        (((u.clean.hol mem).apply _).apply _) _
    rw [eq, Pi.sub_apply, sub_smul, sub_sub_sub_comm _ _ (M r), sub_sub_sub_comm]
    exact hv.sub hw

theorem Says.sum {ι : Type} [Fintype ι] [Nonempty ι]
    (s : Stage x A q) {M : ι → K → Mat} {F : ι → MF}
    (h : ∀ j, Says x A q (M j) (F j)) :
    Says x A q (∑ j, M j) (∑ j, F j) := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  have zero : Says x A q 0 0 := by simpa using Says.sub s (h j) (h j)
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using zero
  | insert k _ ne ih =>
    rw [Finset.sum_insert ne, Finset.sum_insert ne]
    simpa only [zero_sub, sub_neg_eq_add] using Says.sub s (h k) (Says.sub s zero ih)

end

theorem Says.change {M N T} (t : Says x A q M T)
    (close : ∀ r, axis r ∈ A → Price (100 * gain i.y) (M r - N r)) :
    Says x A q N T := by
  refine ⟨t.clean, t.stress, t.trace, ?_⟩
  intro r hr
  obtain ⟨z, hz⟩ := t.turn hr
  refine ⟨z, ?_⟩
  rw [← sub_add_sub_cancel _ (M r) (N r), add_sub_right_comm]
  exact hz.add (close r hr)

/-! ## Bilateral payout

`Book` is a run meeting the payout test against a candidate scalar
function on the axis. Use two books with the *same* candidate `f`.
The candidate need not already have any duality property here.
-/

variable (x)

structure Book (A : Set K4) (q : ℝ) (d : Fin 4) (w : Pol)
    (f : K → KC) (L : Solo.Lane (Fin 24)) : Prop where
  clean : Clean x A q (L.mean x.s)
  side : Stress.Side x.s (common x) w A L
  meanPay {r} : axis r ∈ A →
    Price x.s.h (Stress.meanPay w L (axis r) - f r)
  moment {r} : axis r ∈ A → ∃ z : KC,
    Price (x.s.h + -x.s.p) (Stress.meanMoment x.s (common x) w L (axis r) -
      f r • center x (.turn d w) - z • (1 : Mat))

abbrev coeff (w) (r) := Stress.kappa x.s (common x) w (axis r)

def targetPair (d e : Fin 4) (w : Pol) (f : K → KC) (r) :=
  coeff x w r • f r • (center x (.turn d w) - center x (.turn e w))

variable {x}

section
variable [Camera] [Pen.Press] [Heads]
variable {d e : Fin 4} {w : Pol} {f : K → KC}

theorem book [CameraLaw] [ArcTheory] [ElemTheory] [Solo.Theory]
    {T} (s : Stage x A q) (run : Run x (.turn d w) J T)
    (paid : ∀ r, axis r ∈ A →
      Price x.s.h (billing x (.turn d w) J (axis r) - f r)) :
    ∃ L, Book x A q d w f L ∧ T = L.mean x.s := by
  let k : Ticket i.menu 24 := .turn d w
  obtain ⟨Y, proj, rfl⟩ := run
  refine ⟨lane x k J Y, ⟨s.clean proj, ?_, ?_, ?_⟩, rfl⟩
  · rw [← same x d w]
    exact s.side proj
  · intro r hr
    have eq : Stress.meanPay w (lane x k J Y) (axis r) = billing x k J (axis r) :=
      meanPay ..
    rw [eq]
    exact paid r hr
  · intro r hr
    rw [← same x d w]
    obtain ⟨z, eq⟩ := mean_moment (J := J) x k Y (axis r)
    refine ⟨z, ?_⟩
    change Stress.meanMoment _ _ w _ _ = _ at eq
    rw [eq, sub_right_comm, add_sub_cancel_right, ← sub_smul]
    exact (paid r hr).smul (center_price x k)

theorem pair [ArcTheory] [StressTheory]
    {L R} (s : Stage x A q) (l : Book x A q d w f L) (r : Book x A q e w f R)
    (cheap : ∀ v, axis v ∈ A → Price (-x.s.p) (coeff x w v)) :
    Says x A q (targetPair x d e w f) (L.mean x.s - R.mean x.s) := by
  have t := x.good.tariff
  have p : 0 < x.s.p := by rarith [t.g_pos, t.gp]
  have h : Stress.Pairing x.s (common x) w A L R (x.s.w / 10) :=
    { size := Fintype.card_fin _
      conserve := conserve x _
      aperture := s.aperture
      chord := fun _ hr => s.chord hr
      left := l.side
      right := r.side
      large := by rarith [p, t.pw]
      small := le_rfl
      pay := by
        intro v hv
        have h := (l.meanPay hv).sub (r.meanPay hv)
        rw [sub_sub_sub_cancel_right] at h
        exact h.mono (by rarith [p, t.pw, t.wh]) }
  have pos : 0 < i.y.f := x.well.register.pos
  have width : x.s.w = i.y.f * (db i.menu * c 10.5) := rfl
  have gain_le : 100 * gain i.y ≤ x.s.w / 10 / 2 := by rw [width]; eprice [pos]
  have bill_le : 100 * bill i.y ≤ x.s.w / 10 / 2 := by rw [width]; eprice [pos]
  refine ⟨l.clean.sub s r.clean, ?_, ?_, ?_⟩
  · exact fun hv => (StressTheory.transaction h hv).stress.mono
      (add_le_add (le_refl _) bill_le)
  · exact fun hv => (StressTheory.transaction h hv).trace.mono gain_le
  · intro v hv
    obtain ⟨z, hz⟩ := l.moment hv
    obtain ⟨y, hy⟩ := r.moment hv
    have err := hz.sub hy
    rw [sub_sub_sub_comm, sub_sub_sub_comm _ (f v • _), ← smul_sub, ← sub_smul] at err
    have e2 := (cheap v hv).smul err
    rw [smul_sub, smul_sub, smul_smul _ (z - y)] at e2
    have full := (StressTheory.transaction h hv).turn.add (e2.mono (by rarith [p, t.pw, t.wh]))
    rw [← add_sub_assoc, sub_add_sub_cancel] at full
    exact ⟨_, full.mono gain_le⟩

end

/-! ## Resolve the offsets -/

def basis (d : Axis) : Mat := Pen.Print.offset 1 d.succ

section

omit [Request] [Design] [Forecast] [Flute]

theorem resolve {M : Mat} (h : M.IsSymm) : ∑ d, slot d M • basis d = M := by
  have eq : M 1 0 = M 0 1 := h.apply 0 1
  ext i j : 1
  rw [Matrix.sum_apply, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [slot, basis, Pen.Print.offset, eq]

theorem offset_zero (v : K) : Pen.Print.offset v 0 = 0 := by
  ext i j
  simp only [Pen.Print.offset, Matrix.of_apply, Matrix.zero_apply]
  split_ifs <;> simp_all

theorem offset_cast (v : K) (d : Axis) :
    KC.cmat (Pen.Print.offset v d.succ) = (v : KC) • basis d := by
  ext i j : 1
  change ((Pen.Print.offset v d.succ i j : K) : KC) = (v : KC) * basis d i j
  simp only [basis, Pen.Print.offset, Matrix.of_apply]
  rw [apply_ite KC.ofK]
  simp

-- Scalar normalization cancellation.

theorem normalize {a b : KC} (ha : a ≠ 0) (hb : b ≠ 0) (r d s : KC) :
    (KC.I / 2 * a * r) * ((2 / KC.I * a⁻¹ / b * d * s) * b) =
      (r * d) * s := by
  field_simp [KC.I_ne_zero]

end

variable (x)

abbrev row (r) := Gen.row (x.s.Γ (axis r)) (x.s.G (axis r))
  (x.s.pol (axis r)) (common x).v (common x).refHz Finset.univ

variable [Pen.Press]

abbrev col (r) (w) := (dual i x.h (atPoint x r) w : KC)

/-- Remaining dictionary test. -/
structure Dual (r) : Prop where
  price (w) : Price 0 (row x r w)
  action : Price (100 * gain i.y) ((∑ w, row x r w * col x r w) - 1)

abbrev payout (d : Axis) (w) (M : K → Mat) (r) :=
  pay x (d, w, true) (M r) r

abbrev goal (d : Axis) (w) (M) :=
  targetPair x d.succ 0 w (payout x d w M)

variable [Camera] [Heads]

theorem center_diff (d : Axis) (w) :
    center x (.turn d.succ w) - center x (.turn 0 w) = (i.roll.offset : KC) • basis d := by
  have shift (s : Fin 4) : i.roll.shift (Ticket.turn s w).pool = Pen.Print.offset i.roll.offset s :=
    x.well.ink.printed.shift _
  unfold center Roll.money
  simp only [one_smul, shift, offset_zero, add_zero]
  rw [KC.cmat_add, add_sub_cancel_left, offset_cast]

theorem goal_eq (d : Axis) (w M) {r} (hr : axis r ∈ x.s.D) :
    goal x d w M r = (row x r w * col x r w) • slot d (M r) • basis d := by
  have a := pow_ne_zero 22 (x.good.ready hr).amp_ne
  have b : (i.roll.offset : KC) ≠ 0 := by
    rw [x.well.register.offset]
    exact (ExactPrice.mon _).ofK.ne_zero
  unfold goal targetPair
  rw [center_diff, smul_smul (payout ..), smul_smul (coeff ..), smul_smul]
  exact congrArg (· • basis d) (normalize a b (row x r w) (col x r w) _)

theorem goal_sum (M : K → Mat) {r} (hr : axis r ∈ x.s.D) (h : Dual x r)
    (sym : (M r).IsSymm) (p : Price 0 (M r)) :
    Price (100 * gain i.y) ((∑ d, ∑ w, goal x d w M) r - M r) := by
  rw [Finset.sum_comm]
  simp only [Finset.sum_apply, fun d w => goal_eq x d w M hr]
  simp_rw [← Finset.smul_sum, resolve sym]
  rw [← Finset.sum_smul]
  simpa only [add_zero, sub_smul, one_smul] using h.action.smul p

omit [Camera] [Heads] in
theorem cheap {r} (hr : axis r ∈ x.s.D) (h : Dual x r) (w) :
    Price (-x.s.p) (coeff x w r) := by
  exact (((Price.I.div low_two).mul ((x.good.amp.price hr).pow 22)).mul (h.price w)).mono
    (by rw [Nat.cast_ofNat]; rarith [x.good.tariff.g_pos, x.good.tariff.gp])

theorem speak_of_dual [CameraLaw] [ArcTheory] [ElemTheory]
    [Solo.Theory] [StressTheory]
    (dual : ∀ r, axis r ∈ x.s.D → Dual x r)
    {M t} (s : Stage x A q) (a : Shows x A M t) :
    Says x A q M (net t) := by
  have pairs (d : Axis) (w) :
      Says x A q (goal x d w M) (t (d, w, true) - t (d, w, false)) := by
    obtain ⟨_, runL, payL⟩ := a.run (d, w, true)
    obtain ⟨_, runR, payR⟩ := a.run (d, w, false)
    obtain ⟨_, L, eqL⟩ := book (d := d.succ) (w := w) (f := payout x d w M) s runL payL
    obtain ⟨_, R, eqR⟩ := book (d := 0) (w := w) (f := payout x d w M) s runR payR
    rw [eqL, eqR]
    exact pair s L R (fun r hr =>
      cheap x (s.quiet.sub hr) (dual _ (s.quiet.sub hr)) w)
  have eq : net t = ∑ d : Axis, ∑ w, (t (d, w, true) - t (d, w, false)) := by
    simp [net, Fintype.sum_prod_type, sign, sub_eq_add_neg]
  rw [eq]
  exact (Says.sum s (fun d => Says.sum s (pairs d))).change (fun r hr =>
    goal_sum x M (s.quiet.sub hr) (dual r (s.quiet.sub hr)) (a.symm hr) (a.price hr))

/-! ## Polarization dictionary

At one lit axis point. Apply the physical dictionary on the *real*
velocity frame. Its contraction against the dual gives the scalar $1$
to yaw precision. Then transport the
amplitude row to the complex phase field used for the pair readings.
-/

abbrev gamma (r) := x.screen.perch.lower (atPoint x r)
abbrev upper (r) := i.roll.gInv x.h (atPoint x r)
abbrev frame (r) := (wing i x.h).pol 0 (atPoint x r)

abbrev realRow (r) := Gen.row (gamma x r) (upper x r) (frame x r)
  (velocity i) weights Finset.univ

abbrev yaw (i : Issue) := i.y.f * (db i.menu * c 7)

include x in
theorem near : Synth.Near (yaw i) family.u family.wt 0 ![1, 0] (velocity i) weights where
  velocity j := by
    have price : Price (yaw i) i.roll.yaw := by rw [x.well.register.yaw]; exact .mon _
    intro k
    fin_cases k <;>
      simp [velocity, Pen.Family.velocities, Matrix.mulVec, dotProduct,
        Pen.Family.velocity, Pen.Print.yaw, Fin.sum_univ_two]
    · change Price _ (K.real _ - _)
      rw [sub_self]
      exact .zero
    · simpa only [add_zero] using! price.mul (.real _)
  weight j := by
    rw [weights, Pen.Family.weights, zero_mul, add_zero]
    change Price _ (K.real _ - _)
    rw [sub_self]
    exact .zero

theorem row_cast [Tree.Theory] (r w) :
    (realRow x r w : KC) = row x r w := by
  have g : (gamma x r).map (algebraMap K KC) = x.s.Γ (axis r) := by
    rw [gamma, ← axis_point]
    rfl
  have f : (frame x r).map (algebraMap K KC) = x.s.pol (axis r) := by
    rw [frame, ← axis_point]
    rfl
  have u : (upper x r).map (algebraMap K KC) = x.s.G (axis r) := by
    rw [upper, ← axis_point]
    exact (x.matrix _).symm
  have v : (common x).v = fun j k => (velocity i j k : KC) := turn_v x _ _
  have s : (common x).refHz = fun j => (weights j : KC) := turn_w x _ _
  change algebraMap K KC (realRow x r w) = _
  rw [realRow, Gen.Functor.map_row, g, u, f, row, v, s]
  rfl

theorem dictionary [Pen.Press.Rank] [SynthTheory] [Tree.Theory]
    [CameraLaw] [ArcTheory] [ElemTheory]
    (r) (hr : axis r ∈ x.s.D) : Dual x r := by
  have lum : Lustre (gamma x r) (upper x r) (frame x r) := by
    rw [gamma, upper, frame, ← axis_point]
    exact x.bright.lustre hr
  have pos : 0 < i.y.f := x.well.register.pos
  have pd : Price 0 (![1, 0] : Fin 2 → K) := by
    intro j
    fin_cases j
    · exact Price.one (A := K)
    · exact Price.zero (A := K)
  have py : 0 < yaw i := by eprice [pos]
  have lens := lum.lens pd (show Low 0 (1 : K) from ExactPrice.one.low) py Price.zero
  have act := SynthTheory.action (by simp) Pen.Press.Rank.physical lens
  have t : Synth.Dual 0 (yaw i) (dual i x.h (atPoint x r)) (realRow x r) := by
    rw [mul_zero] at act
    exact act.dual (near x)
  constructor
  · intro w
    rw [← row_cast]
    simpa only [neg_zero] using (t.price_row w).ofK
  · have h := t.price_error.ofK
    simp only [sub_zero, KC.ofK_sub, KC.ofK_sum, KC.ofK_mul, row_cast, KC.ofK_one] at h
    exact h.mono (by eprice [pos])

end

public theorem makeTheory
    [Request] [Design] [Forecast] [Flute] [Pen.Press] [Camera] [Heads]
    [CameraLaw] [Pen.Press.Rank]
    [TransferTheory] [FilterTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [Tree.Theory] [Solo.Theory] [SynthTheory] [StressTheory] :
    Theory where
  etch h := etch h
  solo_price h := solo_price h
  sings _ _ _ _ _ _ := sings
  speaks y := speak_of_dual y (dictionary y)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Keyway.Txn.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Txn
