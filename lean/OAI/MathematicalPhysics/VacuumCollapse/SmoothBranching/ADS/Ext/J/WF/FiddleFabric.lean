module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWFHarpStrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Fabric for the paired sectors

Here is our envelope calculus on chamber strips, for interactions
with two costly leaves (ADS janchor: Angular rates of balanced products).

We make sheets ("fabric") on which even in the turn the oscillation
is understood up to an envelope of radial resolution strictly cheaper
than the high frequency. On the same sheet the *angular* resolution is
always exceedingly cheap. Their support is tied to a single constituent
family, the inner one.

Twist, regularity and cheap envelope are the invariant properties.
We show how they give oscillator parametrices: by the symbol calculus
for the bright case, by short primitives for radial beating.
We work here on pure strips.

* `Fabric`: allowed support and demodulated bandwidth.
* `Loom`: the setting for fabric.
* `Fabric.action`: stability under the oscillator.
* `Fabric.price_action`: in the top frequency regime the action
  agrees with symbol multiplication up to strict gain.
* `Bright.inverse`: parametrix on an elliptic sheet.
* `Drum.inverse`: parametrix for radial beating, with low-width corrector.
* `Drum.primitive`: similar short solution for a radial primitive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc

variable [Zoom]

/-! ## Some two-width calculus -/

namespace Width2

variable {w r p : ℝ}

section Generic
variable {A : Type} [Arcs A]

variable {f g : K × K → A} {R : Type}

theorem atZ (h : Width2 r w f) (v) : HolAt f v :=
  (h v).atZ (.prod (.disc ..) (.disc ..))

theorem const (a : A) : Width2 r w (fun _ => a) :=
  fun _ => Hol.const a

theorem mono {r' w'} (h : Width2 r w f) (hr : r ≤ r') (hw : w ≤ w') : Width2 r' w' f :=
  fun v => (h v).mono (fun _ hu => ⟨disc_anti hr hu.1, disc_anti hw hu.2⟩)

theorem of_uniform [Reps A R] (h : UniformZ w f) : Width2 w w f :=
  fun v => disc_prod w v ▸ h.hol v

theorem vertical (h : Width2 r w f) (x t) :
    Hol (fun s => f (x, s)) (disc w t) :=
  (h (x, t)).comp (.pair (.const x) .id) (fun _ hs => ⟨mem_disc_self, hs⟩)

theorem horizontal (h : Width2 r w f) (x t) :
    Hol (fun y => f (y, t)) (disc r x) :=
  (h (x, t)).comp (.pair .id (.const t)) (fun _ hy => ⟨hy, mem_disc_self⟩)

theorem mul [Ring A] [Module K A] [Prices A] [Cart A] [IsScalarTower K A A]
    [SMulCommClass K A A] (h : Width2 r w f) (h' : Width2 r w g) :
    Width2 r w (fun v => f v * g v) :=
  fun _ => (h _).mul (h' _)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem add (h : Width2 r w f) (h' : Width2 r w g) :
    Width2 r w (fun v => f v + g v) :=
  fun _ => (h _).add (h' _)

theorem neg (h : Width2 r w f) :
    Width2 r w (fun v => -f v) :=
  fun _ => (h _).neg

theorem sub (h : Width2 r w f) (h' : Width2 r w g) :
    Width2 r w (fun v => f v - g v) :=
  fun _ => (h _).sub (h' _)

theorem smul {a : K × K → K} (ha : Width2 r w a) (h : Width2 r w f) :
    Width2 r w (fun v => a v • f v) :=
  fun _ => (ha _).smul (h _)

variable [ArcTheory]

theorem dif (h : Width2 r w f) (d : K × K) :
    Width2 r w (fun v => difZ f v d) :=
  fun _ => (h _).hol_difZ_const (.prod (.disc ..) (.disc ..)) _

theorem price_X (h : Width2 r w f) (p0 : Price p f) :
    Price (p - r) (dX f) := by
  intro v
  apply (h v).price_difZ_scaled (fun y _ => p0.apply y) (q := -r)
  intro t ht
  rw [neg_neg]
  refine ⟨mapsTo_line_disc _ ?_ ht, mapsTo_line_disc _ ?_ ht⟩ <;> simp [Price.mon]

theorem price_S (h : Width2 r w f) (p0 : Price p f) :
    Price (p - w) (dS f) := by
  intro v
  apply (h v).price_difZ_scaled (fun y _ => p0.apply y) (q := -w)
  intro t ht
  rw [neg_neg]
  refine ⟨mapsTo_line_disc _ ?_ ht, mapsTo_line_disc _ ?_ ht⟩ <;> simp [Price.mon]

end Generic

theorem ofK {a : K × K → K} (ha : Width2 r w a) :
    Width2 r w (fun v => (a v : KC)) :=
  fun v _ g h => (ha v g h).ofK

end Width2

namespace Fiddle

/-! ## Modulation -/

abbrev Grid := K × K

abbrev Rhythm := Grid → K
abbrev Strip := Grid → KC

/-- Back of the fabric: demodulated. -/
def back (φ : Rhythm) (f : Strip) : Strip :=
  fun v => KC.phase (-φ v) * f v

variable {φ : Rhythm} {f : Strip} {p : ℝ}

theorem phase_back (φ : Rhythm) (f : Strip) (v) :
    KC.phase (φ v) * back φ f v = f v := by
  rw [back, ← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

theorem back_mul (φ χ : Rhythm) (f g : Strip) :
    back (φ + χ) (f * g) = back φ f * back χ g := by
  funext v
  simp only [back, Pi.add_apply, Pi.mul_apply, neg_add, KC.phase_add]
  rw [mul_mul_mul_comm]

theorem nonzero_back (φ : Rhythm) (f : Strip) (v) :
    back φ f v ≠ 0 ↔ f v ≠ 0 :=
  mul_ne_zero_iff_left (ExactPrice.phase _).ne_zero

theorem price_back (φ : Rhythm) :
    Price p (back φ f) ↔ Price p f := by
  constructor
  · intro h v
    rw [← phase_back φ f v]
    simpa only [zero_add] using (Price.phase _).mul (h v)
  · intro h v
    unfold back
    simpa only [zero_add] using (Price.phase _).mul (h v)

theorem dif_back [ArcTheory] [ElemTheory] {v}
    (hφ : HolAt φ v) (hf : HolAt (back φ f) v) (d) :
    back φ (fun u => difZ f u d) v =
      difZ (back φ f) v d + difZ φ v d • (KC.I * back φ f v) := by
  have hw := (UniformZ.phase.holAt _).comp hφ
  have prod := hw.difZ_mul hf d
  rw [funext (phase_back φ f), (hφ.hasDifZ d).phase.difZ] at prod
  change KC.phase (-φ v) * difZ f v d = _
  rw [prod, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← KC.phase_add,
    ← mul_assoc (KC.phase _) (KC.phase _), ← KC.phase_add,
    neg_add_cancel, KC.phase_zero, KC.smul_def]
  ring

/-! ## The fabric -/

/-- Costs: `w` is coarse bandwidth, `N` is high frequency. -/
structure Stride (w N : ℝ) : Prop where
  pos : 0 < w
  room : w ≤ N / 100

/-- The radial width on the back of a sheet. -/
abbrev mesh (w N : ℝ) := N - w / 2

/-- Phase properties. -/
structure Ready (w N : ℝ) (φ : Rhythm) : Prop where
  uniform : UniformZ w φ
  radial : Price (-N) (dX φ)
  angular (v) (hx : Price 0 v.1) : Price (-N) (dS φ v)

/-- Setting for fabric computations. -/
structure Loom (w N : ℝ) (i : Trio) (φ : Rhythm) : Prop extends
    Stride w N, Ready w N φ where
  momentum : i.Momentum w N

def Supported (w : ℝ) (i : Trio) (f : Strip) : Prop :=
  ∀ v, f v ≠ 0 → i.Allowed w v.1

/-- Sheet in a particular phase. -/
structure Fabric (w N : ℝ) (i : Trio) (φ : Rhythm) (f : Strip) : Prop where
  supp : Supported w i f
  width : Width2 (mesh w N) w (back φ f)

variable {w N : ℝ} {i : Trio} {g : Strip}

namespace Stride
omit [Zoom]

theorem fine (s : Stride w N) : w ≤ mesh w N := by
  unfold mesh
  karith [s.pos, s.room]

theorem strict (s : Stride w N) : mesh w N < N :=
  sub_lt_self _ (half_pos s.pos)

theorem le (s : Stride w N) : w ≤ N := s.fine.trans s.strict.le

theorem high (s : Stride w N) : 0 < N := s.pos.trans_le s.le

end Stride

namespace Supported

theorem vanish (h : Supported w i f) {v} (hv : ¬i.Allowed w v.1) : f v = 0 :=
  by_contra fun hne => hv (h _ hne)

theorem span (h : Supported w i f) (m : i.Momentum w N) : SpanX 0 f :=
  fun v hne => by simpa only [neg_zero] using m.price_x (h _ hne)

theorem of (h : Supported w i f) (hfg : ∀ v, f v = 0 → g v = 0) :
    Supported w i g :=
  fun v hne => h _ (fun eq => hne (hfg v eq))

theorem same_back (h : Supported w i f) (φ) : Supported w i (back φ f) :=
  fun _ hne => h _ ((nonzero_back ..).mp hne)

theorem zero : Supported w i 0 :=
  fun _ h => (h rfl).elim

theorem add (h : Supported w i f) (h' : Supported w i g) : Supported w i (f + g) := by
  intro v hne
  by_contra hv
  exact hne (by rw [Pi.add_apply, h.vanish hv, h'.vanish hv, add_zero])

theorem far (h : Supported w i f) (m : i.Momentum w N)
    {x} (hx : ¬i.Allowed w x) (u : Grid) (hu : Price w (u.1 - x)) : f u = 0 :=
  h.vanish (fun a => hx (m.shift_allowed a _ hu.sub_symm))

theorem dif (h : Supported w i f) (m : i.Momentum w N) (d) :
    Supported w i (fun v => difZ f v d) := by
  intro v hne
  by_contra hv
  exact hne ((difZ_congr ⟨w, fun u hu => h.far m hv u (mem_disc.mp hu).fst.price⟩ d).trans
    (difZ_const _ _ _))

theorem extend (h : Supported w i f) (m : i.Momentum w N) {r t} (hr : w ≤ r)
    (hf : ∀ v : Grid, i.Allowed w v.1 → Hol f (disc r v.1 ×ˢ disc t v.2)) :
    Width2 r t f := by
  intro v
  by_cases hv : i.Allowed w v.1
  · exact hf _ hv
  · exact (Hol.const 0).congr fun u hu =>
      (h.far m hv _ ((mem_disc.mp hu.1).price.mono hr)).symm

end Supported

namespace Fabric

theorem zero : Fabric w N i φ 0 := by
  refine ⟨.zero, ?_⟩
  rw [show back φ 0 = 0 from funext fun _ => mul_zero _]
  exact Width2.const _

theorem add (h : Fabric w N i φ f) (h' : Fabric w N i φ g) :
    Fabric w N i φ (fun v => f v + g v) := by
  refine ⟨h.supp.add h'.supp, ?_⟩
  rw [show back _ _ = fun v => back φ f v + back φ g v from funext fun _ => mul_add ..]
  exact h.width.add h'.width

theorem neg (h : Fabric w N i φ f) : Fabric w N i φ (fun v => -f v) := by
  refine ⟨h.supp.of (fun _ hv => neg_eq_zero.mpr hv), ?_⟩
  rw [show back _ _ = fun v => -back φ f v from funext fun _ => mul_neg ..]
  exact h.width.neg

theorem sub (h : Fabric w N i φ f) (h' : Fabric w N i φ g) :
    Fabric w N i φ (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem times (h : Fabric w N i φ f) (hg : Width2 (mesh w N) w g) :
    Fabric w N i φ (fun v => g v * f v) := by
  refine ⟨h.supp.of (by intro _ hv; rw [hv, mul_zero]), ?_⟩
  rw [show back _ _ = fun v => g v * back φ f v from funext fun _ => mul_left_comm ..]
  exact hg.mul h.width

theorem times_on (h : Fabric w N i φ f) (l : Loom w N i φ)
    (hg : ∀ v : Grid, i.Allowed w v.1 → Hol g (disc (mesh w N) v.1 ×ˢ disc w v.2)) :
    Fabric w N i φ (fun v => g v * f v) := by
  have hg' : Supported w i (fun v => g v * f v) :=
    h.supp.of (by intro _ hv; rw [hv, mul_zero])
  refine ⟨hg', (hg'.same_back _).extend l.momentum l.fine ?_⟩
  rw [show back _ _ = fun v => g v * back φ f v from funext fun _ => mul_left_comm ..]
  exact fun _ hv => (hg _ hv).mul (h.width _)

theorem scale (h : Fabric w N i φ f) {a : Rhythm} (ha : Width2 (mesh w N) w a) :
    Fabric w N i φ (fun v => a v • f v) := by
  simp only [KC.smul_def]
  exact h.times ha.ofK

theorem scale_uniform (h : Fabric w N i φ f) (s : Stride w N)
    {a : Rhythm} (ha : UniformZ w a) : Fabric w N i φ (fun v => a v • f v) :=
  h.scale ((Width2.of_uniform ha).mono s.fine le_rfl)

variable [ArcTheory] [ElemTheory]

theorem dif (h : Fabric w N i φ f) (l : Loom w N i φ) (d) :
    Fabric w N i φ (fun v => difZ f v d) := by
  refine ⟨h.supp.dif l.momentum _, ?_⟩
  rw [funext fun v => dif_back (l.uniform.holAt v) (h.width.atZ v) d]
  have hφ := (Width2.of_uniform l.uniform).mono l.fine le_rfl
  exact (h.width.dif d).add ((hφ.dif _).smul ((Width2.const _).mul h.width))

theorem radial (h : Fabric w N i φ f) (l : Loom w N i φ) :
    Fabric w N i φ (dX f) :=
  h.dif l _

theorem angular (h : Fabric w N i φ f) (l : Loom w N i φ) :
    Fabric w N i φ (dS f) :=
  h.dif l _

end Fabric

/-! ## Width before demodulation -/

theorem hol_phase_comp [ArcTheory] [ElemTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {ψ : A → K} {x : A} {b : ℝ} (h : Hol ψ (disc b x))
    (hp : ∀ y ∈ disc b x, ∀ d, Price 0 d → Price (-b) (difZ ψ y d)) :
    Hol (fun y => KC.phase (ψ y)) (disc b x) := by
  refine (hol_phase (ψ x)).comp h (fun _ hy => ?_)
  simpa only [mem_disc, neg_add_cancel] using
    h.high_sub_of_difZ hp hy mem_disc_self (mem_disc.mp hy)

theorem Ready.phase [ArcTheory] [ElemTheory]
    (h : Ready w N φ) (s : Stride w N) {v : Grid} (hv : Price 0 v.1) :
    Hol (fun u => KC.phase (φ u)) (disc N v) := by
  refine hol_phase_comp ((h.uniform.hol v).mono (disc_anti s.le)) ?_
  intro u hu d hd
  have hx : Price 0 u.1 := by
    have gap : Price 0 (u.1 - v.1) := (mem_disc.mp hu).price.fst.mono s.high.le
    simpa only [sub_add_cancel] using gap.add hv
  have atU := h.uniform.holAt u
  rw [show d = d.1 • (1, 0) + d.2 • (0, 1) from Prod.ext (by simp) (by simp),
    atU.difZ_dir_add, atU.difZ_dir_smul, atU.difZ_dir_smul]
  simpa only [zero_add, dX, dS] using
    (hd.fst.smul (h.radial.apply u)).add (hd.snd.smul (h.angular u hx))

theorem Fabric.coarse [ArcTheory] [ElemTheory]
    (h : Fabric w N i φ f) (l : Loom w N i φ) :
    Width2 N N f := by
  refine h.supp.extend l.momentum l.le (fun v hv => ?_)
  have hφ := l.phase l.toStride (l.momentum.price_x hv)
  rw [disc_prod] at hφ
  exact (hφ.mul (h.width.mono l.strict.le l.le v)).congr (fun _ _ => phase_back ..)

/-! ## Quasiperiodicity -/

def Twist (m : K) (f : Strip) : Prop :=
  ∀ x s k : K, IntK k →
    f (x, s + k * (2 * K.pi)) = KC.phase (k * (2 * K.pi) * m) * f (x, s)

variable {m : K}

theorem Twist.sub (h : Twist m f) (h' : Twist m g) : Twist m (f - g) := by
  intro x s k hk
  rw [Pi.sub_apply, h _ _ _ hk, h' _ _ _ hk, Pi.sub_apply, mul_sub]

theorem Twist.scale (h : Twist m f) {a : Rhythm}
    (ha : ∀ x, CircuitPeriodic (fun s => a (x, s))) : Twist m (fun v => a v • f v) := by
  intro x s k hk
  dsimp only
  rw [h _ _ _ hk, show a (x, _) = _ from ha x s k hk, mul_smul_comm]

theorem Twist.radial [ArcTheory] (h : Twist m f) (hf : Reg f) : Twist m (dX f) := by
  intro x s k hk
  let c := KC.phase (k * (2 * K.pi) * m)
  have r := (HolAt.const c).difZ_mul (hf.holAt (x, s)) (1, 0)
  rw [difZ_const, zero_mul, zero_add] at r
  refine (difZ_congr_line ?_).trans r
  apply Filter.Eventually.of_forall
  intro t
  simpa using h (x + t) s k hk

theorem width_shape (width : Width2 N N f) (span : SpanX 0 f) (lifts : Lifts f)
    (twist : Twist m f) : StripShape m f where
  reg := ⟨N, lifts, fun v => by rw [disc_prod]; exact width v⟩
  extent := ⟨0, span⟩
  twist := twist

theorem Fabric.shape [ArcTheory] [ElemTheory]
    (h : Fabric w N i φ f) (l : Loom w N i φ)
    (lifts : Lifts f) (twist : Twist m f) : StripShape m f :=
  width_shape (h.coarse l) (h.supp.span l.momentum) lifts twist

/-! ## The strip oscillator -/

def drive (P : Plane) (q : K) (v : Grid) : K :=
  2 * q * P.ρ v.2 ^ 2

def lower (P : Plane) (q b σ : K) (f : Strip) : Strip :=
  fun v => P.rail q b v • f v -
    drive P q v • (KC.I * dS f v) +
    q • (P.railLower σ v.2 * f v)

/-- Oscillator on a strip. -/
def act (P : Plane) (q b σ : K) (f : Strip) : Strip :=
  fun v => P.Φ • (-dX (dX f) v + lower P q b σ f v)

def symbol (P : Plane) (q b : K) (φ : Rhythm) : Rhythm :=
  fun v => dX φ v ^ 2 + P.rail q b v + drive P q v * dS φ v

variable {P : Plane}

theorem strip_act [StripTheory] (hp : P.Valid w) {l : Label} {u}
    (h : Profile l u) (y σ) :
    P.strip l y (P.osc l σ u) =
      act P l.q (l.b - y * l.q) σ (P.strip l y u) := by
  funext v
  rw [(StripTheory.laws hp h y).osc, act, lower, drive,
    ← add_assoc, ← add_sub_assoc]

theorem drive_uniform (hp : P.Valid w) (q) : UniformZ w (drive P q) :=
  (UniformZ.const _).mul' (hp.ρ_reg.uniform.pre_snd.pow _)

section
variable [PlaneTheory]

theorem rail_uniform (hp : P.Valid w) (q b) : UniformZ w (P.rail q b) := by
  have x : UniformZ w (fun v : Grid => v.1) := UniformZ.id.fst
  refine UniformZ.add' (.sub' (.mul' (.const _) (x.pow _)) ?_)
    (.mul' (.const _) hp.calculus.E.uniform.pre_snd)
  exact .mul' (.mul' (.mul' (.const _) hp.calculus.f.uniform.pre_snd)
    (hp.ρ_reg.uniform.pre_snd.pow _)) x

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Ready.symbol_uniform (h : Ready w N φ) (hp : P.Valid w) (q b) :
    UniformZ w (symbol P q b φ) :=
  UniformZ.add' (.add' ((h.uniform.difZ_dir _).pow _) (rail_uniform hp _ _))
    (.mul' (drive_uniform hp _) (h.uniform.difZ_dir _))

theorem railLower_uniform (hp : P.Valid w) (σ) : UniformZ w (P.railLower σ) := by
  have A := hp.A_reg.uniform
  have ρ := hp.ρ_reg.uniform
  have ae x := (hp.bounds.A_unit x).exactPrice
  have re x := (hp.bounds.ρ_unit x).exactPrice
  exact .ksmul (ρ.pow _).neg' (.add'
    (.ofK (.div (.mul' (.const _) hp.B_reg.uniform) A ae))
    (.ksmul (.add' ((A.difZ_dir _).div A ae) ((ρ.difZ_dir _).div ρ re)) (.const _)))

variable [ElemTheory]

theorem Fabric.low_action (h : Fabric w N i φ f) (l : Loom w N i φ)
    (hp : P.Valid w) (q b σ) :
    Fabric w N i φ (lower P q b σ f) :=
  ((h.scale_uniform l.toStride (rail_uniform hp q b)).sub <|
    ((h.angular l).times (.const _)).scale_uniform l.toStride (drive_uniform hp q)).add <|
    (h.times ((Width2.of_uniform (railLower_uniform hp σ).pre_snd).mono l.fine le_rfl)).scale
      (.const _)

theorem Fabric.action (h : Fabric w N i φ f) (l : Loom w N i φ)
    (hp : P.Valid w) (q b σ) :
    Fabric w N i φ (act P q b σ f) :=
  ((((h.radial l).radial l).neg).add (h.low_action l hp _ _ _)).scale (.const _)

end

/-! ## Prices -/

section
variable [PlaneTheory] {q b σ : K}

theorem drive_price (hp : P.Valid w) (hq : Price p q) : Price p (drive P q) := by
  intro v
  simpa only [mul_zero, add_zero, zero_add, drive] using
    ((Price.ofNat 2).mul hq).mul ((hp.bounds.ρ_unit v.2).price.pow 2)

theorem rail_price (hp : P.Valid w) (hq : Price p q) (hb : Price p b)
    {v : Grid} (hx : Price 0 v.1) : Price (2 * p) (P.rail q b v) := by
  have B := hp.bounds
  unfold Plane.rail
  zprice [hq, hb, hx, (B.f.value v.2).price, (B.E.value v.2).price, (B.ρ.value v.2).price]

theorem railLower_price (hp : P.Valid w) (hσ : Price 0 σ) : Price 0 (P.railLower σ) := by
  intro s
  have B := hp.bounds
  unfold Plane.railLower
  zprice [hσ, (B.A_unit s).exactPrice, (B.B.value s).price, (B.ρ_unit s).exactPrice,
    (B.A.dif s).price, (B.ρ.dif s).price]

theorem Ready.symbol_price (h : Ready w N φ) (hp : P.Valid w)
    (hq : Price (-N) q) (hb : Price (-N) b)
    {v : Grid} (hx : Price 0 v.1) : Price (-2 * N) (symbol P q b φ v) := by
  unfold symbol
  zprice [rail_price hp hq hb hx, h.radial.apply v, h.angular v hx,
    (drive_price hp hq).apply v]

theorem lower_price (hp : P.Valid w)
    (hq : Price 0 q) (hb : Price 0 b) (hσ : Price 0 σ)
    (hf : Price p f) (hd : Price (p - w) (dS f)) (span : SpanX 0 f) :
    Price (p - w) (lower P q b σ f) := by
  intro v
  have pf := (hf.apply v).mono (sub_le_self _ hp.nonneg)
  have hr : Price (p - w) (P.rail q b v • f v) := by
    by_cases hv : f v = 0
    · rw [hv, smul_zero]; exact .zero
    · have hx : Price 0 v.1 := by simpa only [neg_zero] using span _ hv
      simpa only [mul_zero, zero_add] using (rail_price hp hq hb hx).smul pf
  unfold lower
  zprice [hq, pf, hr, hd.apply v, (railLower_price hp hσ).apply v.2, (drive_price hp hq).apply v]

end

/-! ## Reading the principal symbol

The small gain comes directly from the *back* bandwidth being
cheaper than the high frequency. Read every partial as phase
momentum times i, even when applying an additional radial partial,
using stability of the fabric.
-/

namespace Fabric
variable [ArcTheory] [ElemTheory]

theorem price_drift (h : Fabric w N i φ f) (r : Ready w N φ) (v d : Grid)
    (hp : Price p (difZ (back φ f) v d)) :
    Price p (difZ f v d - difZ φ v d • (KC.I * f v)) := by
  have hd := dif_back (r.uniform.holAt v) (h.width.atZ v) d
  have e := congrArg (KC.phase (φ v) * ·) hd
  rw [phase_back, mul_add, mul_smul_comm, mul_left_comm _ KC.I, phase_back] at e
  rw [e, add_sub_cancel_right]
  simpa only [zero_add] using (Price.phase (φ v)).mul hp

theorem price_slope (h : Fabric w N i φ f) (r : Ready w N φ)
    (hp : Price p f) (v) :
    Price (p - mesh w N) (dX f v - dX φ v • (KC.I * f v)) :=
  h.price_drift r _ _ ((h.width.price_X ((price_back φ).mpr hp)).apply v)

theorem price_twirl (h : Fabric w N i φ f) (r : Ready w N φ)
    (hp : Price p f) (v) :
    Price (p - w) (dS f v - dS φ v • (KC.I * f v)) :=
  h.price_drift r _ _ ((h.width.price_S ((price_back φ).mpr hp)).apply v)

theorem price_second (h : Fabric w N i φ f) (l : Loom w N i φ)
    (hp : Price p f) (v) :
    Price (p - N - mesh w N) (dX (dX f) v + dX φ v ^ 2 • f v) := by
  have h₁ := h.price_slope l.toReady hp v
  have h₂ := (h.radial l).price_slope l.toReady ((h.coarse l).price_X hp) v
  have h₃ := (l.radial.apply v).smul (Price.I.mul h₁)
  rw [zero_add, show -N + (p - mesh w N) = p - N - mesh w N by abel] at h₃
  have hd := h₂.add h₃
  rwa [mul_sub, smul_sub, sub_add_sub_cancel, mul_smul_comm,
    ← mul_assoc KC.I, KC.I_mul_I, neg_one_mul, ← mul_smul, ← sq, smul_neg, sub_neg_eq_add] at hd

omit [ArcTheory] [ElemTheory] in
theorem act_error (q b σ) (φ : Rhythm) (v) :
    act P q b σ f v - (P.Φ * symbol P q b φ v) • f v =
    P.Φ • (-(dX (dX f) v + dX φ v ^ 2 • f v)
      - drive P q v • (KC.I * (dS f v - dS φ v • (KC.I * f v)))
      + q • (P.railLower σ v.2 * f v)) := by
  unfold act lower symbol
  rw [mul_smul, ← smul_sub]
  congr 1
  rw [mul_sub, mul_smul_comm, ← mul_assoc KC.I, KC.I_mul_I, neg_one_mul,
    add_smul, add_smul, mul_smul, smul_sub, smul_neg, smul_neg]
  abel

theorem price_action [PlaneTheory] (h : Fabric w N i φ f) (l : Loom w N i φ)
    (valid : P.Valid w) {q σ} (hq : Price (-N) q) (hσ : Price 0 σ)
    (hp : Price p f) (b : K) :
    Price (p - N - mesh w N)
      (fun v => act P q b σ f v - (P.Φ * symbol P q b φ v) • f v) := by
  intro v
  dsimp only
  rw [act_error]
  zprice [h.price_second l hp v, h.price_twirl l.toReady hp v, hp.apply v,
    valid.bounds.Φ.price, (drive_price valid hq).apply v, hq,
    (railLower_price valid hσ).apply v.2, l.fine, l.pos]

end Fabric

/-! ## Answer on an elliptic sheet

For a nonvanishing symbol the answer is just division by the symbol,
with an improved-cost defect. The improvement is strict since even the
radial envelope has cheaper width than the high frequency.
-/

/-- Elliptic fabric: momentum and phase bounds from the loom; quasi-periodicity
of the symbol ingredients; and ellipticity on the whole allowed set at cost (2N). -/
structure Bright (P : Plane) (w N : ℝ) (i : Trio) (φ : Rhythm)
    (q b : K) : Prop extends Loom w N i φ where
  periodic_X (x : K) : CircuitPeriodic (fun s => dX φ (x, s))
  periodic_S (x : K) : CircuitPeriodic (fun s => dS φ (x, s))
  charge : Price (-N) q
  tilt : Price (-N) b
  gap (v : Grid) (hx : i.Allowed w v.1) : Low (-2 * N) (symbol P q b φ v)

namespace Bright
variable {q b : K}

/-- Everywhere liftable version of reciprocal. -/
def recip (w p : ℝ) (x : K) : K :=
  x / max (x ^ 2) (mon (2 * p + w))

theorem recip_eq (hw : 0 < w) {x : K} (h : Low p x) :
    recip w p x = x⁻¹ := by
  have hx : mon (2 * p + w) ≤ x ^ 2 := by zprice +sign [h, hw, sq_nonneg x]
  rw [recip, max_eq_left hx, sq, ← div_div, div_self h.ne_zero, one_div]

theorem recip_lifts {d : Rhythm} (hd : Lifts d) (w p) :
    Lifts (fun v => recip w p (d v)) :=
  hd.div ((hd.pow _).max (.const _))
    (fun _ _ => ((mon_pos _).trans_le (le_max_right ..)).ne')

def factor (P : Plane) (w N : ℝ) (φ : Rhythm) (q b : K) (v : Grid) : K :=
  P.Φ⁻¹ * recip w (-2 * N) (symbol P q b φ v)

theorem factor_eq (e : Bright P w N i φ q b) {v : Grid} (hx : i.Allowed w v.1) :
    factor P w N φ q b v = P.Φ⁻¹ * (symbol P q b φ v)⁻¹ := by
  rw [factor, recip_eq e.pos (e.gap v hx)]

variable [PlaneTheory]

theorem factor_periodic (e : Bright P w N i φ q b) (hp : P.Valid w) (x) :
    CircuitPeriodic (fun s => factor P w N φ q b (x, s)) := by
  intro s k hk
  have px := e.periodic_X x s k hk
  have ps := e.periodic_S x s k hk
  dsimp only at px ps
  simp only [factor, symbol, drive, Plane.rail, px, ps,
    hp.ρ_reg.periodic s k hk, hp.calculus.f.periodic s k hk,
    hp.calculus.E.periodic s k hk]

theorem factor_price (e : Bright P w N i φ q b) (hp : P.Valid w)
    {v : Grid} (hx : i.Allowed w v.1) :
    Price (2 * N) (factor P w N φ q b v) := by
  rw [e.factor_eq hx]
  zprice [e.gap v hx, hp.bounds.Φ.exactPrice]

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem factor_hol (e : Bright P w N i φ q b) (hp : P.Valid w)
    (v : Grid) (hx : i.Allowed w v.1) :
    Hol (factor P w N φ q b) (disc w v) := by
  have inside (u) (hu : u ∈ disc w v) :=
    e.momentum.shift_allowed hx u.1 (mem_disc.mp hu).fst.price
  have gaps u hu := show ExactPrice (-2 * N) (symbol P q b φ u) from
    ⟨e.symbol_price hp e.charge e.tilt (e.momentum.price_x (inside u hu)),
      e.gap _ (inside u hu)⟩
  exact ((Hol.const _).mul (((e.symbol_uniform hp q b).hol v).inv gaps)).congr
    (fun _ hu => (e.factor_eq (inside _ hu)).symm)

/-- Approximate inverse in the bright case. -/
theorem inverse [ElemTheory]
    (e : Bright P w N i φ q b) (hp : P.Valid w) {σ} (hσ : Price 0 σ)
    (hf : Fabric w N i φ f) (shape : StripShape m f)
    (hprice : Price p f) :
    ∃ g, Fabric w N i φ g ∧ StripShape m g ∧
      Price (p + w / 2) (act P q b σ g - f) := by
  let a := factor P w N φ q b
  let g (v) := a v • f v
  have fabric : Fabric w N i φ g := by
    simp only [g, KC.smul_def]
    refine hf.times_on e.toLoom (fun v hv => ?_)
    have hol := e.factor_hol hp v hv
    rw [disc_prod] at hol
    intro γ h d
    exact (hol h (fun _ ht => ⟨disc_anti e.fine (d ht).1, (d ht).2⟩)).ofK
  refine ⟨g, fabric, fabric.shape e.toLoom ?_ (Twist.scale shape.twist (e.factor_periodic hp)), ?_⟩
  · have ha : Lifts a := (LiftsOn.const _).mul
      (recip_lifts (e.symbol_uniform hp q b).lifts _ _)
    exact ha.smul shape.reg.lifts
  · have cost : Price (2 * N + p) g := by
      intro v
      unfold g a
      by_cases hv : f v = 0
      · rw [hv, smul_zero]; exact .zero
      exact (e.factor_price hp (hf.supp v hv)).smul (hprice.apply v)
    intro v
    have identity : (P.Φ * symbol P q b φ v) • g v = f v := by
      unfold g a
      by_cases hv : f v = 0
      · rw [hv, smul_zero, smul_zero]
      have hx := hf.supp v hv
      rw [e.factor_eq hx, ← mul_inv, smul_inv_smul₀]
      exact mul_ne_zero hp.bounds.Φ.ne (e.gap v hx).ne_zero
    rw [Pi.sub_apply, ← identity,
      show p + w / 2 = 2 * N + p - N - mesh w N by unfold mesh; ring]
    exact (fabric.price_action e.toLoom hp e.charge hσ cost b).apply v

end Bright
end Fiddle
end

/-!
# Short primitives on the radial fabric

Paired costly sectors, ADS janchor (Angular rates of balanced products).
We need stability both for the primitive operation of the soft equations,
and for a parametrix in the case of a small nonzero charge.

A radial primitive need not preserve the sheet description or support.
We take only the nearest part, on a very short window, and use the
momentum estimates to see it is still on the same fabric. The error in
the primitive identity now has the **cheap** width in *both* variables,
exactly what we'll need in order to put remainders in the safe class.
-/

namespace Fiddle

open ZoomCalc
variable [Zoom]

/-! ## The short primitive -/

def cut (w : ℝ) (y : K) : K :=
  K.smoothTransition (1 + y * mon (-w))

def short (w : ℝ) (f : Strip) : Strip :=
  fun v => ∫ᶻ y in -mon w..0, cut w y • f (v.1 + y, v.2)

variable {w N : ℝ} {f : Strip}

theorem cut_uniform [ElemTheory] (w : ℝ) : UniformZ w (cut w) := by
  refine UniformZ.smoothTransition.comp
    (UniformZ.add' (.const _) (.mul' .id (.const _))) ?_
  intro x y hy
  simp only [mem_disc, add_sub_add_left_eq_sub, ← sub_mul]
  simpa only [add_neg_cancel] using (mem_disc.mp hy).mul_price (Price.mon (-w))

theorem cut_zero {y} (h : High w (y + mon w)) : cut w y = 0 := by
  have hp := h.mul_price (Price.mon (-w))
  rw [add_mul, mon_neg, mul_inv_cancel₀ (mon_pos _).ne', add_comm _ (1:K), ← mon_neg,
    add_neg_cancel] at hp
  exact K.smoothTransition.zero_of_small hp

theorem cut_one {y} (h : High w y) : cut w y = 1 := by
  apply K.smoothTransition.one_of_small
  rw [sub_add_eq_sub_sub, sub_self, zero_sub]
  simpa only [add_neg_cancel] using (h.mul_price (Price.mon (-w))).neg

theorem price_tick {y : K} (hy : y ∈ (boxZ (-mon w) 0).set) : Price w y := by
  rw [boxZ_set_k] at hy
  apply (Price.mon w).of_abs_le
  simpa only [zero_sub, abs_neg] using Set.abs_sub_right_of_mem_uIcc hy

theorem short_integrand [ElemTheory] (hf : Lifts f) (v : Grid) :
    Lifts (fun y => cut w y • f (v.1 + y, v.2)) :=
  (cut_uniform w).lifts.smul (hf.comp (.pair (.add (.const _) .id) (.const _)) (fun _ _ => trivial))

theorem short_lifts [ElemTheory] [IntegrationTheory] (hf : Lifts f) (w : ℝ) :
    Lifts (short w f) := by
  refine liftsOn_boxZ (.const _) (.const _) ?_
  exact ((cut_uniform w).lifts.comp (.snd .id) (fun _ _ => trivial)).smul
    (hf.comp (.pair (.add (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
      (fun _ _ => trivial))

theorem price_short [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]
    {p : ℝ} (hf : Lifts f) (hp : Price p f) (w : ℝ) :
    Price (w + p) (short w f) := by
  intro v
  refine price_integralZ_finite ?_ ((short_integrand hf v).mono (Set.subset_univ _)) ?_
  · rw [boxZ_mass_k, zero_sub, neg_neg]
    exact .mon _
  · intro y _
    have hc : Price 0 (cut w y) := .smoothTransition _
    simpa only [zero_add] using hc.smul (hp.apply (v.1 + y, v.2))

theorem Twist.short {m} (tw : Twist m f) (w : ℝ) : Twist m (short w f) := by
  intro x s k hk
  rw [Fiddle.short, Fiddle.short, ← integralZ_const_mul_c]
  apply integralZ_congr'
  intro y _
  dsimp only
  rw [tw _ _ _ hk, mul_smul_comm]

theorem Supported.short {i} (hf : Supported w i f) (m : i.Momentum w N) :
    Supported w i (short w f) := by
  intro v hne
  by_contra hv
  apply hne
  unfold Fiddle.short
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  intro y hy
  rw [hf.far m hv, smul_zero]
  simpa using price_tick hy

/-! ## The primitive identity -/

def tail (w : ℝ) (f : Strip) (x : K) (v : Grid) : KC :=
  ∫ᶻ y in x - mon w..x, cut w (y - v.1) • f (y, v.2)

/-- Angular holomorphy on the strip, with no radial condition. -/
def Sweep (w : ℝ) (f : Strip) : Prop :=
  ∀ x s : K, Hol (fun t => f (x, t)) (disc w s)

section
variable [ElemTheory]

theorem tail_integrand (hf : Lifts f) (w) (v : Grid) :
    Lifts (fun y => cut w (y - v.1) • f (y, v.2)) :=
  ((cut_uniform w).lifts.comp (.sub .id (.const _)) (fun _ _ => trivial)).smul
    (hf.comp (.pair .id (.const _)) (fun _ _ => trivial))

variable [IntegrationTheory]

theorem tail_width (hf : Lifts f) (h : Sweep w f) (x) :
    Width2 w w (tail w f x) := by
  intro v
  refine hol_integralZ (fun y _ => ?_)
    (fun _ _ => ((tail_integrand hf _ _).mono (Set.subset_univ _)).integrableZ)
  refine Hol.smul (((cut_uniform w).hol (y - v.1)).comp (.sub (.const y) (.fst .id)) ?_)
    ((h y v.2).comp (.snd .id) (fun _ hu => hu.2))
  intro u hu
  simp only [mem_disc, sub_sub_sub_cancel_left]
  exact (mem_disc.mp hu.1).sub_symm

/-- On the short scale the primitive splits into a genuine radial
primitive plus a window with both endpoints fixed. -/
theorem short_eq (hf : Lifts f) (x) (v : Grid) (hx : High w (v.1 - x)) :
    short w f v = tail w f x v + ∫ᶻ y in x..v.1, f (y, v.2) := by
  let g y := cut w (y - v.1) • f (y, v.2)
  have hg : Lifts g := tail_integrand hf _ _
  have eq : short w f v = integralZ (boxZ (v.1 - mon w) v.1) g := by
    have e := boxZ_translate (a := -mon w) (b := 0) (t := v.1) (hg.mono (Set.subset_univ _))
    simpa only [g, add_sub_cancel_left, add_zero, add_comm _ v.1,
      ← sub_eq_add_neg, short] using e
  rw [eq, ← boxZ_add_k (b := x - mon w) (hg.mono (Set.subset_univ _)),
    ← boxZ_add_k (a := x - mon w) (b := x) (hg.mono (Set.subset_univ _))]

  have first : integralZ (boxZ (v.1 - mon w) (x - mon w)) g = 0 := by
    refine (integralZ_congr' ?_).trans (integralZ_zero _)
    intro y hy
    rw [boxZ_set_k] at hy
    unfold g
    rw [cut_zero, zero_smul]
    have hi : High w (x - mon w - (v.1 - mon w)) := by
      rw [sub_sub_sub_cancel_right]
      exact hx.sub_symm
    rw [show y - v.1 + _ = y - (v.1 - mon w) by abel]
    exact hi.of_abs_le (Set.abs_sub_left_of_mem_uIcc hy)
  rw [first, zero_add]
  refine congrArg (tail w f x v + ·) (integralZ_congr' ?_)
  intro y hy
  rw [boxZ_set_k] at hy
  unfold g
  rw [cut_one (hx.of_abs_le (Set.abs_sub_right_of_mem_uIcc hy)).sub_symm, one_smul]

theorem short_err_width [ArcTheory] (hf : Lifts f) (h : Sweep w f) :
    Width2 w w (dX (short w f) - f) := by
  intro v
  let x := v.1
  have tw := tail_width hf h x
  refine (tw.dif (1, 0) v).congr ?_
  intro u hu
  let g (z : Grid) := ∫ᶻ y in x..z.1, f (y, z.2)
  have prim : HasDifZ g u (1, 0) (f u) := by
    refine (hasDifZ_primitive (a := x) (b := u.1)
      (hf.comp (.pair .id (.const u.2)) (fun _ _ => trivial))
      (Set.subset_univ _) .univ).congr_line ?_
    exact Filter.Eventually.of_forall (fun _ => by simp [g])
  have hs : HasDifZ (short w f) u (1, 0) (dX (tail w f x) u + f u) := by
    refine (((tw.atZ u).hasDifZ _).add prim).congr_line ?_
    refine ⟨w, fun t ht => (short_eq hf x _ ?_).symm⟩
    have hi := (mem_disc.mp hu.1).add (mem_disc.mp ht)
    simpa only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, sub_zero,
      add_sub_right_comm, x] using hi
  rw [Pi.sub_apply, dX, hs.difZ, add_sub_cancel_right]
  rfl
end

/-! ## Radial beat -/

/-- Phase for pure radial beating. The nonzero cases in use will be
`t = 2` and `t = -2`. -/
def beat (w : ℝ) (i : Trio) (t : K) : Rhythm :=
  fun v => t * i.R w v.1

theorem beat_S (w i t v) : dS (beat w i t) v = 0 := by
  refine (difZ_congr_line (Filter.Eventually.of_forall ?_)).trans
    (difZ_const (t * i.R w v.1) v (0, 1))
  simp [beat]

variable {i : Trio} {t : K}

theorem beat_sweep (h : Fabric w N i (beat w i t) f) : Sweep w f := by
  intro x s
  exact ((Hol.const (KC.phase (t * i.R w x))).mul (h.width.vertical x s)).congr
    (fun u _ => phase_back (beat w i t) f (x, u))

/-- Setting for radial fabric. -/
structure Drum (w N : ℝ) (i : Trio) (t : K) : Prop extends Stride w N where
  momentum : i.Momentum w N
  coeff : Price 0 t

namespace Drum
variable [ArcTheory]

theorem beat_X (d : Drum w N i t) (v) :
    dX (beat w i t) v = t * i.mom w v.1 := by
  rw [← d.momentum.deriv]
  have e := (HolAt.const t).difZ_mul (d.momentum.uniform.holAt v.1) 1
  rw [difZ_const, zero_mul, zero_add] at e
  exact (difZ_congr_line (Filter.Eventually.of_forall fun _ => rfl)).trans e

theorem loom (d : Drum w N i t) : Loom w N i (beat w i t) where
  toStride := d.toStride
  momentum := d.momentum
  uniform := (UniformZ.const _).mul' d.momentum.uniform.pre_fst
  angular v _ := by rw [beat_S]; exact .zero
  radial v := by
    rw [d.beat_X]
    simpa only [zero_add] using d.coeff.mul (d.momentum.price v.1)

variable [ElemTheory]

theorem price_S (d : Drum w N i t) (hf : Fabric w N i (beat w i t) f)
    {p : ℝ} (hp : Price p f) : Price (p - w) (dS f) := by
  intro v
  simpa only [beat_S, zero_smul, sub_zero] using hf.price_twirl d.loom.toReady hp v

end Drum

theorem hol_phase_k [ArcTheory] [ElemTheory] {a : K → K} {x : K}
    (h : Hol a (disc w x)) (hp : ∀ y ∈ disc w x, Price (-w) (difZ a y 1)) :
    Hol (fun y => KC.phase (a y)) (disc w x) := by
  refine hol_phase_comp h (fun _ hy d hd => ?_)
  rw [show d = d • (1:K) by simp, (h.at_disc hy).difZ_dir_smul]
  simpa only [zero_add] using hd.smul (hp _ hy)

namespace Drum
variable [ArcTheory] [ElemTheory]

theorem lapse (d : Drum w N i t) {y : K} (hy : Price w y) (x) :
    Hol (fun z => KC.phase (t * i.R w (z + y) - t * i.R w z))
      (disc (mesh w N) x) := by
  let a := fun z => t * i.R w z
  have u : UniformZ w a := (UniformZ.const _).mul' d.momentum.uniform
  have v := u.translate y
  have a' (z) : difZ a z 1 = t * i.mom w z := by
    refine (difZ_congr_line ?_).trans (d.beat_X (z, 0))
    exact Filter.Eventually.of_forall fun _ => rfl
  refine hol_phase_k (((v.sub' u).mono' d.fine).hol x) ?_
  intro z _
  have e : difZ (fun u => a (u + y)) z 1 = difZ a (z + y) 1 :=
    difZ_congr_line (Filter.Eventually.of_forall (fun _ => by rw [add_right_comm]))
  rw [(v.holAt z).difZ_sub (u.holAt z), e, a', a', ← mul_sub]
  simpa only [mesh, neg_sub', sub_neg_eq_add, zero_add] using d.coeff.mul
    (d.momentum.shift z (z + y) (by simpa using hy))

theorem slide (d : Drum w N i t) (hf : Fabric w N i (beat w i t) f)
    {y : K} (hy : Price w y) :
    Width2 (mesh w N) w (back (beat w i t) (fun v => f (v.1 + y, v.2))) := by
  let φ := beat w i t
  intro v
  have hm : Set.MapsTo (fun u : Grid => (u.1 + y, u.2))
      (disc (mesh w N) v.1 ×ˢ disc w v.2)
      (disc (mesh w N) (v.1 + y) ×ˢ disc w v.2) :=
    fun _ hu => ⟨by simpa only [mem_disc, add_sub_add_right_eq_sub] using hu.1, hu.2⟩
  refine (((d.lapse hy v.1).comp (.fst .id) (fun _ hu => hu.1)).mul
    ((hf.width (v.1 + y, v.2)).comp
      (.pair (.add (.fst .id) (.const _)) (.snd .id)) hm)).congr ?_
  intro u _
  change KC.phase (φ (u.1 + y, u.2) - φ u) * back φ f (u.1 + y, u.2) =
    KC.phase (-φ u) * f (u.1 + y, u.2)
  rw [sub_eq_neg_add, KC.phase_add, mul_assoc, phase_back]

variable [IntegrationTheory]

theorem woven_short (d : Drum w N i t) (hf : Fabric w N i (beat w i t) f)
    (hl : Lifts f) :
    Fabric w N i (beat w i t) (short w f) := by
  refine ⟨hf.supp.short d.momentum, fun v => ?_⟩
  have eq : back (beat w i t) (short w f) = fun u => ∫ᶻ y in -mon w..0,
      KC.phase (-beat w i t u) * (cut w y • f (u.1 + y, u.2)) :=
    funext fun _ => (integralZ_const_mul_c ..).symm
  rw [eq]
  refine hol_integralZ (fun y hy => ?_)
    (fun u _ =>
      (((LiftsOn.const _).mul (short_integrand hl u)).mono (Set.subset_univ _)).integrableZ)
  exact ((Hol.const (cut w y)).smul (d.slide hf (price_tick hy) v)).congr fun _ _ =>
    (mul_smul_comm ..).symm

end Drum

/-! ## The primitive and the oscillator parametrix -/

/-- A bolt: fabric together with the right twist and regularity. -/
structure Bolt (w N : ℝ) (i : Trio) (φ : Rhythm) (m : K) (f : Strip) : Prop extends
    Fabric w N i φ f, StripShape m f

variable {m : K}

namespace Bolt

variable [ArcTheory] [ElemTheory] {φ : Rhythm}

theorem make (l : Loom w N i φ) (hf : Fabric w N i φ f) (hl : Lifts f) (tw : Twist m f) :
    Bolt w N i φ m f :=
  ⟨hf, hf.shape l hl tw⟩

theorem sub {g} (l : Loom w N i φ) (hf : Bolt w N i φ m f)
    (hg : Bolt w N i φ m g) : Bolt w N i φ m (f - g) :=
  make l (hf.toFabric.sub hg.toFabric) (hf.reg.lifts.sub hg.reg.lifts)
    (Twist.sub hf.twist hg.twist)

theorem times (hf : Bolt w N i φ m f) (l : Loom w N i φ)
    {a : Rhythm} (ha : UniformZ w a) (per : ∀ x, CircuitPeriodic (fun s => a (x, s))) :
    Bolt w N i φ m (fun v => a v • f v) :=
  make l (hf.scale_uniform l.toStride ha) (ha.lifts.smul hf.reg.lifts)
    (Twist.scale hf.twist per)

theorem const_mul (hf : Bolt w N i φ m f) (l : Loom w N i φ) (a : K) :
    Bolt w N i φ m (a • f) :=
  hf.times l (.const a) (fun _ _ _ _ => rfl)

theorem radial [TransferTheory] [FilterTheory]
    (hf : Bolt w N i φ m f) (l : Loom w N i φ) :
    Bolt w N i φ m (dX f) := by
  refine make l (hf.toFabric.radial l) ?_ (Twist.radial hf.twist hf.reg)
  obtain ⟨_, u⟩ := hf.reg
  exact (u.difZ_dir _).lifts

end Bolt

namespace Drum
variable [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem take (d : Drum w N i t) (hf : Bolt w N i (beat w i t) m f) :
    Bolt w N i (beat w i t) m (short w f) :=
  Bolt.make d.loom (d.woven_short hf.toFabric hf.reg.lifts)
    (short_lifts hf.reg.lifts _) (Twist.short hf.twist _)

theorem first_err (hf : Bolt w N i (beat w i t) m f) :
    Width2 w w (dX (short w f) - f) :=
  short_err_width hf.reg.lifts (beat_sweep hf.toFabric)

variable [PlaneTheory] {P : Plane}

theorem primitive (d : Drum w N i t) (hp : P.Valid w)
    (hf : Bolt w N i (beat w i t) m f) :
    ∃ g, Bolt w N i (beat w i t) m g ∧
      Width2 w w (fun v => f v - (P.ρ v.2)⁻¹ • dX g v) := by
  let b := fun v : Grid => P.ρ v.2 • f v
  have hu : UniformZ w (fun v : Grid => P.ρ v.2) := hp.ρ_reg.uniform.pre_snd
  have hb : Bolt w N i (beat w i t) m b :=
    hf.times d.loom hu (fun _ => hp.ρ_reg.periodic)
  refine ⟨short w b, d.take hb, ?_⟩
  have hw := (Width2.of_uniform (hu.inv (fun v => (hp.bounds.ρ_unit v.2).exactPrice))).smul
    (first_err hb).neg
  simpa only [Pi.sub_apply, neg_sub, smul_sub, b, inv_smul_smul₀ (hp.ρ_pos _).ne'] using hw

variable [TransferTheory] [FilterTheory]

omit [PlaneTheory] in
theorem second_err (d : Drum w N i t) (hf : Bolt w N i (beat w i t) m f) :
    Width2 w w (dX (dX (short w (short w f))) - f) := by
  let g := short w f
  let h := dX (short w g)
  have hg := d.take hf
  have hh := (d.take hg).radial d.loom
  have w₁ := first_err hf
  have w₂ := first_err hg
  have eq : dX h - f = dX (h - g) + (dX g - f) := by
    funext v
    have eq : dX (h - g) v = dX h v - dX g v :=
      (hh.reg.holAt v).difZ_sub (hg.reg.holAt v) _
    rw [Pi.add_apply, eq, Pi.sub_apply, Pi.sub_apply, sub_add_sub_cancel]
  rw [eq]
  exact (w₂.dif _).add w₁

variable [GenericAPI.BoundTheory]

theorem inverse (d : Drum w N i t) (hp : P.Valid w)
    {q b σ : K} (hq : Price 0 q) (hb : Price 0 b) (hσ : Price 0 σ)
    (hf : Bolt w N i (beat w i t) m f) {p} (hprice : Price p f) :
    ∃ g r, Bolt w N i (beat w i t) m g ∧
      Bolt w N i (beat w i t) m r ∧ Width2 w w r ∧
      Price (p + w / 2) (act P q b σ g - f - r) := by
  let a := (-P.Φ)⁻¹ • f
  let g := short w (short w a)
  let r := (-P.Φ) • (dX (dX g) - a)
  have ha : Bolt w N i (beat w i t) m a := hf.const_mul d.loom _
  have hg : Bolt w N i (beat w i t) m g := d.take (d.take ha)
  refine ⟨g, r, hg, ?_, (Width2.const _).smul (d.second_err ha), ?_⟩
  · exact (((hg.radial d.loom).radial d.loom).sub d.loom ha).const_mul d.loom _
  · have Φ := hp.bounds.Φ
    have eq : r = (-P.Φ) • dX (dX g) - f := by
      unfold r a
      rw [smul_sub, smul_inv_smul₀ (neg_ne_zero.mpr Φ.ne)]
    have eq' : act P q b σ g - f - r = P.Φ • lower P q b σ g := by
      rw [eq, sub_sub_sub_cancel_right, neg_smul]
      funext v
      rw [Pi.sub_apply, act, Pi.neg_apply, Pi.smul_apply, smul_add, smul_neg,
        add_sub_cancel_left, Pi.smul_apply]
    rw [eq']
    have pa : Price p a := by
      simpa only [a, inv_neg, zero_add] using Φ.inv.price.neg.smul hprice
    have pg := price_short (d.take ha).reg.lifts (price_short ha.reg.lifts pa w) w
    exact (Φ.price.smul (lower_price hp hq hb hσ pg
      (d.price_S hg.toFabric pg) (hg.supp.span d.momentum))).mono (by karith [d.pos])

end Drum

end Fiddle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
