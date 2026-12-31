module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarRelay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SweepBrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationShuttle

/-!
# Handling whole packets

The fields have some conversion options. Near the screen we can go
into the cabin framework: encode/decode a `Flick` as a short signal,
convert between compact-width fields and parcels. We can assemble
and price packets, change settings, get problem data for a solve.
And on high packets we have stability under both fit correction
and taking the residual, including all boundary and control terms.

`BoxTheory`:
* `Weighing` at band settings
* `Handling` at stage and band settings
* `Radio.Tested` at radio settings
* `Radio.Service` on a high band
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Kin

variable [Request] [Design] [Block] [Loom]

/-! ## Weight accounting -/

structure Weighing (T : BandSpec) : Prop where
  weight {x} : x ∈ shell gate 1 →
    0 < T.weight x ∧ Price 0 (T.weight x) ∧ Price (-10*life) (T.weight x)⁻¹
  change {T' : BandSpec} : T'.OK → T.r ≤ T'.r → ∀ {x}, x ∈ shell gate 1 →
    Price 0 (T'.weight x / T.weight x)
  fee {x} : x ∈ shell gate 1 →
    0 < T.fee x ∧ Price 0 (T.fee x)⁻¹ ∧ Price 0 (kZ x / rhoDisk x / T.fee x)
  relax {T' : BandSpec} {v f} : T'.OK → T.r ≤ T'.r → Size T v f → Size T' v f
  weak {v f} : Size T v f → Weak (v - 10*life) f
  size {v f} : Weak v f → Size T v f

/-! ## Packet operations -/

/-- To pick out one flash in a periodic signal. -/
def trim (x : K) : K := K.smoothTransition (5 - x^2)

def soloTime {A : Type} [SMul K A] (S : Stage) (T : BandSpec) (f : K → A) (τ : K) : A :=
  trim (τ/T.N) • f ((S.G.vertex + τ/T.N) / ftn)

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A B : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A B] [AddCommGroup B] [Module ℝ B] [RepsCart $A B], $e)

structure Handling (S : Stage) (T : BandSpec) : Prop where
  make {f : Burden} :
    Parcel S T f.1 → CompactK S T f.2 →
    (∀ θ x, x ∈ shell gate 1 → (f.1 θ x).IsSymm) →
    InvtT f.1 (shell gate 1) → EvenK f.2 →
      Boxed S T f
  zero : Boxed S T 0
  add {f g} : Boxed S T f → Boxed S T g → Boxed S T (f + g)
  sub {f g} : Boxed S T f → Boxed S T g → Boxed S T (f - g)
  smul {f} : Boxed S T f → ∀ z : K, Boxed S T (z • f)
  relax {T' : BandSpec} {f} : T'.OK → T.Loosen T' → Boxed S T f → Boxed S T' f

  cabin {v f} : Size T v f → Kiosk.Cost (v - T.r) (innerB ftn S.Q f)
  inner {f} : Boxed S T f → CompactF S T (Kin.inner ftn S.Q f.1)
  innerF {f} : Boxed S T f → CompactF S T (Kin.innerF ftn S.Q f.1)
  wide {f} : Boxed S T f → Kiosk.Wide Kiosk.cycle S.w (Kiosk.here S.Q f)
  wideF {f} : Boxed S T f → Kiosk.Wide Kiosk.cycle S.w (innerB ftn S.Q f)
  parcel_unroll {g : Inn} : CompactF S T g → ShortF 3.9 g →
    Parcel S T (unroll S.Q g)
  inner_unroll (g : Inn) : ∀ x ∈ Kin.cabin, Kin.inner ftn S.Q (unroll S.Q g) x = g x
  short_unroll {g : Inn} {r} : ShortF r g → ∀ x ∈ shell gate 1,
    r*ftn/2 ≤ AxK.srad x → ∀ θ, unroll S.Q g θ x = 0
  outerF {g : Inn} : CompactF S T g → ShortF 3.9 g → Parcel S T (Kin.outerF ftn S.Q g)

  solo : ∀shape A, ∀ {f : K → A},
    Flick S T f → Lifts f → T.string (soloTime S T f)
  flick : ∀shape A, ∀ {b f : K → A},
    T.string b → Lifts b → Lifts f → PerK Kiosk.cycle f →
    (∀ u, |ftn*u - S.G.vertex| ≤ 2 → f u = b (T.N * (ftn*u - S.G.vertex))) →
      Flick S T f

  divide {H G : LabTen} :
    Parcel S T H →
    (∀ θ x, x ∈ shell gate 1 → H θ x = kZ x ^ 4 • G θ x) →
    (∀ θ t (n : KS2), HolAt (fun z : K => G θ (ktx t ((1 + z) • n.val))) 0) →
      (∃ J, Parcel S T J ∧ ∀ θ x, x ∈ shell gate 1 → J θ x = G θ x) ∧
      (∀ v, (∀ θ x, x ∈ shell gate 1 → Price v (H θ x)) →
        ∀ θ x, x ∈ shell gate 1 → Price (v - 8*life) (G θ x))

variable [Tidy] [Solo] [Kiosk.Feedback]

namespace Radio

variable (R : Radio)

def brace (h : Burden) : Pair := dBrace R.q R.station (Kiosk.here R.Q h)

def fix (h : Burden) : Burden := (unroll R.Q (R.brace h).1, 0)

def spread (H : LabTen) : LabTen := fun θ x =>
  (2 * Ext.EE.Spot.vol (R.g θ) x / rhoDisk x ^ 2) • Ext.EE.raise (R.g θ x)⁻¹ (H θ x)

def range : Range := spanRange R.q R.k R.P R.Q

structure Clear (t : K) (q : ℝ) : Prop where
  scan : Kiosk.Scan t q R.station
  sig : Kiosk.SigScan R.panel R.χ t q

/-! ## Readiness of a radio -/

structure Tested : Prop where
  axes : R.baton.Q = R.Q
  cast : Cast R.q R.k R.P R.reg R.baton R.act
  picture : Picture R.q R.range 13 R.reg R.baton R.act
  valid : R.range.Valid 13
  quiet : Kiosk.Quiet R.panel R.σ R.Q R.state R.χ
  payload : Payload R.stage R.reg R.g R.q
  stage : R.stage.OK

  full : R.range.Full 13 0 R.g
  knows : R.range.Knows 0 R.state.2
  det (θ x) : x ∈ shell gate 1 → ExactPrice 0 (R.g θ x).det
  inv : R.range.Full 13 0 (fun θ x => (R.g θ x)⁻¹)
  vol : R.range.Full 13 0 (fun θ => Ext.EE.Spot.vol (R.g θ))
  rhoD (i) : R.range.Full 13 (-(s 409 : ℝ)) (fun θ x => rhoDisk x • D R.σ.ν i R.g θ x)
  expand {T : BandSpec} {H} : T.OK → Parcel R.stage T H → Parcel R.stage T (R.spread H)

  lapse : Price (lumen/4) (Screen.lapse R.reg - 1)
  omega : Price 0 R.baton.omega
  reliable : Reliable R.q Kiosk.cycle R.station
  near : Kiosk.Cost (lumen/4) (R.station - restPair R.q)
  yaw : Kiosk.Yaw R.P.p R.station
  clear (t) : R.Clear t (s 410 - life)
  clear' (t) : R.Clear t (Hear.scanWidth R.P t)
  lower (t) : -life ≤ Hear.scanWidth R.P t

  clean_iff {h} : dDrive R.σ h = 0 →
    (CleanVar R.σ.ν R.g h ↔ coef 1 h = 0 ∧ coef 2 h = 0 ∧
      ∀ θ x, Ext.EE.pair (coef 0 R.g θ x)⁻¹ (coef 3 h θ x) = 0)
  price_drive {v} {h : LabTen} :
    (∀ θ x, x ∈ shell 1 1 → Price v (h θ x)) → ∀ θ x, Price v (dDrive R.σ h θ x)
  fixed_zero : R.Fixed 0
  fixed_add {h k} : R.Fixed h → R.Fixed k → R.Fixed (h + k)

/-! ## High operation -/

structure Service (T : BandSpec) : Prop where
  boxed_fix {h} : Boxed R.stage T h → Boxed R.stage T (R.fix h)
  inner_fix (h) : Same (Kiosk.here R.Q (R.fix h)) ((R.brace h).1, 0)
  fits_fix (h) : R.Fits (h + R.fix h)
  tangent_off {h r} :
    Boxed R.stage T h → R.Fits h → r < 1 →
    (∀ θ x, x ∈ shell r 1 → h.1 θ x = 0) →
      R.Tangent h ∧ dmom R.σ R.g h.1 = 0 ∧ dDrive R.σ h.1 = 0
  boxed_bare {h} : Boxed R.stage T h → R.Tangent h → Boxed R.stage T (R.bare h)
  boxed_op {h} : Boxed R.stage T h → R.Tangent h → Boxed R.stage T (R.op h)
  tiny {h v} : Boxed R.stage T h → Weak (v - 10*life) h → Weak (v + life) (R.op h - R.bare h)

  charge {f} : Boxed R.stage T f →
    Flick R.stage T (timeCharge R.station (innerB ftn R.Q f)) ∧
    Flick R.stage T (axisCharge R.station (innerB ftn R.Q f))
  charge_rest {f} : Boxed R.stage T f →
    Flick R.stage T (timeCharge (restPair R.q) (innerB ftn R.Q f)) ∧
    Flick R.stage T (axisCharge (restPair R.q) (innerB ftn R.Q f))
  patch {D} : Kiosk.Wanted R.panel D → CompactF R.stage T D →
    CompactF R.stage T (Kiosk.patch R.panel R.station D).1 ∧
    CompactK R.stage T (Kiosk.patch R.panel R.station D).2

end Radio

class BoxTheory : Prop where
  weighing {T : BandSpec} : T.OK → Weighing T
  handling {S : Stage} {T : BandSpec} : S.OK → T.OK → S.Q.det = 1 → Handling S T
  tested {R : Radio} : R.OK → R.Tested
  service {R : Radio} {T : BandSpec} : R.OK → T.OK → T.lower → R.Service T

namespace BandSpec.OK
export BoxTheory (weighing)
end BandSpec.OK

namespace Stage.OK
export BoxTheory (handling)
end Stage.OK

namespace Radio.OK
export BoxTheory (tested service)

theorem handling [BoxTheory] {R : Radio} {T : BandSpec} (hr : R.OK) (ht : T.OK) :
    Handling R.stage T :=
  hr.tested.stage.handling ht hr.tested.quiet.axes.2
end Radio.OK

/-! ## Size algebra -/

omit [Tidy] [Solo] [Kiosk.Feedback]

variable {T : BandSpec} {U : Set (KV 4)} {v v' : ℝ} {f g : Burden}

theorem Weak.zero : Weak v 0 :=
  ⟨fun _ _ _ => Price.zero, fun _ => Price.zero⟩

theorem Weak.add (hf : Weak v f) (hg : Weak v g) : Weak v (f + g) :=
  ⟨fun θ x hx => (hf.bulk θ x hx).add (hg.bulk θ x hx), fun p => (hf.screen p).add (hg.screen p)⟩

theorem Weak.neg (hf : Weak v f) : Weak v (-f) :=
  ⟨fun θ x hx => (hf.bulk θ x hx).neg, fun p => (hf.screen p).neg⟩

theorem Weak.sub (hf : Weak v f) (hg : Weak v g) : Weak v (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem Weak.mono (hf : Weak v f) (h : v' ≤ v) : Weak v' f :=
  ⟨fun θ x hx => (hf.bulk θ x hx).mono h, fun p => (hf.screen p).mono h⟩

theorem SizeOn.zero : SizeOn T v 0 U :=
  ⟨fun _ _ _ => by change Price _ (_ • (0 : KMat 4 4)); rw [smul_zero]; exact Price.zero,
    by rw [Prod.snd_zero, smul_zero]; exact fun _ => Price.zero⟩

theorem SizeOn.add (hf : SizeOn T v f U) (hg : SizeOn T v g U) : SizeOn T v (f + g) U := by
  constructor
  · intro θ x hx
    rw [Prod.fst_add, Pi.add_apply, Pi.add_apply, smul_add]
    exact (hf.bulk θ x hx).add (hg.bulk θ x hx)
  · rw [Prod.snd_add, smul_add]
    exact fun p => (hf.screen p).add (hg.screen p)

theorem SizeOn.neg (hf : SizeOn T v f U) : SizeOn T v (-f) U := by
  constructor
  · intro θ x hx
    rw [Prod.fst_neg, Pi.neg_apply, Pi.neg_apply, smul_neg]
    exact (hf.bulk θ x hx).neg
  · rw [Prod.snd_neg, smul_neg]
    exact fun p => (hf.screen p).neg

theorem SizeOn.sub (hf : SizeOn T v f U) (hg : SizeOn T v g U) : SizeOn T v (f - g) U := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem SizeOn.mono (hf : SizeOn T v f U) (h : v' ≤ v) : SizeOn T v' f U :=
  ⟨fun θ x hx => (hf.bulk θ x hx).mono h, fun p => (hf.screen p).mono h⟩

/-! ## Further operations -/

variable {S : Stage}

theorem Handling.widen (H : Handling S T) {j β} (hj : T.j ≤ j) (hb : T.β ≤ β)
    (hok : (T.widen j β).OK) : Boxed S T f → Boxed S (T.widen j β) f :=
  H.relax hok ⟨le_rfl, le_rfl, hj, sub_le_sub hb le_rfl, fun e => ⟨e, le_rfl⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
