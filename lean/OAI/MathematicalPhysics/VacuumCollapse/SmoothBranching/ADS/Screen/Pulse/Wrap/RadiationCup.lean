module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarWidthTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.RadiationBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Time
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Packet clock and fees

Parts of BoxTheory. We will pass high packets through the cabin framework
including its fit and compatibility corrections. Here we prepare for that.

* Prices for the high weighting.
* `soloTime`: encoding a periodic flash as a short signal, with exact
  price support (no loss).
* Propagating flash **and** band by testing on the circle.

# Cabin to parcel

The cabin is where we do two-way conversion. The scales overlap here very
widely, but we are at an endpoint, not somewhere in the short neck range.
The only *through* issue locally is the little spatial halo at the edge.

Here we go from cabin packets to a slip and hence to a parcel. To check
the close-field criterion in mixed polar variables we use joint holomorphy
from separate holomorphy. We cut a periodic clock unambiguously in the
empty epochs and obtain exact band and support. Conversely we extract
compact fields, and finally we
check the wall division rule and the remaining handling API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wrap

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open scoped KArith

section
open ZoomCalc Wave Wave.Lab Kin
open scoped FastAdd

/-! ## Fees -/

section
variable [Request] [Design] [Block] {T : BandSpec}

theorem rates (ht : T.OK) :
    s 459 ≤ T.l ∧ T.l ≤ T.h ∧ T.h ≤ T.r ∧ T.r < life := by
  have eu := ht.top; unfold pitchExp at eu
  price [ht.narrow, ht.span, ht.freq, ht.high, eu]

theorem size_N (T : BandSpec) : 0 < T.N ∧ ExactPrice (-T.r) T.N := by
  unfold BandSpec.N
  zprice +sign []

theorem mass_pos : 0 < ftn := by zprice +sign []

end

section
variable [Request] [Design] [Block] {T : BandSpec} {x : KV 4}

theorem zr (hx : x ∈ shell gate 1) :
    0 < rhoDisk x ∧ Price 0 (rhoDisk x) ∧ Low life (rhoDisk x) ∧
    0 ≤ kZ x ∧ Price 0 (kZ x) := by
  have hh : 0 ≤ kZ x := by
    rw [← kTube_iff]
    change space x ⬝ᵥ space x ≤ 1
    rw [← krad_sq]
    karith [hx.2 * krad_nonneg (space x), hx.2]
  refine ⟨?_, ?_, ?_, hh, ?_⟩
  · unfold rhoDisk; zprice +sign [hx.1]
  · unfold rhoDisk; zprice +sign [hx.1,hx.2]
  · unfold rhoDisk; zprice +sign [hx.1]
  · rw [kZ, KSph.factor, ← krad_sq]
    zprice +sign []

theorem weight (ht : T.OK) (hx : x ∈ shell gate 1) :
    0 < T.weight x ∧ Price 0 (T.weight x) ∧ Price (-10*life) (T.weight x)⁻¹ := by
  unfold BandSpec.weight
  zprice +sign [rates ht, zr hx, size_N T]

theorem fee (T : BandSpec) (hx : x ∈ shell gate 1) :
    0 < T.fee x ∧ Price 0 (T.fee x)⁻¹ ∧ Price 0 (kZ x / rhoDisk x / T.fee x) := by
  unfold BandSpec.fee BandSpec.sx
  zprice +sign [zr hx, size_N T]

theorem change_weight {T' : BandSpec} (e : T.r ≤ T'.r) (hx : x ∈ shell gate 1) :
    Price 0 (T'.weight x / T.weight x) := by
  unfold BandSpec.weight
  zprice +sign [zr hx, size_N T, size_N T', e]

end

theorem screenPrice [Request] [Design] [Block] (T : BandSpec) {a : Dials} {v : ℝ} :
    Kiosk.CostK v (T.N⁻¹ • a) ↔ Kiosk.CostK (v - T.r) a := by
  refine forall_congr' fun p => ?_
  change Price _ (T.N⁻¹ • readK a p) ↔ _
  zprice [size_N T]

theorem weighing [Request] [Design] [Block] [Loom] {T : BandSpec} (ht : T.OK) : Weighing T where
  weight := weight ht
  change _ e := fun {_} hx => change_weight e hx
  fee := fee _
  relax {T' _ _} _ e hf := by
    constructor
    · intro θ x hx
      zprice [hf.bulk θ x hx, change_weight e hx, weight ht hx]
    · exact (screenPrice T').mpr (fun p => ((screenPrice T).mp hf.screen p).mono (by price [e]))
  weak hf := by
    constructor
    · intro θ x hx
      zprice [hf.bulk θ x hx, weight ht hx]
    · exact fun p => ((screenPrice T).mp hf.screen p).mono (by price [rates ht])
  size hf := by
    constructor
    · intro θ x hx
      zprice [hf.bulk θ x hx, weight ht hx]
    · exact (screenPrice T).mpr fun p => (hf.screen p).mono (by price [rates ht])

/-! ## Running the clock -/

theorem trim_one [Request] [Design] [Block] {x : K} (hx : |x| ≤ 2) : trim x = 1 := by
  have ⟨a,b⟩ := abs_le.mp hx
  exact K.smoothTransition.one_of_one_le (by karith [a * b])

variable [Request] [Design] [Block] [Loom]
  {S : Stage} {T : BandSpec}
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem no_repeat (ht : T.OK) {u : K} (ha : |ftn*u - S.G.vertex| ≤ 2.5) (hu : flash S T u) :
    Price (-T.β) (T.N * (ftn*u - S.G.vertex)) := by
  obtain ⟨j,hj,h⟩ := hu
  have small : |ftn*u - S.G.vertex - K.pi*j| < 0.2 := by
    zprice +sign [rates ht, ht.buffer.2, size_N T, h]
  have ⟨al,ar⟩ := abs_le.mp ha
  have ⟨bl,br⟩ := abs_lt.mp small
  rcases lt_trichotomy j 0 with hj'|rfl|hj'
  · exfalso
    karith [(hj.add_one_le IntK.zero hj') * K.pi_pos, pi_bounds.1, al, br]
  · rwa [mul_zero, sub_zero] at h
  · exfalso
    karith [(IntK.zero.add_one_le hj hj') * K.pi_pos, pi_bounds.1, ar, bl]

theorem solo_support (ht : T.OK) {f : K → A} (hf : Flick S T f)
    (τ) (hn : soloTime S T f τ ≠ 0) : Price (-T.β) τ := by
  have hr : flash S T ((S.G.vertex + τ / T.N) / ftn) := by
    by_contra h
    exact hn (by rw [soloTime, hf.support _ h, smul_zero])
  have ha : |τ / T.N| ≤ 2.5 := by
    by_contra! h
    exact hn (by
      rw [soloTime, trim, K.smoothTransition.zero_of_nonpos, zero_smul]
      rcases lt_abs.mp h with h|h <;> karith [h, h*h])
  have e : ftn * ((S.G.vertex + τ / T.N) / ftn) - S.G.vertex = τ / T.N := by
    rw [mul_div_cancel₀ _ mass_pos.ne', add_sub_cancel_left]
  have := no_repeat ht (by simpa only [e]) hr
  rwa [e, mul_div_cancel₀ _ (size_N T).1.ne'] at this

section
variable {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
  [IntegrationTheory] [TimeTheory] [GenericTheory]

theorem solo (ht : T.OK) {f : K → A} (hf : Flick S T f) (lf : Lifts f) :
    T.string (soloTime S T f) := by
  have ls : Lifts (soloTime S T f) := by
    have e : Lifts (fun τ => τ / T.N) :=
      .div .id (.const _) (fun _ _ => (size_N T).1.ne')
    refine .smul (.smoothTransition (.sub (.const _) (e.pow 2))) ?_
    exact lf.comp (.div (.add (.const _) e) (.const _) (fun _ _ => mass_pos.ne')) (fun _ _ => trivial)
  refine ⟨TimeBand.of_local (p := -T.r) ls (by price [rates ht])
    (fun _ => by price [rates ht]) (fun τ => ?_), solo_support ht hf⟩
  by_cases h : High (-T.r) τ
  · have b := (hf.band.shift (S.G.vertex / ftn)).rebase (T.r - life)
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at b
    refine ⟨_, b, fun u hu => ?_⟩
    rw [kBall_eq_disc] at hu
    have hu' : High (-T.r) u := by zprice [hu, h]
    rw [soloTime, trim_one (by zprice +sign [hu', size_N T]), one_smul]
    rw [mon_sub, BandSpec.N, mon_neg, div_inv_eq_mul]
    unfold ftn; congr 1; ring
  · refine ⟨_, TimeBand.zero, fun u hu => ?_⟩
    rw [kBall_eq_disc] at hu
    by_contra hn
    exact h (by zprice [hu, solo_support ht hf u hn, rates ht, ht.buffer.2])

theorem flick (ht : T.OK) {b f : K → A} (hb : T.string b) (lf : Lifts f)
    (per : PerK Kiosk.cycle f)
    (matchHome : ∀ u, |ftn*u - S.G.vertex| ≤ 2 → f u = b (T.N * (ftn*u - S.G.vertex))) :
    Flick S T f := by
  have local_eq (t : K) : ∃ j, IntK j ∧ ∀ u ∈ kBall (-life) t,
      f u = b (T.N * (ftn*u - S.G.vertex - K.pi*j)) := by
    obtain ⟨j,hj,h⟩ := K.exists_reduce_pi (ftn*t - S.G.vertex)
    refine ⟨_, hj, fun u hu => ?_⟩
    rw [kBall_eq_disc] at hu
    have small : |ftn*(u-t)| ≤ 0.1 := by zprice +sign [hu]
    have a := abs_le.mp h
    have bnd := abs_le.mp small
    have e : ftn*(u + Kiosk.cycle * (-j)) - S.G.vertex =
        ftn*u - S.G.vertex - K.pi*j := by
      rw [mul_add, ← mul_assoc, Kiosk.cycle, mul_div_cancel₀ _ mass_pos.ne']
      karith
    rw [← per _ _ hj.neg, matchHome, e]
    rw [e]
    exact abs_le.mpr ⟨by karith [a.1, bnd.1, pi_bounds.2], by karith [a.2,bnd.2,pi_bounds.2]⟩
  constructor
  · refine TimeBand.of_local (p := -life) lf (by price [rates ht])
      (fun _ => by price [rates ht]) (fun t => ?_)
    obtain ⟨j,_,e⟩ := local_eq t
    have h := (hb.band.shift (T.N * (-S.G.vertex - K.pi*j))).rebase (life - T.r)
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at h
    refine ⟨_, h, fun u hu => ?_⟩
    rw [e u hu, mon_sub, BandSpec.N, mon_neg]
    unfold ftn; congr 1; ring
  · intro t hn
    obtain ⟨j,hj,e⟩ := local_eq t
    rw [e t (by rw [kBall_eq_disc]; exact by zprice [sub_self t])]
    by_contra h
    exact hn ⟨j,hj,hb.support _ h⟩

end

/-! ## Propagating the pulse through tests -/

open Kiosk

/-- The narrowest query need only go one price unit below the band. -/
def bottom (T : BandSpec) : ℝ := T.l - life - 1

/-- Ask slightly below the band on support, top of band elsewhere. -/
def Probe (S : Stage) (T : BandSpec) (q : K → ℝ) : Prop := by
  classical
  exact ∃ r, bottom T < r ∧ r < T.l - life ∧
    q = fun u => if u ∈ {t | flash S T t} then r else T.h - life

theorem Probe.bounds {q : K → ℝ} (hq : Probe S T q) (ht : T.OK) (u : K) :
    s 410 - life ≤ q u ∧ q u ≤ 0 := by
  rcases hq with ⟨r,hl,hr,rfl⟩
  unfold bottom at hl
  dsimp only
  split <;> price [rates ht, hl, hr]

variable [TimeTestTheory]

theorem flick_iff {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
    (ht : T.OK) (lo : T.lower) {f : K → A} (lf : Lifts f) (per : PerK cycle f) :
    Flick S T f ↔ (∀ t, Hol f (disc (T.h - life) t)) ∧
      ∀ q, Probe S T q → Hollow cycle q f := by
  let E := {t | flash S T t}
  have hE (t j : K) (hj : IntK j) (h : t ∈ E) : t + cycle*j ∈ E := by
    obtain ⟨k,hk,h⟩ := h
    refine ⟨j+k,hj.add hk,?_⟩
    rw [mul_add, ← mul_assoc, cycle, mul_div_cancel₀ _ mass_pos.ne']
    convert h using 1
    karith
  have thick (t u : K) (h : High (bottom T) (u-t)) (he : t ∈ E) : u ∈ E := by
    obtain ⟨k,hk,hp⟩ := he
    refine ⟨_, hk, ?_⟩
    have hg : Price (-T.β) (T.N * (ftn*(u-t))) := by
      unfold bottom at h
      zprice [ht.narrow, h, size_N T, ht.buffer.1]
    convert hp.add hg using 1
    karith
  have key := test_per_iff (l := T.l - life) (h := T.h - life) (a := bottom T)
    (by zprice +sign []) (by unfold bottom; zprice [rates ht])
    (by unfold bottom; karith) (by price [rates ht]) hE thick lf per
  simp only [TimeHol, kBall_eq_disc] at key
  constructor
  · intro hf
    have wh : ∀ t, Hol f (disc (T.h - life) t) :=
      fun t => by rw [← kBall_eq_disc]; exact hf.band.hol t
    refine ⟨wh, ?_⟩
    rintro _ ⟨r,hl,hr,rfl⟩ φ hφ
    exact (key wh).mpr ⟨hf.band.gap lo,hf.support⟩ r hl hr φ hφ.lifts hφ.per hφ.hol
  · rintro ⟨wh,tests⟩
    obtain ⟨hg,supp⟩ := (key wh).mp fun r hl hr φ l p w =>
      tests _ ⟨r,hl,hr,rfl⟩ φ ⟨p,l,w⟩
    exact ⟨⟨fun _ => hg, fun t => by rw [kBall_eq_disc]; exact wh t⟩, supp⟩

omit [TimeTestTheory] [Loom] in
theorem cabin_clock {u : K} {y : KV 3} (hy : ktx u y ∈ cabin) (t : K) : ktx t y ∈ cabin := by
  simpa [cabin, AxK.srad] using hy

section
variable {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
  {g : KV 4 → A}

theorem slice (ht : T.OK) (lo : T.lower) (w : WideF cycle S.w g)
    (y : KV 3) (hy : ktx 0 y ∈ cabin) :
    Flick S T (fun u => g (ktx u y)) ↔
      (∀ t, Hol (fun u => g (ktx u y)) (disc (T.h - life) t)) ∧
      ∀ q, Probe S T q → Hollow cycle q (fun u => g (ktx u y)) := by
  apply flick_iff ht lo
  · refine w.reg.liftsOn.comp ?_ (fun u _ => cabin_clock hy u)
    exact (lifts_ktx 3).comp (.pair .id (.const y)) (fun _ _ => trivial)
  · intro u j hj
    simpa [AxK.shiftT] using w.per _ (cabin_clock hy u) j hj

theorem hollowF (ht : T.OK) (lo : T.lower) (h : CompactF S T g) (q) (hq : Probe S T q) :
    HollowF cycle q g :=
  fun y hy => ((slice ht lo h.wide y hy).mp (h.flick y hy)).2 q hq

omit [TimeTestTheory] [AddCommGroup B] [Module ℝ B] [RepsCart A B] in
theorem scanF (h : CompactF S T g) (t) : ScanF t (T.h - life) g := by
  intro y hy
  rw [← kBall_eq_disc]
  exact (h.flick y (cabin_clock hy 0)).band.hol t

end

theorem sliceK (ht : T.OK) (lo : T.lower) {a} (w : WideK cycle S.w a) (n) :
    Flick S T (fun u => readK a (u,n)) ↔
      (∀ t, Hol (fun u => readK a (u,n)) (disc (T.h - life) t)) ∧
      ∀ q, Probe S T q → Hollow cycle q (fun u => readK a (u,n)) := by
  apply flick_iff ht lo
  · exact w.reg.liftsOn.comp (.pair .id (.const n)) (fun _ _ => trivial)
  · intro u j hj
    exact congrArg (Knob.point n) (w.per u j hj)

structure Film (S : Stage) (T : BandSpec) (c : Pair) : Prop where
  bulk : CompactF S T c.1
  screen : CompactK S T c.2

namespace Film

variable {c : Pair}

theorem hollow (h : Film S T c) (ht : T.OK) (lo : T.lower) (q) (hq : Probe S T q) :
    HollowPair cycle q c :=
  ⟨hollowF ht lo h.bulk q hq,
    fun n => ((sliceK ht lo h.screen.wide n).mp (h.screen.flick n)).2 q hq⟩

omit [TimeTestTheory] in
theorem scan (h : Film S T c) (t) : Scan t (T.h - life) c :=
  ⟨scanF h.bulk t, fun n => by rw [← kBall_eq_disc]; exact (h.screen.flick n).band.hol t⟩

omit [TimeTestTheory] in
theorem yaw (h : Film S T c) : Yaw S.P.p c := ⟨h.bulk.yaw, h.screen.yaw⟩

theorem expose (ht : T.OK) (lo : T.lower) (w : Wide cycle S.w c) (y : Yaw S.P.p c)
    (sc : ∀ t, Scan t (T.h - life) c)
    (hh : ∀ q, Probe S T q → HollowPair cycle q c) :
    Film S T c :=
  ⟨⟨w.bulk, y.bulk, fun z hz => (slice ht lo w.bulk z hz).mpr
      ⟨fun t => (sc t).bulk z (cabin_clock hz t), fun q hq => (hh q hq).bulk z hz⟩⟩,
   ⟨w.screen, y.screen, fun n => (sliceK ht lo w.screen n).mpr
      ⟨fun t => (sc t).screen n, fun q hq => (hh q hq).screen n⟩⟩⟩

end Film

omit [TimeTestTheory] [Loom] in
theorem scan_mono {u p q c} (hs : Scan u p c) (e : p ≤ q) : Scan u q c :=
  ⟨fun y hy => (hs.bulk y hy).mono (disc_anti e), fun n => (hs.screen n).mono (disc_anti e)⟩

section

variable {p : Pilot} {c h : Pair} (ht : T.OK) (lo : T.lower)
  (b : DBraceAt p cycle c h)
  (sc : ∀ t, Scan t (s 410 - life) c) (hh : Film S T h)
include ht lo b sc hh

theorem brace (ew : p.width = S.w) (w : 0 ≤ p.width) (a : 0 ≤ S.P.p)
    (yc : Yaw S.P.p c) : Film S T (dBrace p c h) := by
  apply Film.expose ht lo
  · rw [← ew]
    exact b.wide
  · exact b.yaw a yc hh.yaw
  · exact fun t => b.scan (scan_mono (sc t) (by price [rates ht])) (hh.scan t)
  · exact fun q hq => b.hollow (fun t => (hq.bounds ht t).2.trans w)
      (fun t => scan_mono (sc t) (hq.bounds ht t).1) (hh.hollow ht lo q hq)

theorem charges (w : 0 ≤ p.width) :
    Flick S T (timeCharge c h) ∧ Flick S T (axisCharge c h) := by
  have scd := fun t => b.scan_charge (scan_mono (sc t) (by price [rates ht])) (hh.scan t)
  have hol := fun q (hq : Probe S T q) => b.hollow_charge
    (fun t => (hq.bounds ht t).2.trans w)
    (fun t => scan_mono (sc t) (hq.bounds ht t).1) (hh.hollow ht lo q hq)
  exact ⟨(flick_iff ht lo b.lifts_charge.1 b.per_charge.1).mpr
      ⟨fun t => (scd t).1, fun q hq => (hol q hq).1⟩,
    (flick_iff ht lo b.lifts_charge.2 b.per_charge.2).mpr
      ⟨fun t => (scd t).2, fun q hq => (hol q hq).2⟩⟩

end

section
variable [Feedback] {N : Panel} {c : Pair} {χ : Signal}
  (ht : T.OK) (lo : T.lower)
  (w : N.q.width = S.w) (a : 0 ≤ S.P.p)
  (sc : ∀ t, Scan t (s 410 - life) c)
  (sig : ∀ t, SigScan N χ t (s 410 - life)) (yc : Yaw S.P.p c)

omit [Loom] [Feedback] [TimeTestTheory] in
theorem sig_mono {u p q} (hs : SigScan N χ u p) (e : p ≤ q) : SigScan N χ u q :=
  let e' := add_le_add (le_refl life) e
  ⟨hs.1.mono (disc_anti e'), fun M he i => (hs.2 M he i).mono (disc_anti e')⟩

include ht lo w a sc sig yc

theorem differential {h} (b : Differential N c χ h) (hh : Film S T h) :
    Film S T (dImpulse N c χ h) := by
  have e : s 410 - life ≤ T.h - life := by price [rates ht]
  apply Film.expose ht lo
  · rw [← w]; exact b.wide
  · exact b.yaw a yc hh.yaw
  · exact fun t => b.scan (by price [e]) (by price [rates ht]) (sig_mono (sig t) e)
      (scan_mono (sc t) e) (hh.scan t)
  · intro q hq
    refine b.hollow ?_ (hh.hollow ht lo q hq)
    intro t
    obtain ⟨l,r⟩ := hq.bounds ht t
    exact ⟨by price [l],r,sig_mono (sig t) l,scan_mono (sc t) l⟩

theorem repair {D} (b : Repair N c D) (hc : CompactF S T D) :
    Film S T (patch N c D) := by
  have e : s 410 - life ≤ T.h - life := by price [rates ht]
  have sz (t) : SigScan N 0 t (s 410 - life) := ⟨.const _, (sig t).2⟩
  apply Film.expose ht lo
  · rw [← w]; exact b.wide
  · exact b.yaw a yc hc.yaw
  · exact fun t => b.scan (by price [e]) (by price [rates ht]) (sig_mono (sz t) e)
      (scan_mono (sc t) e) (scanF hc t)
  · intro q hq
    refine b.hollow ?_ (hollowF ht lo hc q hq)
    intro t
    obtain ⟨l,r⟩ := hq.bounds ht t
    exact ⟨by price [l],r,sig_mono (sz t) l,scan_mono (sc t) l⟩

end

/-! ## Linear operations -/

omit [TimeTestTheory]
variable {f g : K → A} {a b : Dials} {T' : BandSpec}

theorem flick_zero : Flick S T (fun _ => (0 : A)) := ⟨.zero, fun _ _ => rfl⟩

theorem flick_add (hf : Flick S T f) (hg : Flick S T g) :
    Flick S T (fun t => f t + g t) :=
  ⟨hf.band.add hg.band, fun t ht => by rw [hf.support t ht,hg.support t ht,add_zero]⟩

theorem flick_smul (z : K) (hf : Flick S T f) : Flick S T (fun t => z • f t) :=
  ⟨hf.band.const_smul z, fun t ht => by rw [hf.support t ht,smul_zero]⟩

theorem flick_relax (e : T.Loosen T') (hf : Flick S T f) : Flick S T' f := by
  constructor
  · exact hf.band.mono (sub_le_sub e.width le_rfl)
      (fun l => ⟨(e.gap l).1, sub_le_sub (e.gap l).2 le_rfl⟩)
  · intro t ht
    apply hf.support
    rintro ⟨j,hj,hp⟩
    refine ht ⟨_,hj,?_⟩
    zprice [e.buffer, hp, size_N T, size_N T']

theorem compact_zero : CompactK S T 0 :=
  ⟨⟨.const 0,fun _ _ _ => rfl,fun _ _ => .const 0⟩, fun _ _ => .const 0, fun _ => flick_zero⟩

theorem compact_add (ha : CompactK S T a) (hb : CompactK S T b) : CompactK S T (a+b) :=
  ⟨⟨ha.wide.reg.add hb.wide.reg,
      fun t j e => congrArg₂ (· + ·) (ha.wide.per t j e) (hb.wide.per t j e),
      fun t n => (ha.wide.scan t n).add (hb.wide.scan t n)⟩,
    fun t n => (ha.yaw t n).add (hb.yaw t n),
    fun n => flick_add (ha.flick n) (hb.flick n)⟩

theorem compact_smul (z : K) (ha : CompactK S T a) : CompactK S T (z • a) :=
  ⟨⟨(RegularZ.const z).smul ha.wide.reg, fun t j e => congrArg (z • ·) (ha.wide.per t j e),
      fun t n => (Hol.const z).smul (ha.wide.scan t n)⟩,
    fun t n => (Hol.const z).smul (ha.yaw t n), fun n => flick_smul z (ha.flick n)⟩

theorem compact_relax (e : T.Loosen T') (ha : CompactK S T a) : CompactK S T' a :=
  ⟨ha.wide, ha.yaw, fun n => flick_relax e (ha.flick n)⟩

end

open ZoomCalc Wave Wave.Lab Kin Kiosk
open scoped Matrix FastAdd

theorem kspr [Zoom] (x : KV 4) : AxK.srad x = krad (ksp x) :=
  K.sqrt_eq (krad_nonneg _) (krad_sq _)

variable [Request] [Design] [Block] [Loom]

/-! ## Geometry of the cup -/

structure Cup (S : Stage) (T : BandSpec) : Prop where
  stage : S.OK
  band : T.OK
  seat : Seating ftn S.Q

@[expose] def nozzle (S : Stage) (u r : K) (n : KS2) : KV 4 :=
  ktx u (r • (S.Qᵀ *ᵥ n.val))

@[expose] def headroom (w : ℝ) (r : K) : Prop :=
  3 ≤ r ∨ r ∈ disc w 3

variable {S : Stage} {T : BandSpec}

namespace Cup

variable (C : Cup S T)
include C

theorem room : 2 ≤ S.w ∧ 0 ≤ S.P.p ∧ S.P.p ≤ S.w := by
  obtain ⟨_, _, hv⟩ := C.stage.good.valid
  price [hv.tier.1,hv.tier.2,C.stage.good.width.1]

theorem rotor (n : KS2) : S.Qᵀ *ᵥ n.val ∈ {z | z ⬝ᵥ z = 1} := by
  change (S.Qᵀ *ᵥ n.val) ⬝ᵥ (S.Qᵀ *ᵥ n.val) = 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.transpose_transpose,
    mul_eq_one_comm.mp C.seat.axes.1, Matrix.one_mulVec]
  exact n.property

theorem radius {r : K} (hr : 0 ≤ r) (u n) :
    AxK.srad (nozzle S u r n) = r := by
  rw [kspr]
  rw [nozzle, ksp_ktx, krad_smul, abs_of_nonneg hr,
    show krad _ = 1 from KSph.krad_val (n:=2) ⟨_, C.rotor n⟩, mul_one]

theorem inCup {r : K} (hl : 3 ≤ r) (hh : r ≤ 4) (u n) : nozzle S u r n ∈ cabin := by
  change AxK.srad (nozzle S u r n) ∈ Set.Icc 3 4
  rw [C.radius (by karith [hl])]
  exact ⟨hl,hh⟩

theorem radialMove {r r' : K} (h : r' ∈ disc S.w r) (u n) :
    nozzle S u r' n ∈ kBall S.w (nozzle S u r n) := by
  rw [kBall_eq_disc]
  change High _ _
  rw [nozzle, nozzle, ← ktx_sub, ← sub_smul]
  refine High.ktx (by rw [sub_self]; exact .zero) ?_
  zprice [h, show ExactPrice 0 (S.Qᵀ *ᵥ n.val) from KSph.exactPrice_val (n:=2) ⟨_,C.rotor n⟩]

theorem angularMove [BridgeTheory] {r : K} (hr : Price 0 r) (u)
    {n n' : KS2} (h : n' ∈ kBall S.w n) :
    nozzle S u r n' ∈ kBall S.w (nozzle S u r n) := by
  rw [kBall_eq_disc]
  change High _ _
  rw [nozzle,nozzle, ← ktx_sub, ← smul_sub, ← Matrix.mulVec_sub]
  refine High.ktx (by rw [sub_self]; exact .zero) ?_
  zprice [hr, (transfer C.seat).axes_price, show High S.w (n'.val - n.val) from h]

theorem halo {r : K} (hl : headroom S.w r) (hh : r ≤ 4) (u n) :
    nozzle S u r n ∈ kThick S.w cabin := by
  rcases hl with h|h
  · exact subset_kThick (C.inCup h hh u n)
  · exact ⟨_, C.inCup le_rfl (by karith) u n, C.radialMove h u n⟩

omit C [Loom] in
private theorem rot_eq (φ u : K) (z : KV 3) :
    AxK.rot φ (ktx u z) = ktx u (turntable φ *ᵥ z) := by
  ext i
  fin_cases i <;>
    simp [AxK.rot, turntable, sub_eq_add_neg, dotProduct, Fin.sum_univ_succ] <;> rfl

theorem rotate [GlyphTheory] (u r φ n) :
    nozzle S u r (yaw S.Q φ n) = AxK.rot φ (nozzle S u r n) := by
  rw [nozzle,nozzle,rot_eq,yaw_val C.seat.axes.1,Matrix.mulVec_mulVec,
    Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    ← mul_assoc, ← mul_assoc, C.seat.axes.1, one_mul]

/-- Temporal bits continue through the halo. We will use the support,
period and gap on through-lines too. -/
structure Lit (S : Stage) (T : BandSpec) (f : Inn) : Prop where
  compact : CompactF S T f
  bound : ∃ v, ∀ y ∈ kThick S.w cabin, Price v (f y)
  yaw (y) (hy : y ∈ kThick S.w cabin) : Hol (fun φ => f (AxK.rot φ y)) (disc S.P.p 0)
  scan (y) (hy : ktx 0 y ∈ kThick S.w cabin) :
    TimeHol (T.h - life) (fun t => f (ktx t y))

theorem light [WidthTheory] {f : Inn} (h : CompactF S T f) : Lit S T f := by
  obtain ⟨v, hv⟩ := cost_bulk h.wide.neat (by zprice +sign [])
  let q := fun _ : K => T.h - life
  let σ : Plain :=
    { P := cycle
      w := S.w
      p := S.P.p
      probes := {q}
      pos := by zprice +sign []
      hw := by price [C.room]
      hp := C.room.2.1
      le := by rintro _ rfl t; dsimp [q]; price [rates C.band, C.room] }
  have hF : σ.reel.F .base v (fun _ => f) := by
    refine σ.bulk_iff.mpr ⟨fun y _ => .const _, fun z _ => ⟨h.wide,hv,h.yaw,?_⟩⟩
    rintro _ rfl
    exact scanF h
  have g := hF.through
  have ε {y} (hy : y ∈ kThick S.w cabin) : y ∈ σ.reel.halo 0 :=
    halo_iff.mpr ⟨hy,zero_mem_delta⟩
  refine ⟨h, ⟨v, fun y hy => g.price 0 y (ε hy)⟩, fun y hy => g.yaw 0 y (ε hy), ?_⟩
  intro y hy t
  rw [kBall_eq_disc]
  exact g.probe 0 cycle q ⟨zero_mem_delta,rfl,rfl⟩ y hy t

open Filter in
theorem outshine [ArcTheory] (g : K → KMat 4 4) (hol : Hol g (disc S.w 3))
    (hz : ∀ r ∈ Set.Icc 3 4, g r = 0)
    {r} (hl : headroom S.w r) (hh : r ≤ 4) : g r = 0 := by
  rcases hl with hl|hl
  · exact hz _ ⟨hl,hh⟩
  let a : K := 3 + mon (S.w+1)
  have ha : ExactPrice (S.w+1) (a - 3) ∧ 0 < a - 3 := by
    dsimp [a]; rw [add_sub_cancel_left]; zprice +sign []
  have ef : Arc (fun z => g (a + z * mon S.w)) := by
    refine hol (Arc.line _ _) (fun z hz => ?_)
    change High _ _
    rw [add_sub_right_comm]
    zprice [hz,ha.1]
  have germ : ∀ᶠ z in nhdsZ 0, g (a + z * mon S.w) = 0 := by
    refine (disc_mem_nhdsZ 1).mono (fun z h => hz _ ?_)
    change High _ _ at h
    rw [sub_zero] at h
    have h' : 0 < (a-3) + z*mon S.w ∧ (a-3) + z*mon S.w < 1 := by
      zprice +sign [ha,h,C.room.1]
    exact ⟨by karith [h'.1], by karith [h'.2]⟩
  have e : (r-a) / mon S.w ∈ delta := by
    rw [← sub_sub_sub_cancel_right r a 3]
    zprice [ha.1,hl]
  have : g _ = 0 := ef.eqOn_of_eventuallyEq (.const _) germ e
  rwa [div_mul_cancel₀ _ (mon_pos _).ne', add_sub_cancel] at this

/-! ## Holomorphy and signals -/

variable {f : Inn} {r : K} (h : Lit S T f)
include h

theorem halo_hol {r : K} (hl : headroom S.w r) (hh : r ≤ 4) (u n) :
    Hol f (kBall S.w (nozzle S u r n)) := by
  obtain ⟨x,hx,e⟩ := C.halo hl hh u n
  rw [kBall_eq e]
  exact h.compact.wide.reg.hol x hx

theorem radial (hl : headroom S.w r) (hh : r ≤ 4) (u n) :
    Hol (fun r => f (nozzle S u r n)) (disc S.w r) :=
  fun _ hr hm => C.halo_hol h hl hh u n (.ktx (.const _) (hr.smul (.const _)))
    (fun _ hx => C.radialMove (hm hx) _ _)

theorem lifts_clock (hl : headroom S.w r) (hh : r ≤ 4) (n) :
    Lifts (fun u => f (nozzle S u r n)) :=
  h.compact.wide.reg.lifts.comp
    ((lifts_ktx 3).comp (.pair .id (.const _)) (fun _ _ => trivial))
    (fun _ _ => C.halo hl hh _ _)

theorem signal [IntegrationTheory] [TimeTheory] [ArcTheory]
    (hl : headroom S.w r) (hh : r ≤ 4) (n) :
    PerK cycle (fun u => f (nozzle S u r n)) ∧
    Flick S T (fun u => f (nozzle S u r n)) := by
  have closed {s : K} (hs : s ∈ Set.Icc 3 4) :
      Flick S T (fun u => f (nozzle S u s n)) :=
    h.compact.flick _ (C.inCup hs.1 hs.2 0 n)
  have hold := fun u => C.radial h (.inl le_rfl) (by karith) u n
  constructor
  · intro u j hj
    rw [← sub_eq_zero]
    refine C.outshine _ ((hold _).sub (hold _)) ?_ hl hh
    intro s hs
    rw [sub_eq_zero]
    simpa [AxK.shiftT, nozzle] using h.compact.wide.per _ (C.inCup hs.1 hs.2 u n) j hj
  refine ⟨⟨?_, h.scan _ (C.halo hl hh 0 n)⟩, fun u hu =>
    C.outshine _ (hold u) (fun _ hs => (closed hs).support u hu) hl hh⟩
  intro lo q hq
  funext t
  refine C.outshine (fun s => LP q (fun u => f (nozzle S u s n)) t)
    ?_ (fun _ hs => congrFun ((closed hs).band.gap lo q hq) t) hl hh
  intro g hg hm
  refine LP_arc q (fun z hz => C.lifts_clock h (.inr (hm hz)) ?_ n)
    (fun u => hold u hg hm) t
  have : g z - 3 < 1 := by zprice +sign [C.room.1, hm hz]
  karith [this]

omit h in
theorem play (hl : headroom S.w r) (hh : r ≤ 3.95)
    {z : K} (hz : z ∈ disc S.w r) :
    headroom S.w z ∧ z ≤ 4 := by
  have e : z - r ≤ 0.01 := by zprice +sign [hz,C.room.1]
  refine ⟨?_, by karith [e,hh]⟩
  by_cases h : 3 ≤ z
  · exact .inl h
  right
  change High _ _
  rcases hl with hl|hl
  · have h1 : z-r ≤ z-3 := by karith [hl]
    have h2 : z-3 ≤ 0 := by karith [not_le.mp h]
    zprice +sign [hz,h1,h2]
  · rw [← sub_add_sub_cancel z r 3]
    zprice [hz,hl]

omit h in
theorem lower (hl : headroom S.w r) : 2 ≤ r := by
  rcases hl with h|h
  · karith [h]
  · have e : -1 ≤ r - 3 := by zprice +sign [h,C.room.1]
    karith [e]

theorem motion [ArcTheory] [BridgeTheory] [GlyphTheory]
    (hl : headroom S.w r) (hh : r ≤ 3.95) (u n) :
    Hol (fun z => f (nozzle S u z.1 (yaw S.Q z.2.1 z.2.2)))
      (disc S.w r ×ˢ (kBall S.P.p 0 ×ˢ kBall S.w n)) := by
  apply hol_prod
  swap
  · exact fun y _ => C.radial h hl (by karith [hh]) u (yaw S.Q y.1 y.2)
  intro z hz
  obtain ⟨hl', hh'⟩ := C.play hl hh hz
  apply hol_prod
  · intro φ _
    have self (a : ℝ) : φ ∈ kBall a φ := by rw [kBall_eq_disc]; zprice [sub_self φ]
    intro g hg hm
    have ye : Arc (fun t => yaw S.Q φ (g t)) := by
      refine (yaw_regular C.seat.axes.1).hol (φ,n) trivial (g := fun t => (φ,g t))
        (.pair (.const φ) hg) (fun x hx => ?_)
      rw [kBall_prod]
      exact ⟨self _, kBall_anti (by price [C.room]) (hm hx)⟩
    have zp : Price 0 z := by zprice +sign [C.lower hl', hh']
    refine C.halo_hol h hl' hh' u (yaw S.Q φ n) (g := fun t => nozzle S u z (yaw S.Q φ (g t)))
      (.ktx (.const u) (.smul (.const z)
        ((Arc.const S.Qᵀ).bilinear ye.ksph_val (Matrix.mulVecBilin K K))))
      (fun _ hx => ?_)
    exact C.angularMove zp u (yaw_ball C.seat.axes.1 (by price [C.room]) (self _) (hm hx))
  · intro m _
    simp only [C.rotate, kBall_eq_disc]
    exact h.yaw (nozzle S u z m) (C.halo hl' hh' _ _)

end Cup

/-! ## Cabin transmissions -/

/-- Cabin radius corresponding to short-center radius. -/
@[expose] def ratio (T : BandSpec) (z : K) := z / (ftn*T.N)

omit [Loom] in
theorem positive_ratio (T : BandSpec) {z : K} : 0 < ratio T z ↔ 0 < z :=
  div_pos_iff_of_pos_right (mul_pos mass_pos (size_N T).1)

omit [Loom] in
theorem ratio_floor (T : BandSpec) : ratio T T.floor = 3 := by
  unfold ratio BandSpec.floor
  rw [mul_assoc,mul_div_cancel_right₀ _ (mul_pos mass_pos (size_N T).1).ne']

omit [Loom] in
theorem ratio_rel {p : ℝ} {z z' : K} (e : z' ∈ relBall p z) :
    ratio T z' ∈ relBall p (ratio T z) := by
  unfold ratio
  rw [mem_relBall, ← sub_div, div_div_div_cancel_right₀ (mul_pos mass_pos (size_N T).1).ne']
  exact e

omit [Loom] in
theorem ratio_ok {z : K} {w : ℝ} (hz : z ∈ T.reach w .center) :
    headroom w (ratio T z) := by
  rcases hz with hz|hz
  · left
    rw [← ratio_floor T]
    exact div_le_div_of_nonneg_right hz (mul_pos mass_pos (size_N T).1).le
  · right
    have h := ratio_rel (T := T) hz
    rw [ratio_floor,mem_relBall] at h
    zprice [h]

omit [Loom] in
theorem cap_ok {z : K} {w : ℝ} (hz : headroom w z) : headroom w (min z 4) := by
  rcases le_total z 4 with h|h
  · rwa [min_eq_left h]
  · rw [min_eq_right h]; exact .inl (by karith)

omit [Loom] in
theorem stays_short {p : ℝ} {u v : K} (hp : 0 ≤ p)
    (hu : 3.95 ≤ u) (he : v ∈ relBall p u) : 3.9 ≤ v := by
  by_contra! h
  have e1 : -(u / 100) ≥ v-u := by karith [h,hu]
  zprice +sign [hu,h,hp,e1,mem_relBall.mp he]

omit [Loom] in
theorem short_far {z : K} (hz : 0 < z) (hy : High 0 (T.shortY z)) :
    3.95 ≤ ratio T z := by
  unfold BandSpec.shortY burner at hy
  unfold ratio
  zprice +sign [hz,hy,size_N T]

omit [Loom] in
theorem short_belt {x : K} (hx : x ∈ Neck.belt T.gap) :
    3.95 ≤ ratio T (T.b*x) := by
  apply short_far (mul_pos (mon_pos _) hx.1)
  rw [BandSpec.shortY, ← div_div]
  exact hx.2.2

/-- Emit a single slip, with the cabin radius frozen at 4 beyond
the short-support region. -/
@[expose] def burst (S : Stage) (T : BandSpec) (f : Inn) : Slip (KMat 4 4) :=
  fun τ z n => soloTime S T (fun u => f (nozzle S u (min (ratio T z) 4) n)) τ

namespace Cup

variable (C : Cup S T) {f : Inn}
include C

theorem burst_zero (short : ShortF 3.9 f) (τ z n) (hz : 3.9 ≤ ratio T z) :
    burst S T f τ z n = 0 := by
  have hr : 3.9 ≤ min (ratio T z) 4 := le_min hz (by karith)
  rw [burst,soloTime,short _ (C.inCup (by karith [hr]) (min_le_right _ _) _ _),smul_zero]
  rwa [C.radius (by karith [hr])]

theorem burst_lifts (h : Lit S T f) :
    LiftsOn (burst S T f).eval (Set.univ ×ˢ T.reach S.w .center ×ˢ Set.univ) := by
  let U := Set.univ (α := K) ×ˢ T.reach S.w .center ×ˢ Set.univ (α := KS2)
  have dt : LiftsOn (fun x => x.1/T.N) U :=
    .div LiftsOn.id.fst (.const _) (fun _ _ => (size_N T).1.ne')
  have dt' : LiftsOn (fun x => (S.G.vertex + x.1/T.N) / ftn) U :=
    .div (.add (.const _) dt) (.const _) (fun _ _ => mass_pos.ne')
  have dr : LiftsOn (fun x => min (ratio T x.2.1) 4) U :=
    .min (.div LiftsOn.id.snd.fst (.const _) (fun _ _ =>
      (mul_pos mass_pos (size_N T).1).ne')) (.const _)
  have dn : LiftsOn (fun x => S.Qᵀ *ᵥ x.2.2.val) U :=
    .mulVec (.const _) LiftsOn.id.snd.snd.ksph_val
  have dz : LiftsOn (fun x => nozzle S ((S.G.vertex + x.1/T.N) / ftn)
      (min (ratio T x.2.1) 4) x.2.2) U :=
    (lifts_ktx 3).comp (.pair dt' (dr.smul dn)) (fun _ _ => trivial)
  have hf := h.compact.wide.reg.lifts.comp dz fun _ hx =>
    C.halo (cap_ok (ratio_ok hx.2.1)) (min_le_right _ _) _ _
  have da : LiftsOn (fun x => trim (x.1/T.N)) U :=
    .smoothTransition (.sub (.const _) (dt.pow _))
  exact da.smul hf

theorem burst_center [ArcTheory] [BridgeTheory] [GlyphTheory]
    (h : Lit S T f) (short : ShortF 3.9 f)
    (τ z) (hz : z ∈ T.reach S.w .center) (n) :
    Hol (fun b => burst S T f τ b.1 (yaw S.Q b.2.1 b.2.2))
      (shortBall S.w z ×ˢ kBall S.P.p 0 ×ˢ kBall S.w n) := by
  rcases le_total 3.95 (ratio T z) with hr|hr
  · refine (Hol.const 0).congr fun b hb => (C.burst_zero short _ _ _ ?_).symm
    exact stays_short (by price [C.room]) hr (ratio_rel hb.1.2)
  have hl := ratio_ok hz
  let u := (S.G.vertex + τ/T.N) / ftn
  have hm := C.motion h hl hr u n
  have dz (y) (hy : y ∈ shortBall S.w z) :
      ratio T y ∈ disc S.w (ratio T z) := by
    zprice +sign [C.lower hl,hr,mem_relBall.mp (ratio_rel (T := T) hy.2)]
  intro b ab sb
  have a : Arc (fun t =>
      f (nozzle S u (ratio T (b t).1) (yaw S.Q (b t).2.1 (b t).2.2))) := by
    refine hm (g := fun t => (ratio T (b t).1, (b t).2)) (.pair ?_ ab.snd)
      (fun _ ht => ⟨dz _ (sb ht).1,(sb ht).2⟩)
    simp only [ratio,div_eq_mul_inv]
    exact ab.fst.mul (.const _)
  refine ((Arc.const (trim (τ/T.N))).smul a).congr fun t ht => ?_
  dsimp only
  rw [burst,soloTime,min_eq_left (C.play hl hr (dz _ (sb ht).1)).2]

theorem burst_close [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]
    [BridgeTheory] [GlyphTheory] [ParcelTheory]
    (h : Lit S T f) (short : ShortF 3.9 f) :
    Close S T .center (burst S T f) where
  lifts_coord i := (C.burst_lifts h).coord.apply i
  bound := by
    obtain ⟨v,hv⟩ := h.bound
    refine ⟨v, fun τ z hz n => ?_⟩
    let y := nozzle S ((S.G.vertex + τ/T.N)/ftn) (min (ratio T z) 4) n
    have p : Price v (f y) :=
      hv _ (C.halo (cap_ok (ratio_ok hz)) (min_le_right _ _) _ _)
    have t : Price 0 (trim (τ/T.N)) := Price.smoothTransition _
    change Price v (trim _ • f y)
    simpa only [zero_add] using t.smul p
  string z hz n :=
    let hl := cap_ok (ratio_ok hz)
    solo C.band (C.signal h hl (min_le_right _ _) n).2
      (C.lifts_clock h hl (min_le_right _ _) n)
  support τ z hz n hn := by
    have h1 := C.lower (ratio_ok hz)
    have h2 : ratio T z < 3.9 := lt_of_not_ge fun e => hn (C.burst_zero short τ z n e)
    unfold ratio at h1 h2
    zprice +sign [h1,h2,size_N T,rates C.band,C.band.buffer.1]
  wall e := nomatch e
  center _ := C.burst_center h short
  far _ τ z hz hy n := by
    have h1 := C.lower (ratio_ok hz)
    have p : 0 < z := (positive_ratio T).mp (by karith [h1])
    refine (Hol.const 0).congr fun y e => (C.burst_zero short _ _ _ ?_).symm
    exact stays_short C.room.2.1 (short_far p hy) (ratio_rel e.1.2)
  both _ τ n := by
    have g : Close S T .center (0 : Slip (KMat 4 4)) := Close.zero C.stage C.band
    exact (g.both rfl τ n).congr fun _ hx =>
      (C.burst_zero short _ _ _ (by karith [short_belt hx])).symm

theorem voyage {x} (hx : x ∈ sea S.w T.r) : angleAt x ∈ Pulse.voyage S.w T.r :=
  (angleAt_mem_voyage (by price [C.room]) (by price [rates C.band])).mpr hx

omit C [Loom] in
theorem ratio_radius (T : BandSpec) (x : KV 4) :
    ratio T (T.short .center (angleAt x)) = 2 / ftn * AxK.srad x := by
  rw [ratio, BandSpec.short, rho_angleAt, kspr, rhoAt]
  change T.N * (2 * krad (ksp x)) / (ftn*T.N) = _
  have hn := (size_N T).1.ne'
  have hm := mass_pos.ne'
  field_simp

theorem nozzle_eq [BridgeTheory] (x : KV 4) :
    nozzle S (x 0 / ftn) (ratio T (T.short .center (angleAt x))) (dirAt x) =
      toCabin ftn S.Q x := by
  rw [nozzle, ratio_radius, kspr, mul_smul, ← Matrix.mulVec_smul,
    (transfer C.seat).toCabin_eq]
  rw [show _ • (dirAt x).val = _ from KSph.krad_smul_toSph (ksp x)]

theorem vertex (n : KS2) : Price (s 570) S.G.vertex := by
  have h := C.stage.price .plus 0 0 n
    (subset_kThick ⟨le_rfl, by karith [wallAngle_bounds.1]⟩)
  rwa [C.stage.start,mul_zero,sub_zero] at h

theorem replay [ArcTheory] [IntegrationTheory] [TimeTheory] [ParcelTheory]
    (h : Lit S T f) (t z : K) (hz : z ∈ T.reach S.w .center) (n) :
    burst S T f (T.N * (t - K.pi * clockTurn t - S.G.vertex)) z n =
      f (nozzle S (t/ftn) (min (ratio T z) 4) n) := by
  rw [burst, soloTime, mul_div_cancel_left₀ _ (size_N T).1.ne', trim_one, one_smul]
  · have e : (S.G.vertex + (t - K.pi * clockTurn t - S.G.vertex))/ftn =
        t/ftn + cycle * (-clockTurn t) := by
      unfold cycle
      ring
    rw [e]
    exact (C.signal h (cap_ok (ratio_ok hz)) (min_le_right _ _) n).1 _ _ (clock_spec _).1.neg
  · apply (abs_sub _ _).trans
    have h : |S.G.vertex| ≤ 0.1 := by zprice +sign [C.vertex n]
    karith [h,(clock_spec t).2,pi_bounds.2]

/-- Sharp cutoff is harmless for short fields. -/
@[expose] def rawPull (S : Stage) (f : Inn) : LabTen :=
  fun _ x => if AxK.srad x ≤ 2*ftn then f (toCabin ftn S.Q x) else 0

theorem pull [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]
    [BridgeTheory] [GlyphTheory] [WidthTheory] [ParcelTheory]
    (hc : CompactF S T f) (short : ShortF 3.9 f) :
    Parcel S T (rawPull S f) := by
  have h := C.light hc
  refine ((C.burst_close h short).parcel C.stage C.band).congr fun θ x hx => ?_
  change burst S T f (T.N * (x 0 - K.pi * clockTurn (x 0 - 0) - S.G.vertex))
    (T.short .center (angleAt x)) (dirAt x) = rawPull S f θ x
  rw [sub_zero]
  have hz := short_reach C.stage C.band .center _ (C.voyage hx)
  have e : ratio T (T.short .center (angleAt x)) ≤ 4 ↔ AxK.srad x ≤ 2*ftn := by
    rw [ratio_radius, div_mul_eq_mul_div, div_le_iff₀ mass_pos]
    constructor <;> intro k <;> karith [k]
  rw [rawPull]
  split
  · rename_i hx'
    rw [C.replay h _ _ hz,min_eq_left (e.mpr hx'),C.nozzle_eq]
  · rename_i hx'
    exact C.burst_zero short _ _ _ (le_trans (by karith) (not_le.mp (mt e.mp hx')).le)

end Cup

omit [Loom] in
theorem small_radius {x : KV 4} (h : AxK.srad x ≤ 2 * ftn) :
    Price life (rhoDisk x) := by
  rw [kspr] at h
  change Price life (2 * krad (ksp x))
  zprice +sign [h,krad_nonneg (ksp x)]

omit [Loom] in
theorem local_z {x : KV 4} (h : Price life (rhoDisk x)) : ExactPrice 0 (kZ x) := by
  rw [kZ,KSph.factor, ← krad_sq]
  unfold rhoDisk at h
  rw [div_sub_one (by zprice [h]), ← sub_sub, show (2:K)-1=1 by karith]
  zprice [h]

open Filter in
omit [Loom] in
theorem wall_far {x : KV 4} (hx : x ∈ shell 1 1) : ∀ᶠ y in nhdsZ x, ¬ AxK.srad y ≤ 2*ftn := by
  refine (disc_mem_nhdsZ 0).mono fun y hy h => ?_
  have p : Price life (rhoAt y) := small_radius h
  have q : ExactPrice 0 (rhoAt x) := by
    rw [rhoAt,hx.2.antisymm hx.1]
    zprice []
  zprice [p,q,val_rhoAt_sub y x,hy]

theorem exterior_off (Q : KMat 3 3) (f : Inn) (θ : Phase) {x} (hx : x ∈ shell 1 1) :
    (outerF ftn Q f θ) =ᶠ[nhdsZ x] (fun _ => 0) :=
  (wall_far hx).mono fun _ h => ite_eq_right h

/-- Multiply on both sides, as a linear map. -/
@[expose] def hands (A B : KMat 4 4) : KMat 4 4 →ₗ[K] KMat 4 4 where
  toFun x := A*x*B
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by rw [mul_smul_comm, smul_mul_assoc]; rfl

namespace Cup

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory]
    [BridgeTheory] [GlyphTheory] [WidthTheory] [ParcelTheory]
    (C : Cup S T) {f : Inn}
include C

theorem parcel_unroll (hc : CompactF S T f) (sh : ShortF 3.9 f) :
    Parcel S T (unroll S.Q f) := by
  let M := (cabinMat S.Q)⁻¹
  have h := (C.pull hc sh).batch.linear C.stage C.band (hands Mᵀ M)
  have h₂ := (h.mul_z C.stage C.band).mul_z C.stage C.band
  refine h₂.congr (g := unroll S.Q f) (fun θ x _ => ?_)
  dsimp only
  rw [unroll,rawPull,smul_smul,← pow_two]
  split
  · rfl
  rw [map_zero, smul_zero]

open Filter in
theorem parcel_outer (hc : CompactF S T f) (sh : ShortF 3.9 f) :
    Parcel S T (outerF ftn S.Q f) := by
  let M := cabinMat S.Q
  have h := (C.pull hc sh).batch.linear C.stage C.band
    ((ftn^2/8)⁻¹ • hands M Mᵀ)
  have h₂ : Batch S T none (fun θ x => kZ x • kZ x • outerF ftn S.Q f θ x) := by
    refine h.congr fun θ x _ => ?_
    dsimp only
    rw [outerF,rawPull]
    split
    · rename_i hx
      dsimp only
      have hz := local_z (small_radius hx)
      rw [smul_smul, ← pow_two, smul_smul, mul_inv_rev, mul_inv_cancel_left₀ (by zprice [hz])]
      rfl
    · rw [map_zero,smul_zero,smul_zero]
  have h₁ : Batch S T none (fun θ x => kZ x • outerF ftn S.Q f θ x) := by
    refine h₂.of_z C.stage C.band (fun θ x hx => (HolAt.const 0).congr ?_)
    filter_upwards [exterior_off S.Q f θ hx] with _ hy
    rw [hy,smul_zero]
  exact h₁.of_z C.stage C.band (fun θ x hx =>
    (HolAt.const 0).congr (exterior_off S.Q f θ hx).symm)

end

/-! ## Parcel to cabin -/

variable (C : Cup S T)
include C

omit C [Loom] in
theorem small : 2*ftn < 1 := by zprice +sign []

omit C [Loom] in
theorem sub : cabinShell ftn ⊆ shell gate 1 :=
  fun _ hx => ⟨hx.1,hx.2.trans small.le⟩

omit C [Loom] in
theorem cabin_radius {x} (hx : x ∈ cabinShell ftn) : Price life (rhoAt x) :=
  small_radius (by rw [kspr]; exact hx.2)

theorem low_ball [ParcelTheory] {x} (hx : x ∈ sea S.w T.r) :
    Low (life + S.w - S.w) (rhoAt x) := by
  rw [add_sub_cancel_right]
  exact wide_sea C.stage C.band _ hx

theorem wide_fee : T.r ≤ life + S.w := by price [C.room, rates C.band]

theorem small_short {x} (hx : Price life (rhoAt x)) : T.N * rhoAt x < 1 := by
  zprice +sign [hx, size_N T, rates C.band]

variable [BridgeTheory]

theorem lab_mem {y} (hy : y ∈ cabin) : toLab ftn S.Q y ∈ cabinShell ftn :=
  ((transfer C.seat).lab_mem y).mpr hy

theorem lab_disc {y y' : KV 4} (h : y' ∈ kBall S.w y) :
    toLab ftn S.Q y' ∈ kBall (life+S.w) (toLab ftn S.Q y) := by
  rw [kBall_eq_disc] at h ⊢
  change High _ _
  rw [toLab, toLab, ← smul_sub, ← Matrix.mulVec_sub]
  zprice [h, (transfer C.seat).cabin_price.1]

variable [ParcelTheory]

theorem lab_halo {y'} (h : y' ∈ kThick S.w cabin) :
    toLab ftn S.Q y' ∈ sea S.w T.r ∧ Price life (rhoAt (toLab ftn S.Q y')) := by
  obtain ⟨y,hy,d⟩ := h
  have hs : toLab ftn S.Q y ∈ sea S.w T.r := gate_sub_sea (sub (C.lab_mem hy))
  have hd := C.lab_disc d
  refine ⟨through_sea C.stage C.band C.wide_fee _ hs (C.low_ball hs) hd, ?_⟩
  rw [kBall_eq_disc] at hd
  zprice [hd,C.room,cabin_radius (C.lab_mem hy),val_rhoAt_sub (toLab ftn S.Q y') (toLab ftn S.Q y)]

theorem regular {F : LabTen} (hf : Parcel S T F) :
    RegularZ S.w (fun y => F 0 (toLab ftn S.Q y)) cabin where
  lifts :=
    (hf.lifts C.stage C.band).comp
      (show LiftsOn (fun y => ((0 : Phase),toLab ftn S.Q y)) _ from
        .pair (.const _) (.smul (.const _) (.mulVec (.const _) .id)))
      (fun _ h => ⟨trivial,(C.lab_halo h).1⟩)
  hol y hy b ab sb := by
    have hs : toLab ftn S.Q y ∈ sea S.w T.r := gate_sub_sea (sub (C.lab_mem hy))
    refine hf.hol C.stage C.band 0 _ hs C.wide_fee (C.low_ball hs)
      (g := fun t => (0,toLab ftn S.Q (b t)))
      (.pair (.const _) (.smul (.const _)
        ((Arc.const _).bilinear ab (Matrix.mulVecBilin K K)))) (fun _ ht => ?_)
    rw [kBall_prod]
    exact ⟨mem_kBall, C.lab_disc (sb ht)⟩

section

variable {F : LabTen} {g : Inn}
  (hf : Parcel S T F)
  (matchup : Set.EqOn g (fun y => F 0 (toLab ftn S.Q y)) (kThick S.w cabin))
include hf matchup

theorem matchup_stamp {y} (hy : y ∈ cabin) (θ : Phase) :
    g y = stamp S.ν F θ (toLab ftn S.Q y) := by
  have hx := C.lab_mem hy
  refine (matchup (subset_kThick hy)).trans ?_
  exact hf.neutral C.stage C.band _ _ _ (gate_sub_sea (sub hx))
    (C.small_short (cabin_radius hx))

theorem temporal (z : KV 3) (hz : ktx 0 z ∈ cabin) :
    PerK cycle (fun u => g (ktx u z)) ∧ Flick S T (fun u => g (ktx u z)) := by
  let Y := (ftn/2) • (S.Q *ᵥ z)
  have lab (u) : toLab ftn S.Q (ktx u z) = ktx (ftn*u) Y := by
    rw [(transfer C.seat).toLab_eq, ktx_zero, ksp_ktx]
  have at_time (t) : ktx t Y ∈ cabinShell ftn := by
    have h := C.lab_mem (cabin_clock hz (t/ftn))
    rwa [lab, mul_div_cancel₀ _ mass_pos.ne'] at h
  have sea_time (t) : ktx t Y ∈ sea S.w T.r := gate_sub_sea (sub (at_time t))
  have e (u θ) : g (ktx u z) = stamp S.ν F θ (ktx (ftn*u) Y) := by
    rw [← lab]
    exact C.matchup_stamp hf matchup (cabin_clock hz _) θ
  constructor
  · intro u j hj
    have p : ftn*(u + cycle*j) - K.pi*j = ftn*u := by
      rw [mul_add, ← mul_assoc, cycle, mul_div_cancel₀ _ mass_pos.ne', add_sub_cancel_right]
    dsimp only
    rw [e _ 0, clock_deck (hf.per C.stage C.band) (hf.deck C.stage C.band)
      _ _ _ _ sea_time hj, p, ← e]
  constructor
  · rw [show (fun u => g (ktx u z)) = _ from funext fun u => e u 0]
    exact (hf.band C.stage C.band 0 0 Y (sea_time 0)).rebase life
  · intro u hn
    rw [matchup (subset_kThick (cabin_clock hz u))]
    dsimp only
    rw [lab]
    by_contra! h
    exact hn (hf.near_support C.stage C.band 0 _ (sea_time _)
      (C.small_short (cabin_radius (at_time _))) h)

theorem rotate_yaw [GlyphTheory] : YawF S.P.p g := by
  intro y hy
  let x := toLab ftn S.Q y
  have hx : x ∈ cabinShell ftn := C.lab_mem hy
  let b := angleAt x
  let r := ratio T (T.short .center b)
  have rfl_r : r = AxK.srad y := by
    rw [← (transfer C.seat).cabin_lab y,(transfer C.seat).cabin_srad]
    exact ratio_radius T x
  have e : y = nozzle S (x 0 / ftn) r (dirAt x) :=
    ((C.nozzle_eq x).trans ((transfer C.seat).cabin_lab y)).symm
  have hit (n) : nozzle S (x 0 / ftn) r n ∈ cabin :=
    C.inCup (by rw [rfl_r]; exact hy.1) (by rw [rfl_r]; exact hy.2) _ _
  have point (n : KS2) :
      toLab ftn S.Q (nozzle S (x 0 / ftn) r n) = pt (x 0) b n := by
    rw [nozzle, (transfer C.seat).toLab_eq, ktx_zero, ksp_ktx,
      mul_div_cancel₀ _ mass_pos.ne', Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp C.seat.axes.1, Matrix.one_mulVec, smul_smul]
    have re : ftn/2 * r = rho b / 2 := by
      dsimp [r,b]
      rw [ratio_radius,kspr,rho_angleAt]
      change _ = (2 * krad (ksp x))/2
      have hn := mass_pos.ne'
      field_simp
    rw [re, pt]
  have small : T.short .center b < 1 := by
    rw [BandSpec.short,rho_angleAt]
    exact C.small_short (cabin_radius hx)
  have hv : b ∈ Pulse.voyage S.w T.r := C.voyage (gate_sub_sea (sub hx))
  have at_yaw := hf.near_yaw C.stage C.band 0 (x 0) b hv small (dirAt x)
  have q (φ) : g (AxK.rot φ y) = S.on F 0 (x 0) b (yaw S.Q φ (dirAt x)) := by
    rw [e, ← C.rotate, C.matchup_stamp hf matchup (hit _) 0, point, Stage.on]
  simp only [q]
  rw [← kBall_eq_disc]
  intro u hu hm
  exact at_yaw (g := fun t => (u t,dirAt x)) (.pair hu (show Arc (fun _ => (dirAt x).val) from .const _))
    (fun _ ht => ⟨hm ht, mem_kBall⟩)

theorem cabin_packet [GlyphTheory] : CompactF S T g where
  wide := {
    reg := (C.regular hf).congr matchup.symm
    scan u z hz := by
      rw [← kBall_eq_disc]
      exact ((C.temporal hf matchup z (cabin_clock hz 0)).2.band.hol u).mono
        (kBall_anti (by price [rates C.band]))
    per y hy j hj := by
      have h : ktx 0 (ksp y) ∈ cabin :=
        cabin_clock (u := y 0) (by rwa [ktx_ksp]) 0
      have v := (C.temporal hf matchup _ h).1 (y 0) j hj
      dsimp only at v
      rwa [ktx_ksp] at v
  }
  flick z h := (C.temporal hf matchup z h).2
  yaw := C.rotate_yaw hf matchup

end

/-- To divide near the cabin, clip and use z-division in the parcel class. -/
theorem cabin_div {F : LabTen} (hf : Parcel S T F) :
    ∃ G : LabTen, Parcel S T G ∧ ∀ y ∈ kThick S.w cabin,
      let x := toLab ftn S.Q y
      G 0 x = (kZ x)⁻¹ • F 0 x := by
  have hb := hf.batch
  have hc := hb.sub (hb.cut C.stage C.band .center (X:=1) le_rfl (by zprice [])) C.stage C.band
  obtain ⟨G,hG,e⟩ := hc.z_div C.stage C.band (by
    intro θ x hx
    have r : 2 ≤ T.short .center (angleAt x) := by
      rw [BandSpec.short,rho_angleAt,rhoAt,hx.2.antisymm hx.1]
      zprice +sign [rates C.band,size_N T]
    rw [rise,div_one,K.smoothTransition.one_of_one_le (by karith [r]),one_smul,sub_self])
  refine ⟨G,hG, fun y hy => ?_⟩
  dsimp only
  have h := C.lab_halo hy
  have s := C.small_short h.2
  have a := e 0 _ h.1
  rw [rise, BandSpec.short, rho_angleAt, div_one,
    K.smoothTransition.zero_of_nonpos (by karith [s]),zero_smul, sub_zero] at a
  rw [← a,inv_smul_smul₀]
  exact (local_z h.2).ne_zero

theorem read_inner [GlyphTheory] {F : LabTen} (hf : Parcel S T F) :
    CompactF S T (Kin.inner ftn S.Q F) := by
  let M := cabinMat S.Q
  obtain ⟨G,hG,e⟩ := C.cabin_div (hf.batch.linear C.stage C.band (hands Mᵀ M))
  obtain ⟨H,hH,j⟩ := C.cabin_div hG
  apply C.cabin_packet hH
  intro y hy
  dsimp only at e j ⊢
  rw [j y hy,e y hy,smul_smul, ← pow_two, inv_pow]
  rfl

theorem read_innerF [GlyphTheory] {F : LabTen} (hf : Parcel S T F) :
    CompactF S T (Kin.innerF ftn S.Q F) := by
  let M := (cabinMat S.Q)⁻¹
  have h := hf.batch.linear C.stage C.band (hands M Mᵀ)
  have h' := ((h.mul_z C.stage C.band).mul_z C.stage C.band).const_smul C.stage C.band (ftn^2/8)
  apply C.cabin_packet h'
  intro y _
  rw [innerF]
  dsimp only
  rw [mul_smul, pow_two (kZ _), mul_smul]
  rfl

omit [ParcelTheory]
open scoped Matrix

theorem inner_unroll (g : Inn) (y) (hy : y ∈ cabin) :
    Kin.inner ftn S.Q (unroll S.Q g) y = g y := by
  let M := cabinMat S.Q
  have tr := transfer C.seat
  have hx := C.lab_mem hy
  have near : AxK.srad (toLab ftn S.Q y) ≤ 2*ftn := by rw [kspr]; exact hx.2
  have hz : kZ (toLab ftn S.Q y) ≠ 0 := (local_z (cabin_radius hx)).ne_zero
  rw [Kin.inner]
  rw [unroll, ite_eq_left near]
  dsimp only
  have hd : IsUnit M.det := by
    change IsUnit (cabinMat _).det
    rw [tr.cabin_det]
    exact isUnit_iff_ne_zero.mpr (by karith)
  rw [tr.cabin_lab,mul_smul_comm,smul_mul_assoc,inv_smul_smul₀ (pow_ne_zero _ hz),
    mul_assoc, mul_assoc,Matrix.nonsing_inv_mul _ hd,mul_one,
    ← mul_assoc, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hd,
    Matrix.transpose_one, one_mul]

theorem short_unroll {g : Inn} {r} (h : ShortF r g)
    (x) (hx : x ∈ shell gate 1) (hr : r*ftn/2 ≤ AxK.srad x) (θ) :
    unroll S.Q g θ x = 0 := by
  have tr := transfer C.seat
  rw [unroll]
  split
  · rename_i near
    have hy : toCabin ftn S.Q x ∈ cabin :=
      (tr.cabin_mem x).mpr ⟨hx.1, by rw [kspr] at near; exact near⟩
    dsimp only
    rw [h _ hy, mul_zero,zero_mul,smul_zero]
    rw [tr.cabin_srad, div_mul_eq_mul_div, le_div_iff₀ mass_pos]
    karith [hr]
  · rfl

omit [BridgeTheory] in
theorem weight_cabin {x} (hx : x ∈ cabinShell ftn) :
    ExactPrice (T.r+2*life) (T.weight x) := by
  have hz := local_z (cabin_radius hx)
  have ρ : ExactPrice life (rhoDisk x) :=
    ⟨cabin_radius hx,(zr (sub hx)).2.2.1⟩
  unfold BandSpec.weight
  zprice [hz,ρ,rates C.band,size_N T]

theorem cost_inner {v} {f : Burden} (hf : Size T v f) :
    Cost (v-T.r) (innerB ftn S.Q f) where
  screen := (screenPrice T).mp hf.screen
  bulk y hy := by
    have hx := C.lab_mem hy
    have hz := local_z (cabin_radius hx)
    have hw := C.weight_cabin hx
    have he := hf.bulk 0 _ (sub hx)
    have hm := (transfer C.seat).cabin_price.2
    change Price _ (innerF _ _ _ _)
    rw [innerF]
    zprice [hz,hw,he,hm]

end Cup

/-! ## Wall division during initialization -/

section
omit [Loom]

@[expose] def spigot (u : K) (n : KS2) (z : K) := ktx u ((1+z) • n.val)

theorem spigot_length (u n z) :
    krad (space (spigot u n z)) = |1+z| := by
  change krad (ksp (spigot u n z)) = _
  rw [spigot,ksp_ktx,krad_smul,KSph.krad_val,mul_one]

theorem spigot_runs (x : KV 4) :
    spigot (x 0) (dirAt x) (krad (space x) - 1) = x := by
  rw [spigot,add_sub_cancel,dirAt,KSph.krad_smul_toSph]; exact ktx_ksp _

theorem spigot_z (u n z) :
    kZ (spigot u n z) = 2 / (1 + (1+z)^2) - 1 := by
  rw [kZ, KSph.factor, ← krad_sq,spigot_length,sq_abs]

theorem spigot_mem (u n) : spigot u n 0 ∈ shell gate 1 := by
  rw [shell, Set.mem_ofPred, spigot_length,add_zero,abs_one]
  exact ⟨by zprice +sign [],le_rfl⟩

theorem zero_wall {x : KV 4} :
    kZ x = 0 ↔ krad (space x) = 1 := by
  rw [kZ, KSph.factor, ← krad_sq,sub_eq_zero,
      div_eq_iff (by zprice +sign []), one_mul,
      ← sub_eq_iff_eq_add', show (2:K)-1 = 1 by karith]
  simpa only [one_pow] using
    (eq_comm.trans (sq_eq_sq₀ (krad_nonneg (space x)) (show 0 ≤ (1:K) by karith)))

/-- Pass a price through the wall by radial continuity. -/
theorem closes [ArcTheory] {F : KV 4 → KMat 4 4} {v}
    (h : ∀ u n, HolAt (fun z => F (spigot u n z)) 0)
    (p : ∀ x ∈ shell gate 1, kZ x ≠ 0 → Price v (F x)) :
    ∀ x ∈ shell gate 1, Price v (F x) := by
  intro x hx
  by_cases h0 : kZ x = 0
  · rw [← spigot_runs x, zero_wall.mp h0, sub_self]
    obtain ⟨q,e⟩ := (h (x 0) (dirAt x)).contAtZ v
    let z := -mon (max q 0 + 1)
    have dn : gate ≤ 1 + z ∧ 0 ≤ 1 + z ∧ 1 + z < 1 := by
      dsimp [z]
      refine ⟨by zprice +sign [],by zprice +sign [],?_⟩
      karith [mon_pos (max q 0 + 1)]
    have hp := p (spigot (x 0) (dirAt x) z)
      (by rw [shell,Set.mem_ofPred,spigot_length,abs_of_nonneg dn.2.1]; exact ⟨dn.1,dn.2.2.le⟩)
      (by rw [Ne,zero_wall,spigot_length,abs_of_nonneg dn.2.1]; exact dn.2.2.ne)
    zprice [hp, e (show z ∈ disc q 0 by dsimp [z]; zprice [])]
  · exact p x hx h0

theorem shell_spigot_price {q : ℝ} {x} (hx : x ∈ shell gate 1)
    (hp : Price q (kZ x)) : Price q (x - spigot (x 0) (dirAt x) 0) := by
  set r := krad (space x)
  have hr : 0 ≤ r ∧ r ≤ 1 := ⟨krad_nonneg _,hx.2⟩
  have e : kZ x = -((r+1) * (r-1)) / (1+r^2) := by
    rw [kZ, KSph.factor, ← krad_sq]
    change 2 / (1+r^2) - 1 = _
    rw [div_sub_one (by zprice +sign [])]
    karith
  have h1 : ExactPrice 0 (r+1) := by zprice +sign [hr]
  have h2 : ExactPrice 0 (1+r^2) := by zprice +sign [hr]
  have h : Price q (r-1) := by zprice [h1,h2,hp,e]
  nth_rw 1 [← spigot_runs x]
  rw [spigot,spigot, ← ktx_sub, ← sub_smul, add_sub_add_left_eq_sub, sub_zero, sub_self]
  exact Price.ktx .zero (by change Price q ((r-1) • _); zprice [h, KSph.exactPrice_val (dirAt x)])

end
namespace Cup

variable [ArcTheory] [ParcelTheory] (C : Cup S T)
include C

theorem parcel_tip {G : LabTen} (hg : Parcel S T G) (θ u n) :
    HolAt (fun z => G θ (spigot u n z)) 0 := by
  have hx : spigot u n 0 ∈ sea S.w T.r := gate_sub_sea (spigot_mem u n)
  have v : HolAt (G θ) (spigot u n 0) :=
    ⟨_,hg.hol_space C.stage C.band θ _ hx C.wide_fee (C.low_ball hx)⟩
  have w : HolAt (spigot u n) 0 :=
    ⟨0,fun _ a _ => .ktx (.const u) (((Arc.const 1).add a).smul (.const n.val))⟩
  exact v.comp w

theorem drip {H G : LabTen} (hf : Parcel S T H)
    (eq : ∀ θ x, x ∈ shell gate 1 → H θ x = kZ x • G θ x)
    (hol : ∀ θ u n, HolAt (fun z => G θ (spigot u n z)) 0) :
    ∃ J : LabTen, Parcel S T J ∧ ∀ θ x, x ∈ shell gate 1 → J θ x = G θ x := by
  obtain ⟨J,hj,e⟩ := hf.batch.z_div C.stage C.band (by
    intro θ x hx
    rw [eq _ _ ⟨le_trans (by zprice +sign []) hx.1,hx.2⟩,
      zero_wall.mpr (hx.2.antisymm hx.1),zero_smul])
  refine ⟨J,hj,fun θ x hx => ?_⟩
  by_contra ne
  obtain ⟨v,hv⟩ := exists_exact (sub_ne_zero.mpr ne)
  have hp : Price (v+1) (J θ x - G θ x) := by
    refine closes (F := fun x => J θ x - G θ x)
      (fun u n => (C.parcel_tip hj θ u n).sub (hol θ u n)) ?_ _ hx
    intro y hy hz
    have hy' := smul_right_injective _ hz
      ((e θ y (gate_sub_sea hy)).trans (eq θ y hy))
    rw [hy',sub_self]; exact Price.zero
  zprice [hp,hv]

variable [KmanTheory]

theorem drip_price {H G : LabTen} (hf : Parcel S T H)
    (eq : ∀ θ x, x ∈ shell gate 1 → H θ x = kZ x • G θ x)
    (hol : ∀ θ u n, HolAt (fun z => G θ (spigot u n z)) 0)
    (θ) {v} (p : ∀ x ∈ shell gate 1, Price v (H θ x)) :
    ∀ x ∈ shell gate 1, Price (v - 2*life) (G θ x) := by
  have rate : life + S.w ≤ 2*life := by price [C.stage.good.width.2]
  refine closes (hol θ) (fun x hx hz => ?_)
  obtain ⟨q,hq⟩ := exists_exact hz
  by_cases lo : q ≤ life + S.w
  · zprice [p x hx, eq θ x hx,hq,lo,rate]
  let y := spigot (x 0) (dirAt x) 0
  have hy : y ∈ shell gate 1 := spigot_mem ..
  have yw : kZ y = 0 := by simp [y,zero_wall,spigot_length]
  have hsea : y ∈ sea S.w T.r := gate_sub_sea hy
  have hd := shell_spigot_price hx hq.price
  have hk : Hol (H θ) (disc (life+S.w) y) :=
    hf.hol_space C.stage C.band θ _ hsea C.wide_fee (C.low_ball hsea)
  have d : Price (v+q-(life+S.w)) (H θ x - H θ y) :=
    hk.price_sub_disc
      (fun x hx => hf.price C.stage C.band θ p x
        (through_sea C.stage C.band C.wide_fee _ hsea (C.low_ball hsea) hx))
      (hd.high (lt_of_not_ge lo)) mem_kBall hd
  rw [eq _ _ hy,yw,zero_smul,sub_zero,eq _ _ hx] at d
  zprice [d,hq,rate]

theorem peel (d : ℕ) {H G : LabTen} (hf : Parcel S T H)
    (eq : ∀ θ x, x ∈ shell gate 1 → H θ x = kZ x ^ d • G θ x)
    (hol : ∀ θ u n, HolAt (fun z => G θ (spigot u n z)) 0) :
    (∃ J : LabTen, Parcel S T J ∧ ∀ θ x, x ∈ shell gate 1 → J θ x = G θ x) ∧
    ∀ v, (∀ θ x, x ∈ shell gate 1 → Price v (H θ x)) →
      ∀ θ x, x ∈ shell gate 1 → Price (v - d*2*life) (G θ x) := by
  induction d generalizing H with
  | zero =>
    simp only [pow_zero, one_smul] at eq
    exact ⟨⟨H,hf,eq⟩, fun v p θ x hx => by rw [← eq θ x hx]; simpa using p θ x hx⟩
  | succ d ih =>
    let F : LabTen := fun θ x => kZ x ^ d • G θ x
    have e (θ x) (hx : x ∈ shell gate 1) : H θ x = kZ x • F θ x := by
      rw [eq θ x hx, pow_succ',mul_smul]
    have w (θ u n) : HolAt (fun z => F θ (spigot u n z)) 0 := by
      have hz : HolAt (fun z => kZ (spigot u n z)) 0 := by
        simp only [spigot_z]
        exact ((HolAt.const 2).div
          (.add (.const _) (((HolAt.const _).add .id).pow 2)) (by norm_num)).sub (.const 1)
      exact (hz.pow d).smul (hol θ u n)
    obtain ⟨J,hj,j⟩ := C.drip hf e w
    obtain ⟨a,b⟩ := ih hj j
    refine ⟨a, fun v p => ?_⟩
    rw [Nat.cast_succ, show v - (↑d+1)*2*life = v - 2*life - d*2*life by karith]
    refine b _ (fun θ x hx => ?_)
    rw [j _ _ hx]
    exact C.drip_price hf e w θ (p θ) x hx

end Cup

/-! ## Assembling the handlers -/

namespace Cup

variable [ParcelTheory]

theorem make (C : Cup S T) {f : Burden} (hf : Parcel S T f.1) (hg : CompactK S T f.2)
    (hs : ∀ θ x, x ∈ shell gate 1 → (f.1 θ x).IsSymm)
    (hi : InvtT f.1 (shell gate 1)) (he : EvenK f.2) :
    Boxed S T f := by
  refine ⟨hf,hg,⟨?_,hs,?_,hi,?_,hg.wide.neat,he⟩⟩
  · have h := hf.smooth C.stage C.band
    exact {
      phase := fun x hx => h.phase x (gate_sub_sea hx)
      time := fun θ t x hx => h.time θ t x (gate_sub_sea hx)
      smooth := h.smooth.mono (Set.prod_mono Set.Subset.rfl gate_sub_sea)
    }
  · exact fun θ t x hx => hf.deck C.stage C.band θ t x (gate_sub_sea hx)
  · exact fun θ x hx => hf.neutral C.stage C.band _ _ _ (gate_sub_sea (sub hx))
      (C.small_short (cabin_radius hx))

variable [BridgeTheory] [GlyphTheory] [WidthTheory]
    [ArcTheory] [IntegrationTheory] [GenericTheory] [TimeTheory] [KmanTheory]

theorem handling (C : Cup S T) : Handling S T where
  make := C.make
  zero :=
    ⟨Batch.zero (o:=none) C.stage C.band,compact_zero,(burden_ops mass_pos small).neat_zero⟩
  add hf hg := ⟨hf.parcel.batch.add hg.parcel.batch C.stage C.band,
    compact_add hf.compact hg.compact, (burden_ops mass_pos small).neat_add hf.neat hg.neat⟩
  sub hf hg := by
    refine ⟨hf.parcel.batch.sub hg.parcel.batch C.stage C.band,
      ?_, (burden_ops mass_pos small).neat_sub hf.neat hg.neat⟩
    rw [Prod.snd_sub,sub_eq_add_neg]
    exact compact_add hf.compact (by simpa using compact_smul (-1) hg.compact)
  smul hf z :=
    ⟨hf.parcel.batch.const_smul C.stage C.band z,compact_smul z hf.compact,
      (burden_ops mass_pos small).neat_smul hf.neat z⟩
  relax ht e hf :=
    ⟨hf.parcel.batch.loosen C.stage C.band ht e,compact_relax e hf.compact,hf.neat⟩
  cabin := C.cost_inner
  inner hf := C.read_inner hf.parcel
  innerF hf := C.read_innerF hf.parcel
  wide {f} hf := ⟨(C.read_inner hf.parcel).wide,hf.compact.wide,
    ((cabin_ops C.seat small).dome (g:=f.1) (a:=f.2) hf.neat).1.sym⟩
  wideF hf := ⟨(C.read_innerF hf.parcel).wide,hf.compact.wide,
    ((cabin_ops C.seat small).inward hf.neat).1.sym⟩
  parcel_unroll := C.parcel_unroll
  inner_unroll := C.inner_unroll
  short_unroll := C.short_unroll
  outerF := C.parcel_outer
  solo := solo C.band
  flick := fun hb _ => flick C.band hb
  divide hf e w := by
    have h := C.peel 4 hf e w
    rwa [show (↑(4:ℕ):ℝ)*2 = 8 by norm_num] at h

end Cup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Wrap
