module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.View.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Balance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.StressBadge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Shuttle.RestoreShuttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Warp.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Amber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Pairing with the imaginary returns

ADS `demit`. With an assumed level of returns, read the Euler pairing
as a linear combination of imaginary returns with an extra-small
error. Field recovery is not needed here; we pair the approximate
density. Only the fore area and G band are needed.

* `share` is that part of each weighted imaginary return associated
  to integration across the portion under consideration.
* To see it in the pairing we can replace variation by pinned waves,
  then need only the positive-primary residual, Light components.
* Everything is given on the cylinder; the long box plays no real
  role in this step except for aligning averages in the pairing with
  those in the divergence identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Balance.Audit
open scoped XPay ZoomCalc.ZMove

open ZoomCalc Spool ZoomCalc.TabOp Wave Pal Function
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

open scoped Matrix

variable {b : Pict.House} {q : Glider.Book f} {s : Sweep b f} {a : Rail f}

abbrev Face := K × K × K
abbrev Spin := K × K
abbrev tag (f : Gateway) (j : f.Glider) : f.register.Label := .primary j 1

def phase (f : Gateway) (j) (z) :=
  KC.phase (f.road.arg (tag f j) (cyl f z))

/-- Oscillatory infinitesimal action on one wave. -/
def swing (p : K) (e : KC) (g : KM) :=
  (KC.I * (p : KC)) • e • g + (-(KC.I * (p : KC))) • (e • g).map conj

def term (q : Glider.Book f) (a : Rail f) (j : f.Glider) (p : K) (z : Spot) :=
  let y := (cyl f z).2.2
  swing p (phase f j z)
    (a.pin j (f.c.slowAngle y.1) • q.wave j y.2)

abbrev Halo (f : Gateway) (x) (j : f.Glider) := f.c.Halo (f.xSlot j.1) x

structure Sounds (q : Glider.Book f) (a : Rail f) (h : Spot → KM) (p : Vec f) : Prop where
  variation : LiftsOn h (View.Fore f)
  lifts : Lifts p
  price : Price (-chit f) p
  display (x) : x ∈ f.fore → ∃ l : Finset f.Glider, (∀ j, j ∈ l ↔ Halo f x j) ∧
    ∀ z, depth z = x →
    Price (candle f + 2 * View.margin f) (h z - ∑ j ∈ l, term q a j (p j) z)

structure Site (u : Fan.Ash b.active) (s : Sweep b f) (q : Glider.Book f) (a : Rail f)
    : Prop where
  valid : s.Valid u q
  funded : a.Funded
  flat : FlatPin f a.pin
  bright : Bright f q
  read {z} : z ∈ View.Fore f →
    bill s a z = s.r (fun _ => a) 0 (cyl f z)

def slip (s : Sweep b f) (q : Glider.Book f) (a : Rail f)
    (w : K) (j : f.Glider) (z : K × K) : K :=
  2 * (a.pin j w).re * (s.tails a j w * EE.pair (star (q.wave j z)) (q.pin j z)).im

def billow (s : Sweep b f) (q : Glider.Book f) (a : Rail f)
    (w : K) (j : f.Glider) (x : K) : K :=
  ∫ᶻ y, slip s q a w j (x,f.lap*y) ∂unitZ

def share (s : Sweep b f) (q : Glider.Book f) (a : Rail f) : Share f := fun i w j =>
  ∫ᶻ x in f.shoal i..f.deep i, billow s q a w j x

section
omit [Request] [Design] [Forecast]

variable {A R : Type} [Reps A R] {U : Set A} {m n : A → KM}

theorem lifts_pair (hm : LiftsOn m U) (hn : LiftsOn n U) :
    LiftsOn (fun x => EE.pair (m x) (n x)) U :=
  .sum (fun i _ => .sum (fun j _ => (hm.entry i j).mul (hn.entry i j)))

theorem lifts_star (hm : LiftsOn m U) : LiftsOn (fun x => star (m x)) U :=
  .matrix (fun i j => (hm.entry j i).conj)

theorem price_pair {m n : KM} {p q} (hm : Price p m) (hn : Price q n) :
    Price (p+q) (EE.pair m n) :=
  .sum (fun i _ => .sum (fun j _ => (hm i j).mul (hn i j)))

end

/-! ## Splitting the mass -/

namespace Site

open ZoomCalc.LiftsOn renaming id → lid
variable {u : Fan.Ash b.active} (v : Site u s q a)
include v

theorem pilot : q.Pilot := v.valid.prepped.ok.pilot
theorem ok : f.Usable := v.valid.prepped.usable

theorem lifts_slip (w) : Lifts (uncurry (slip s q a w)) :=
  ((LiftsOn.const 2).mul (((lid.fst.pair (.const w)).post v.funded.lift_pin).re)).mul
    (((((LiftsOn.const (0 : K)).pair (lid.fst.pair (.const w))).post
      (v.valid.walk v.funded.ready).lift_tails).mul
      (lifts_pair (lifts_star v.pilot.lift_wave) v.pilot.lift_pin)).im)

theorem supp {w j z} (h : slip s q a w j z ≠ 0) : Halo f z.1 j :=
  Amber.halo v.ok ((v.pilot.column j).core (y := z.2) (.inl (fun n =>
    h (by simp [slip, show q.wave j z = 0 from n, EE.pair]))))

variable [IntegrationTheory] [GenericTheory]

theorem lifts_billow (w) : Lifts (uncurry (billow s q a w)) :=
  LiftsOn.integralZ_finite
    ((lid.fst.fst.pair (lid.fst.snd.pair ((LiftsOn.const _).mul lid.snd))).post
      (v.lifts_slip w))

theorem both (w) :
    share s q a (some .wire) w + share s q a (some .gate) w = share s q a none w := by
  funext j
  rw [Pi.add_apply, add_comm]
  exact boxZ_add_k (((LiftsOn.const j).pair lid).post (v.lifts_billow w))

omit [IntegrationTheory] [GenericTheory] in
/-- Take imaginary parts in the normalization of the mark. -/
theorem yard (w j) :
    (∫ᶻ y in 0..f.lap, ∫ᶻ x in (-1 : K)..1, slip s q a w j (x,y)) =
      f.lap * image s q a w j := by
  have d : ∫ᶻ y in 0..f.lap, ∫ᶻ x in (-1 : K)..1,
      EE.pair (star (q.wave j (x,y))) (q.pin j (x,y)) = (f.lap : KC) * q.mass j :=
    (v.pilot.column j).yard
  simp only [slip, integralZ_const_mul, ← im_integralZ, integralZ_const_mul_c]
  rw [d, ← KC.ofK_mul]
  simp [image]
  ring

theorem whole (w) : share s q a none w = image s q a w := by
  funext j
  let g := billow s q a w j
  have l : Lifts g := ((LiftsOn.const j).pair lid).post (v.lifts_billow w)
  have supp (x) (h : g x ≠ 0) : x ∈ Set.Icc f.foreshore f.headland := by
    contrapose! h
    have e z : slip s q a w j (x,z) = 0 := by_contra fun n =>
      h (Amber.halo_box v.ok (v.supp n))
    simp [g,billow,e]
  have le : f.headland ≤ 1 := by zprice +sign [f.headland_exact, f.c.ω_pos]
  change ∫ᶻ x in f.foreshore..f.headland, g x = _
  rw [← Pal.int_restrict l f.foreshore_headland supp, Pal.int_restrict l
    (by norm_num : (-1 : K) ≤ 1) (fun x h =>
      ⟨(by linarith only [f.foreshore_pos] : -1 ≤ f.foreshore).trans (supp x h).1,
       (supp x h).2.trans le⟩)]
  have pos : 0 < f.lap := mul_pos v.ok.valid.regular.a.pos (mul_pos zero_lt_two K.pi_pos)
  apply mul_left_cancel₀ pos.ne'
  rw [← v.yard, integralZ_swap_finite
    (((LiftsOn.const j).pair (lid.snd.pair lid.fst)).post (v.lifts_slip w)),
    ← integralZ_const_mul]
  refine integralZ_congr fun x _ => ?_
  have map (y : K) : Cart.boxMap 0 f.lap y = f.lap * y := by
    change 0 + (f.lap - 0) * y = _
    ring
  rw [boxZ_eq_unitZ]
  · simp [map,g,billow,Cart.content_k]
  · exact ((LiftsOn.const j).pair ((LiftsOn.const x).pair lid)).post (v.lifts_slip w)

end Site

/-! ## Density on the scan -/

open Pouch T.Glide in
omit [Request] [Design] [Forecast] in
theorem real_den (b : Ann K) (p : K4) {m : KM} (h : m.map conj = m) :
    (den b p m).map conj = den b p m := by
  have e : ((matrix b p)⁻¹).map conj = (matrix b p)⁻¹ := by
    change ((((matrix b p)⁻¹)ᵀ)ᴴ) = _
    rw [Matrix.transpose_nonsing_inv, Matrix.conjTranspose_nonsing_inv]
    congr 1
    ext i j : 1
    exact KC.conj_ofK _
  rw [Pouch.den, Matrix.map_smul, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, e, h]
  simp [volJac]

def view (f : Gateway) (x w : K) (d : Face) (r : Spin) := f.scan x w (d,r)

theorem lifts_view (f : Gateway) (x w : K) : Lifts (uncurry (view f x w)) :=
  ((LiftsOn.const x).pair ((LiftsOn.const w).pair .id)).post f.lifts_scan

abbrev scanBill (s : Sweep b f) (a) (x w d) := bill s a ∘ view f x w d

namespace Site

variable {u : Fan.Ash b.active} (v : Site u s q a)
include v

theorem base : Wake.Base f b u s.slate (s.y (fun _ => a)) :=
  ⟨site v.valid,v.valid.plan,(v.valid.walk v.funded.ready).inc⟩

variable [Pict.Ledger]

theorem real (z) : (bill s a z).map conj = bill s a z :=
  real_den f.c.b z.2.2 (Matrix.ext fun i j => v.base.receipt.shape.real _ _ i j)

theorem periodic (x w d) (z r z') (hz : IntK z') :
    scanBill s a x w d (z+z',r) = scanBill s a x w d (z,r) := by
  let δ : Sky := ![0, 2*K.pi*z', 0]
  have beat : (b.frame .emit).beat δ := by
    refine ⟨?_, ?_⟩
    · change IntK (b.c.mz * (2*K.pi*z') / _)
      rw [mul_comm (2*K.pi), ← mul_assoc, mul_div_cancel_right₀ _
          (mul_pos zero_lt_two K.pi_pos).ne']
      exact v.valid.dusk.lawful.chance.mz_int.mul hz
    · exact .zero
  let k z := view f x w d (z,r)
  have e : (k (z+z')).2.1 = δ + (k z).2.1 := by
    ext i; fin_cases i <;> simp [k, view, δ, Gateway.scan]; ring
  change bill s a (k (z+z')) = bill s a (k z)
  unfold bill Wake.r Wake.bill Pouch.pullDen Wake.here Wake.pack
  rw [e, v.base.receipt.shape.sync.beat beat]
  rfl

theorem lifts_bill [PouchTheory] [RawTheory] [ArcTheory] :
    LiftsOn (bill s a) (View.Fore f) :=
  (v.base.r_width _).lifts.mono fun _ h => f.fore_anc h

omit [Pict.Ledger] in
theorem price_bill [PouchTheory] {t} (ht : 0 ≤ t) (cap : t ≤ 42*b.u)
    (e : s.Earn a t) {z} (hz : z ∈ View.Fore f) :
    Price (t - View.margin f) (bill s a z) :=
  (v.base.r_price (earn v.valid v.funded ht cap e) (f.fore_anc hz) _).mono
    (by linarith only [show Sweep.tax f + Wake.mist f ≤ View.margin f by xpay f.c.y.pos []])

end Site

/-! Translating the first of the two angles. -/
omit [Request] [Design] [Forecast] in
theorem axial_shift [IntegrationTheory] [GenericTheory]
    {F : Spin → KM} (l : Lifts F) (per : ∀ z r z', IntK z' → F (z+z',r) = F (z,r))
    (d : K) :
    integralZ unitZ F = ∫ᶻ r : Spin, F (r.1+d,r.2) ∂unitZ := by
  rw [unitZ_prod (l.mono (Set.subset_univ _)),
    unitZ_prod (((LiftsOn.id.fst.add (.const d)).pair LiftsOn.id.snd).post l)]
  symm
  refine unitZ_translate (f := fun z => ∫ᶻ r, F (z,r) ∂unitZ) d ?_
    (LiftsOn.integralZ_finite (l.mono (Set.subset_univ _)))
  intro z z' hz
  exact integralZ_congr fun r _ => per z r z' (hz ())

abbrev point (f : Gateway) (x w d) := (cyl f (view f x w d 0)).2.2
def offset (f : Gateway) (x w d) := (cyl f (view f x w d 0)).2.1 / (2*K.pi)

theorem cyl_spin (f : Gateway) (x w d r) :
    cyl f (view f x w d r) =
      f.road.spin (origin (point f x w d)) (offset f x w d + r.1,r.2) := by
  simp [Road.spin, offset, origin, point, cyl, view, Spool.eval, Gateway.scan, mul_add,
    mul_div_cancel₀ _ (mul_pos zero_lt_two K.pi_pos).ne', Chance.place]

theorem lifts_phase (f : Gateway) (x w d j) :
    Lifts (phase f j ∘ view f x w d) := by
  unfold phase Function.comp
  simp only [cyl_spin, Road.arg_def, Road.spin]
  zmove

theorem demodulate (ok : f.Usable) (x w d j r) :
    conj (phase f j (view f x w d r)) =
      KC.phase (-f.road.arg (tag f j) (origin (point f x w d))) *
      waveZ (-(f.road.pairFreq (tag f j))) (offset f x w d + r.1,r.2) := by
  rw [phase, cyl_spin, ok.won.keyed.arg_spin, KC.phase_add,
    ← conj_waveZ, map_mul, KC.conj_phase]
  rfl

namespace Site
variable {u : Fan.Ash b.active} (v : Site u s q a)
variable [Pict.Ledger] [PouchTheory] [RawTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
include v

theorem band {x} (hx : x ∈ f.fore) (w d j) :
    (∫ᶻ r, conj (phase f j (view f x w d r)) • scanBill s a x w d r ∂unitZ) =
      f.road.band (tag f j) (s.r (fun _ => a) 0) (point f x w d) := by
  rw [axial_shift _ _ (-offset f x w d), Road.band, fourierCoeffZ_apply, ← integralZ_csmul]
  · refine integralZ_congr fun r _ => ?_
    rw [demodulate v.ok, scanBill, Function.comp_apply, v.read hx, cyl_spin, mul_smul]
    simp only [← sub_eq_add_neg, add_sub_cancel, Prod.mk.eta]
  · have l : Lifts (scanBill s a x w d) :=
      v.lifts_bill.comp (((LiftsOn.const d).pair .id).post (lifts_view f x w)) (fun _ _ => hx)
    exact (lifts_phase ..).conj.smul l
  · intro z t n hn
    rw [v.periodic x w d z t n hn, demodulate v.ok, demodulate v.ok]
    have h : CartInt ((n,0) : Spin) := by
      rintro (_|_)
      · exact hn
      · exact IntK.zero
    have k := periodicZ_waveZ (v.ok.won.keyed.pair_int (tag f j)).neg
      (offset f x w d + z,t) _ h
    simp only [Prod.mk_add_mk, add_zero, add_assoc] at k
    simp only [k]

end Site

/-! ## A single tone -/

section
omit [Request] [Design] [Forecast]

theorem light_test {g : KM} (h : Glider.Light g) (n : KM) :
    EE.pair (star g) (Glider.lightTest n) = EE.pair (star g) n := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change star (g j i) * (if i = 1 ∨ j = 1 then 0 else n i j) = star (g j i) * _
  split
  · rename_i t
    rcases t with rfl|rfl
    · rw [h.symm.apply]; simp [h.axial]
    · simp [h.axial]
  · rfl

theorem swing_pair (p b : K) (e : KC) (g n : KM)
    (hg : g.IsSymm) (hn : n.map conj = n) :
    EE.pair n (swing p e ((b : KC) • g)) =
      let t := EE.pair (star g) (conj e • n)
      (KC.I * (p : KC) * ((b : KC) * conj t)) -
        (KC.I * (p : KC) * ((b : KC) * t)) := by
  have k : conj (EE.pair g n) = EE.pair (star g) n := by
    calc
      _ = EE.pair (g.map conj) (n.map conj) := by simp [EE.pair]
      _ = _ := by rw [hn, Amber.Sun.bar hg]
  have m : (e • (b : KC) • g).map conj = conj e • (b : KC) • star g := by
    rw [← Amber.Sun.bar hg]
    ext i j : 1
    simp
  simp only [swing, m, EE.pair_add, EE.pair_smul]
  rw [EE.pair_comm n, EE.pair_comm n, ← k, map_mul, starRingEnd_self_apply,
    starRingEnd_self_apply]
  ring

theorem swing_re (p b : K) (e : KC) (g n : KM)
    (hg : g.IsSymm) (hn : n.map conj = n) :
    (EE.pair n (swing p e ((b : KC) • g))).re =
      p * (2 * b * (EE.pair (star g) (conj e • n)).im) := by
  rw [swing_pair _ _ _ _ _ hg hn]
  simp
  ring

theorem pair_integral (g : KM) (n : Spin → KM) :
    EE.pair g (integralZ unitZ n) = ∫ᶻ r, EE.pair g (n r) ∂unitZ := by
  exact map_integralZ unitZ n
    (({ toFun := EE.pair g
        map_add' := EE.pair_add _
        map_smul' := fun c x => EE.pair_smul g x c } : KM →ₗ[KC] KC).restrictScalars K)

end

namespace Site

variable {u : Fan.Ash b.active} (v : Site u s q a)
include v

theorem light (j z) : Glider.Light (q.wave j z) := by
  have y : Glider.Ask f 1 (tag f j) 0 1 := {
    size := f.c.m.pos (by decide +kernel)
    gliding := ⟨rfl,rfl,Finsupp.single_eq_zero.not.mpr one_ne_zero⟩
    demand := ⟨.const _, fun _ => rfl, fun h => (h rfl).elim, fun h => (h rfl).elim,
      fun _ => .const _, fun _ _ _ => rfl⟩
    launch := ⟨⟨⟨.const _, fun _ => .const _⟩, fun _ _ => rfl⟩,
      fun _ => ⟨by decide, j, Or.inl rfl⟩⟩ }
  have t := (v.valid.prepped.ok.act.reply false y).light (0,z)
  rwa [tag, (v.pilot.column j).wave] at t

theorem beats (j) : Glider.Beats f.c (s.tails a j) := by
  have h := (v.valid.printed v.funded).ready
  have d k (hk : k ∈ MI.cap b.blank.cap) :=
    (h.row (MI.mem_cap.mp hk)).seals.tail j
  rw [show s.tails a j = (fun w => ∑ k ∈ MI.cap b.blank.cap, (s.sheet a).tail k j w)
    by funext; simp [Sweep.tails, Sheet.tails]]
  exact ⟨⟨.sum (fun k hk => (d k hk).regular.lifts),
    fun _ => Hol.sum (fun k hk => (d k hk).regular.hol _)⟩,
    fun hz w => Finset.sum_congr rfl fun k hk => (d k hk).deck hz w⟩

variable [Pict.Ledger] [PouchTheory] [RawTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]

abbrev xy (f : Gateway) (x : K) (d : Face) := (x,f.lap*d.1)

theorem read_tone {x} (hx : x ∈ f.fore) (w d j p) (hj : Halo f x j) :
    (∫ᶻ r, (EE.pair (scanBill s a x w d r) (term q a j p (view f x w d r))).re ∂unitZ) =
      p * (2 * (a.pin j w).re *
        (EE.pair (star (q.wave j (xy f x d)))
          (q.mark false (tag f j) (s.tails a j) (point f x w d))).im) := by
  have hp : point f x w d ∈ f.bench :=
    let m := v.ok.won.good.halo_middle v.ok.valid.room hj
    ⟨m.bed,m.range⟩
  have light := v.light j (xy f x d)
  rw [← light_test light, ← (v.valid.walk v.funded.ready).test_pin 0 j hp,
    light_test light, ← v.band hx w d j, pair_integral, im_integralZ,
    ← integralZ_const_mul, ← integralZ_const_mul]
  refine integralZ_congr fun r _ => ?_
  rw [term, view, Pal.scan_slow]
  conv_lhs => rw [← Pal.flat_real v.flat]
  exact swing_re _ _ _ _ _ light.symm (v.real _)

theorem price_tone {t} (e : s.Earn a t)
    {x} (hx : x ∈ f.fore) (w d j) {p} (hp : Price (-chit f) p) (hj : Halo f x j) :
    Price (bonus f t)
      ((∫ᶻ r, (EE.pair (scanBill s a x w d r) (term q a j p (view f x w d r))).re ∂unitZ) -
        p * slip s q a w j (xy f x d)) := by
  have hpw := Pal.flat_exact v.flat j w
  have n : Price (-nick f) (star (q.wave j (xy f x d))) :=
    fun r c => (v.bright.wave j _ c r).conj
  have g := (v.pilot.slow j (v.beats j) (e.1 j)).pin (point f x w d)
  rw [Pi.sub_apply, show f.c.slowAngle (point f x w d).1 = w from Pal.scan_slow ..] at g
  rw [v.read_tone hx w d j p hj, slip, ← mul_sub, ← mul_sub,
    ← EE.pair_smul, ← KC.sub_im, ← EE.pair_sub]
  have two : Price 0 (2:K) := .ofNat _
  refine (hp.mul ((two.mul hpw.price).mul (price_pair n g).im)).mono ?_
  unfold bonus
  linarith only [show chit f + nick f + View.margin f ≤ f.c.f * f.c.m.v 234.5 by xpay f.c.y.pos []]

end Site

/-! ## Reading variation -/

theorem lifts_term (q : Glider.Book f) (a : Rail f) (j p x w d) :
    Lifts (term q a j p ∘ view f x w d) := by
  have key (e : Spin → KC) (g : KM) (h : Lifts e) : Lifts (fun r => swing p (e r) g) := by
    have l := h.smul (LiftsOn.const g)
    exact ((LiftsOn.const _).smul l).add
      ((LiftsOn.const _).smul (.matrix fun i j => (l.entry i j).conj))
  exact key _ (a.pin j (f.c.slowAngle (point f x w d).1) • q.wave j (point f x w d).2)
    (lifts_phase f x w d j)

def contact (s : Sweep b f) (a : Rail f) (h : Spot → KM) (z : Spot) :=
  EE.pair (bill s a z) (h z)

namespace Site

variable [Pict.Ledger] [PouchTheory] [RawTheory] [ArcTheory]
variable {u : Fan.Ash b.active} (v : Site u s q a)
variable {h p} (S : Sounds q a h p)
include v S

theorem lifts_contact : LiftsOn (contact s a h) (View.Fore f) :=
  lifts_pair v.lifts_bill S.variation

variable [IntegrationTheory] [GenericTheory]
variable {t} (ht : 0 ≤ t) (cap : t ≤ 42*b.u) (e : s.Earn a t)
include ht cap e

theorem pair_view {x} (hx : x ∈ f.fore) (w d) :
    Price (bonus f t) ((∫ᶻ r, (contact s a h (view f x w d r)).re ∂unitZ) -
      dot p (fun j => slip s q a w j (xy f x d))) := by
  obtain ⟨l,key,cost⟩ := S.display x hx
  rw [dot, tabInt_finset (f := fun j => p j * slip s q a w j (xy f x d)) l
    (fun j hj => mul_eq_zero_of_right _ (by_contra fun n => hj ((key j).mpr (v.supp n))))]
  refine Price.sub_trans ?_ (show Price (bonus f t)
    ((∑ j ∈ l, ∫ᶻ r, (EE.pair (scanBill s a x w d r)
      (term q a j (p j) (view f x w d r))).re ∂unitZ) - _) from ?_)
  · rw [← integralZ_sum, ← integralZ_sub, ← zero_add (bonus f t)]
    have lc : Lifts (view f x w d) := ((LiftsOn.const d).pair LiftsOn.id).post (lifts_view f x w)
    refine price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
      ((((v.lifts_contact S).comp lc (fun _ _ => hx)).re.sub (.sum (fun _ _ =>
        (lifts_pair (v.lifts_bill.comp lc (fun _ _ => hx)) (lifts_term ..)).re))).mono
          (Set.subset_univ _)) (fun r _ => ?_)
    rw [← KC.re_sum, ← EE.pair_sum, ← KC.sub_re, contact, scanBill, Function.comp_apply,
      ← EE.pair_sub]
    exact (price_pair (v.price_bill ht cap e hx) (cost _ rfl)).re.mono
      (by unfold bonus; linarith only)
  · rw [← Finset.sum_sub_distrib]
    exact Price.sum fun j hj => v.price_tone e hx w d j (S.price j) ((key j).mp hj)

open ZoomCalc.LiftsOn renaming id → lid

omit v ht cap e [Pict.Ledger] [PouchTheory] [RawTheory] [ArcTheory] [IntegrationTheory] in
private theorem integrate {I R : Type} [Reps I R] (μ : MeasureZ I) [μ.Finite]
    (mass : Price 0 μ.mass) {p₀ : ℝ} {g : I → K} {m : I → Vec f}
    (lg : LiftsOn g μ.set) (lm : Lifts (uncurry m))
    (cost : ∀ i ∈ μ.set, Price p₀ (g i - dot p (m i))) :
    Price p₀ (integralZ μ g - dot p (fun j => ∫ᶻ i, m i j ∂μ)) := by
  have swap : (∫ᶻ i, dot p (m i) ∂μ) = dot p (fun j => ∫ᶻ i, m i j ∂μ) := by
    unfold dot
    rw [integralZ_swap_finite]
    · simp only [integralZ_const_mul]
    · exact ((lid.snd.post S.lifts).mul lm).mono (Set.subset_univ _)
  rw [← swap, ← integralZ_sub, ← zero_add p₀]
  exact price_integralZ_finite mass
    (lg.sub (((lid.snd.post S.lifts).tabDot lm).mono (Set.subset_univ _))) cost

theorem pair_mean {x} (hx : x ∈ f.fore) (w) :
    Price (bonus f t)
      ((f.mean (contact s a h) x w).re - dot p (fun j => billow s q a w j x)) := by
  let G := fun (z : Face × Spin) => (contact s a h (view f x w z.1 z.2)).re
  let m (d : Face) (j) := slip s q a w j (xy f x d)
  have l : Lifts G := ((v.lifts_contact S).comp (lifts_view f x w) (fun _ _ => hx)).re
  have lm : Lifts (uncurry m) :=
    (lid.snd.pair ((LiftsOn.const _).pair ((LiftsOn.const _).mul lid.fst.fst))).post
      (v.lifts_slip w)
  have b : (fun j => billow s q a w j x) = (fun j => ∫ᶻ d, m d j ∂unitZ) := by
    funext j
    rw [unitZ_prod (f := fun d => m d j) ((lid.pair (.const j)).post lm)]
    simp only [m, xy, unitZ_const]
    rfl
  rw [b, Gateway.mean, re_integralZ]
  change Price _ (integralZ unitZ G - _)
  rw [unitZ_prod (l.mono (Set.subset_univ _))]
  exact integrate S unitZ (by rw [unitZ_mass]; exact Price.one)
    (LiftsOn.integralZ_finite (l.mono (Set.subset_univ _))) lm
    (fun d _ => v.pair_view S ht cap e hx w d)

/-- The integrated pairing used for recovery. -/
theorem pairing (i w) :
    Price (bonus f t) (test s a h i w - dot p (share s q a i w)) := by
  have o := (f.parts_order i).2.1
  have d : (boxZ (f.shoal i) (f.deep i)).set ⊆ f.fore := by
    rw [boxZ_set_k, Set.uIcc_of_le o]; exact f.part_fore i
  rw [test, Gateway.area, re_integralZ]
  refine integrate S _ ?_
    (((f.lift_window (v.lifts_contact S) w).mono d).re)
    ((lid.snd.pair lid.fst).post (v.lifts_billow w))
    (fun _ hx => v.pair_mean S ht cap e (d hx) w)
  rw [boxZ_mass_k]
  exact ((f.fore_price (f.part_fore i ⟨o, le_rfl⟩)).sub
    (f.fore_price (f.part_fore i ⟨le_rfl,o⟩))).mono (by xpay f.c.y.pos [])

end Site

/-! ## Using a spectral display -/

open View View.Orbit

omit [Request] [Design] [Forecast] in
private theorem swing_price {p : K} {e : KC} {m n : KM}
    {d t} (hp : Price d p) (he : Price 0 e) (h : Price t (m-n)) :
    Price (d+t) (swing p e m - swing p e n) := by
  rw [swing, swing, add_sub_add_comm, ← smul_sub, ← smul_sub (-(KC.I * (p : KC)))]
  have c : Price d (KC.I * (p : KC)) := by simpa using Price.I.mul hp.ofK
  have a : Price t (e • m - e • n) := by simpa [smul_sub] using he.smul h
  refine (c.smul a).add (c.neg.smul ?_)
  intro i j
  simpa using (a i j).conj

set_option backward.isDefEq.respectTransparency.types false in
theorem sounds [FourierTheory] [IntegrationTheory] [GenericTheory]
    {P : Page f} {r : Score f.register K} {g h} (v : Stage P r g h) (l : Lifts r.g) :
    Sounds P.q P.a h r.g where
  variation := v.wide.lifts
  lifts := l
  price := v.gPrice
  display x hx := by
    obtain ⟨t,ht⟩ := (Ink.gold.finite v.won v.room (0,x,0)).exists_finset_coe
    have k : ∀ j, j ∈ t ↔ Halo f x j := Set.ext_iff.mp ht
    refine ⟨t,k,?_⟩
    rintro z rfl
    change Price _ (h z - ∑ j ∈ t, term P.q P.a j (r.g j) z)
    have price : candle f + 2*View.margin f ≤ Stage.hitPrice f .gold := by
      rw [Stage.hitPrice,Ink.base]; xpay f.c.y.pos []
    by_cases b : Fuzzy (depth z) f.c.bedTop
    · have a : seat f z ∈ f.bench := View.act_of_fore hx b
      refine ((v.shows (i := .gold) a trivial (fun j => (k j).2)).kick.mono price).sub_trans ?_
      rw [← Finset.sum_sub_distrib]
      refine Price.sum fun j _ => ?_
      have e : (P.tone r z (i := .gold) j).kick z =
          swing (r.g j) (phase f j z) (P.goldLane j (seat f z)) := by
        simp [Page.tone,Ink.label, Tone.kick,Tone.cost, swing]; rfl
      rw [e]
      exact (swing_price (v.gPrice j) (Price.phase _) (v.pinWave a j)).mono (by xpay f.c.y.pos [])
    · have n : t = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
        b (v.won.good.halo_middle v.room ((k j).1 hj)).bed.2
      rw [n]
      simpa using (v.shows_aft (u := z) hx b).kick.mono price

/-!
## Proof of the sample conditions

The remaining inputs are:
* transporting residual density to the cylinder (`Site.read`);
* `Issued` (singleton and origin facts, with price support).
-/

open Warp

def booklet (s : Sweep b f) (q : Glider.Book f) (a : Rail f) (lam : KC) : Page f where
  σ := b.blank.Stamp
  cap := b.blank.cap
  lam := lam
  q := q
  a := a
  s := s.sheet a
  year := b.z.year
  txn := b.blank.txn

namespace Site

private theorem rel {r : Rate f} (valid : r.Valid) (z) :
    Lifts (r.rel z) ∧ Price (-chit f) (r.rel z) := by
  have e : -chit f ≤ -2*f.c.circuitFee := by xpay f.c.y.pos []
  cases valid with
  | compat _ p _ | dual _ _ p _ =>
    exact ⟨p.lift_rel.tabRow z, fun _ => (p.price_rel z _).mono e⟩

variable {u : Fan.Ash b.active} (v : Site u s q a)
include v

private theorem link {r : Rate f} (valid : r.Valid) (z) :
    Lifts (charge r z) := by
  have p : Lifts _ := (((LiftsOn.id.pair (.const (r.part.getD .wire))).inr.post
    v.ok.won.good.lift_port).post f.lift_crew)
  exact p.word_dot (LiftsOn.id.snd.post (rel valid z).1)

open Pict Pouch in
set_option backward.isDefEq.respectTransparency.types false in
private theorem eval (lam : KC) {z : Spot} (hz : seat f z ∈ f.bench) :
    Balance.field s a z =
      ∑ d ∈ MI.cap b.blank.cap, (booklet s q a lam).layer d (cyl f z) := by
  have w := v.valid.walk v.funded.ready
  rw [Balance.field, Wake.g, Slate.g_eval, ← Panel.eval_add, Wake.field,
    Panel.eval, Finset.sum_apply, Pouch.pull, Finset.sum_apply, Pouch.cov,
    Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have r := w.row (MI.mem_cap.mp hd)
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, mul_add, add_mul, smul_add]
  exact congrArg₂ (· + ·) (r.bg hz 0 _) (r.y hz 0 _)

variable [Pict.Ledger] [PouchTheory] [RawTheory] [ArcTheory]

theorem calm : Calm f (Balance.field s a) where
  valid := v.ok.valid
  wide := ((v.base.g_width 0).restrict (fun _ h => f.fore_anc h)).mono (by xpay f.c.y.pos [])
  nominal h := nom_sound v.ok h
  healthy h := (v.base.g_healthy (f.fore_anc h) 0).mono (by xpay f.c.y.pos [])
  cost h := (v.base.g_nom (f.fore_anc h) 0).mono (by xpay f.c.y.pos [])

variable {lam : KC} (k : (booklet s q a lam).Issued)
include k

theorem stage {r : Rate f} (valid : r.Valid) {z h} (w : Worker s a r z h) :
    Stage (booklet s q a lam) (r.score z) (Balance.field s a) h where
  toIssued := k
  free := rfl
  ePrice _ := Stress.price_dot (fun j _ => (rel valid z).2 j)
  gPrice := (rel valid z).2
  eval := v.eval lam
  hums e := w.hums e
  rotate e := w.sector e
  calm := v.calm
  wide := worker_wide w
  read i := (w.boundary i).congr (fun _ => boundary_eq v.calm.wide (worker_wide w) i)
  aft {z} e aft :=
    ⟨(w.aft e aft).mono (by xpay f.c.y.pos []), Wake.ga f b z.2.2, fun y hy => by
      rw [← hy]
      exact (v.base.g_aft (z := y) (f.fore_anc (by rw [depth,hy]; exact e))
        (by rw [depth,hy]; exact aft) 0).mono (by xpay f.c.y.pos [])⟩

theorem sample [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory]
    [ElemTheory] [FourierTheory] :
    Sample s q a (share s q a) where
  wide := v.calm.wide
  gold h w := (v.stage k h w).gold (rel h _).1
  red h w := (v.stage k h w).red (v.link h _)
  whole := v.whole
  both := v.both
  pairing ht cap e := fun h w => v.pairing (sounds (v.stage k h w) (rel h _).1) ht cap e _

end Site
end Balance.Audit
end

/-! ## Concluding balance theory -/

open ZoomCalc Balance Balance.Audit Wave

variable [Request] [Design] [Forecast] [Zoom]
variable [Pict.Ledger] [PouchTheory] [RawTheory] [ArcTheory]
variable [IntegrationTheory] [GenericTheory] [TransferTheory] [FilterTheory]
variable [ElemTheory] [FourierTheory] [Shuttle.Theory] [Stress.Badge]

theorem samples {b : Pict.House} {u : Fan.Ash b.active} {f : Gateway}
    {q : Glider.Book f} {s : Sweep b f}
    (v : s.Valid u q) : Samples s q := by
  intro bright a funded flat sharp
  have h := v.printed funded
  have k := h.ready.findings
  have bookletIssued : (booklet s q a b.lamP).Issued :=
    ⟨h.ready, h.paid, v.calendar, fun h₁ h₂ h₃ h₄ => (k.origin h₁ h₂ h₃ h₄).2,
     k.pin, k.sl_zero (i := .trace) id, flat, sharp, bright⟩
  refine ⟨_, Site.sample (u := u) ⟨v,funded,flat,bright,?_⟩ bookletIssued⟩
  have w : Wake.Base f b u _ _ := ⟨site v,v.plan,(v.walk funded.ready).inc⟩
  have d := w.receipt.shape.sync
  intro z hz
  exact (Shuttle.whole v.prepped.usable).eval
    (by rw [w.chance]; exact d) .den 0 _ _ _ (f.anc_band w.valid (f.fore_anc hz))

theorem makeTheory [Warp.Theory] [SW.Theory] [Geo.MeridianTheory] : Theory where
  decoder v := recovery v (fun h => Warp.Theory.existence v h) (samples v)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Ward.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward
