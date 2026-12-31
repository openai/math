module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardFund
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.JSysWardAffine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerAccess
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.Mint

/-!
# Funding high rescue at a junction

For raising the accuracy in ADS `jbelt`; on
availability of the physical dictionary. Given the compatible
studio and junction (`Ticket` etc.), use a hard rescue option from
the D annulus station as follows.

1. The junction loader offers hard edits localized even on a narrow
   angular aperture. Cf. `Flap`, an angular averaging cutoff
   function there (useful for curing solvability obstructions).
2. Send the hard edit demand from the junction, using a reserved
   booth and an aperture in which its operating conditions are ideal
   (`Tender`). Need spectra and localization (the tape),
   Bianchi compatibility (including at every rotation used for
   the spectra), support, synchronicity, widths, and fees.
3. Use the prescription. It too is demanding about such criteria,
   and we want the effect on the equation of making such an edit
   even in conjunction with other metric improvements.
4. Pick the actual booth and aperture using annular chamber geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section

open ZoomCalc D

namespace Chamber

variable [Zoom]

/-! ## Aperture cutoff -/

namespace FlapCut

open T.Glide (Turn)

def cap (p : ℝ) (x : K) : K :=
  radialCutZ p (K.sin (x / 2))

variable {p : ℝ}

theorem half {x : K} (h : High p x) : High p (x / 2) :=
  h.of_abs_le (by rw [abs_div, abs_of_pos (zero_lt_two (α := K))]; exact half_le_self (abs_nonneg _))

theorem wide [RawTheory] [ArcTheory] [ElemTheory] (hp : 0 ≤ p) : UniformZ p (cap p) := by
  have hr : UniformZ p (radialCutZ (A := K) p) :=
    ⟨lifts_radialCutZ _, hol_radialCutZ p⟩
  have hs : UniformZ 0 K.sin := ⟨LiftsOn.id.sin, hol_sin⟩
  have hd : UniformZ p (fun x : K => x / 2) := by
    simp_rw [div_eq_mul_inv]
    exact UniformZ.id.linear (LinearMap.mulRight K (2:K)⁻¹)
  have map x : Set.MapsTo (fun x : K => x / 2) (disc p x) (disc p (x / 2)) := by
    intro y hy
    change High p (y / 2 - x / 2)
    rw [← sub_div]; exact half hy
  exact hr.comp (hs.comp hd fun x _ hy => High.mono (map x hy) hp)
    fun x _ hy => High.of_abs_le (map x hy) (K.abs_sin_sub_sin_le ..)

theorem periodic (x : K) {t} (h : Turn t) :
    cap p (x + t) = cap p x := by
  have ht : K.sin (t / 2) = 0 := K.sin_eq_zero_iff_intK.mpr (by rw [div_div]; exact h)
  rw [cap, cap, add_div]
  rcases abs_eq_abs.mp (K.abs_sin_add_of_zero ht (x / 2)) with k | k
  · rw [k]
  · rw [k, radialCutZ_neg]

theorem support {x} (h : cap p x ≠ 0) :
    ∃ t, Turn t ∧ Price p (x - t) := by
  obtain ⟨n, hn, hx⟩ := price_sin_iff.mp (radialCutZ_support h)
  refine ⟨n * (2*K.pi), ?_, ?_⟩
  · rw [Turn, mul_div_cancel_right₀ _ (mul_pos zero_lt_two K.pi_pos).ne']
    exact hn
  rw [show x - n * (2*K.pi) = (x/2 - n*K.pi) + (x/2 - n*K.pi) by ring]
  exact hx.add hx

variable [ArcTheory] [ElemTheory] [RawTheory]
  [IntegrationTheory] [GenericTheory] {w : ℝ}

theorem mass (hp : 0 ≤ p) (hw : p < w) (σ : K) :
    mon w ≤ ∫ᶻ t, cap p (2*K.pi*t - σ) ∂unitZ := by
  let f t := cap p (2*K.pi*t)
  have hl : Lifts f :=
    (wide hp).lifts.comp ((LiftsOn.const _).mul .id) (Set.mapsTo_univ ..)
  have per : PeriodicZ f := by
    intro x z hz
    unfold f
    rw [mul_add]
    exact periodic _ (by
      rw [Turn, mul_div_cancel_left₀ _ (mul_pos zero_lt_two K.pi_pos).ne']
      simpa using hz)
  have e : (fun t => cap p (2*K.pi*t - σ)) = fun t => f (t + -σ / (2*K.pi)) := by
    funext t
    unfold f
    rw [mul_add, mul_div_cancel₀ _ (mul_pos zero_lt_two K.pi_pos).ne', sub_eq_add_neg]
  rw [e, unitZ_translate _ per hl]
  change mon w ≤ integralZ (boxZ 0 1) f
  rw [← boxZ_add_k (b := mon w) (hl.mono (Set.subset_univ _))]

  have flat : Set.EqOn f (fun _ => 1) (boxZ 0 (mon w)).set := by
    rw [boxZ_set_k, Set.uIcc_of_le (mon_pos _).le]
    intro t ht
    have pt : Price w t := (Price.mon w).of_le ht.1 ht.2
    apply radialCutZ_one
    rw [show 2 * K.pi * t / 2 = K.pi * t by ring]
    exact (((show Price 0 K.pi from Price.real _).mul pt).sin_of).high (by simpa)
  rw [integralZ_congr flat, integralZ_const, boxZ_mass_k, smul_eq_mul,
    mul_one, sub_zero, le_add_iff_nonneg_right]
  have le : mon w ≤ 1 := by simpa using (mon_strictAnti (hp.trans_lt hw)).le
  have : (boxZ (mon w) 1).Pos := boxZ_pos_of_le (fun _ => le)
  exact integralZ_nonneg ((hl.mono (Set.subset_univ _)).integrableZ)
    (fun _ _ => radialCutZ_nonneg ..)

theorem exists_flap [Request] [Design] [Forecast] (s : Stage) (σ : K) :
    ∃ χ, Flap s σ χ := by
  let p := s.fy s.w
  let w := s.bandN / 2
  have hp : 0 ≤ p := by unfold p; eprice [s.weight_pos]
  have hw : p < w := by unfold p w; eprice [s.weight_pos]
  let m := ∫ᶻ t, cap p (2*K.pi*t - σ) ∂unitZ
  have h : mon w ≤ m := mass hp hw σ
  have pos := (mon_pos _).trans_le h
  have inv : Price (-w) m⁻¹ := Price.of_mon (by
    rw [mon_neg, abs_of_pos (inv_pos.mpr pos)]
    exact inv_anti₀ (mon_pos _) h)
  refine ⟨fun x => m⁻¹ * cap p (x - σ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sub_eq_add_neg]
    exact (((wide hp).translate _).linear (LinearMap.mulLeft K m⁻¹)).mono hw.le
  · intro x
    exact ((inv.mul (price_radialCutZ _ _)).mono (add_zero (-w)).ge)
  · intro x t ht
    rw [add_sub_right_comm, periodic _ ht]
  · intro x hx
    exact support (right_ne_zero_of_mul hx)
  · intro x
    exact mul_nonneg (inv_nonneg.mpr pos.le) (radialCutZ_nonneg ..)
  · rw [integralZ_const_mul]
    exact inv_mul_cancel₀ pos.ne'

end FlapCut

open D.Studio D.Studio.Rescue
open scoped ComplexConjugate

/-! ## Hard card on an aperture -/

variable [Request] [Design] [Forecast]
  (C : Chamber) (s : Stage) (A : C.Allow)
  (σ : K) (b : Booth C.full)

/-- A single hard rescue option, localized to an aperture suitable for
use in a junction. Includes the rotations and the support condition
that will be needed for slot edits on a wind. -/
structure Tender : Prop where
  card : HardCard ∅ C.z 0 b
  ring : C.AllowsTassel s σ
  hard (a X) : X ∈ C.tussock s σ → Rescue.Hard (b.wing (still a)) X
  allow : ∀ i ∈ b.slots, ∀ X,
    (∀ (a : Sky) X', a.turn.pos X' = X → X' ∈ C.tussock s σ) →
      X ∈ A i
  sync (a : Sky) : b.sync (still a) 0 a.turn
  period (a : Sky) : Period s a → b.sync 0 0 a.turn

namespace Tender

abbrev SeatIndex := Seat Unit (Fin 3)

abbrev atSky (a : Sky) : SeatIndex := ((), a)

/-- Make an order with a witness for each sky. -/
def order {B : Book} (v : Speed B) (k : ℕ) : Order Unit (Fin 3) where
  sky := still ∘ Prod.snd
  tape := C.sashTape s v k s.lastBand σ
  pair i j φ :=
    j = atSky 0 ∧
    (φ = Sky.turn i.2 ∨ (i = atSky 0 ∧ ∃ a, Period s a ∧ φ = a.turn))

variable {C s A σ b} {B : Book} {v : Speed B} {k : ℕ} {r : ℝ} {q : ℝ}
  {G : Rest} {w : ℝ} {j : Metric}
  (t : C.Ticket s G w j) (lt : C.LoaderTicket s)
  (y : C.Yard s v r k σ) (h : Tender C s A σ b)

lemma test {f} : (order C s σ v k).P f ↔ C.Sash s v k s.lastBand σ (f ()) := by
  change C.sashTape s v k s.lastBand σ (MI.basis ()) f ↔ _
  rw [sashTape, MI.size_basis]
  rfl

include y h in
lemma armor : Rescue.Armor C.z b (order C s σ v k) where
  mild := mild_still
  sound := y.sound
  star hf := test.mpr (y.star (test.mp hf))
  wide hf _ := y.wide (test.mp hf)
  sync {i j φ} hp := by
    rcases hp with ⟨rfl, hp⟩
    change b.sync (still _) (still 0) _
    rw [still_zero]
    rcases hp with rfl | ⟨rfl, a, ha, rfl⟩
    · exact h.sync _
    simpa using h.period a ha

lemma frozen {d} (bd : C.Cut s d) : UniformZ C.gauge d := by
  have := uniform_freeze bd.wide 0
  change UniformZ C.gauge ((0 : Sky).turn.pull d) at this
  rwa [Sky.turn_zero, Rotate.Iso.pull_ident] at this

variable {d : MF}

include t in
lemma venue_metric (x) : EE.Spot.IsMetricAt (C.full.venue 0) x where
  nice l m := ((t.full.venue_uniform 0).entry l m).holAt _
  eventually_isSymm := Filter.Eventually.of_forall fun x =>
    (t.full.venue_background _ x).symmetric
  det_ne hd := by simpa [hd] using (t.full.venue_background 0 x).negative

include t lt in
lemma compatible [Cal.ZoomTheory] [EE.Theory] (bd : C.Cut s d)
    (hd : Price q (Raw.div (C.full.venue 0) d)) (a : Sky) :
    Price q (Raw.div (C.full.venue (still a)) (a.turn.pull d)) := by
  have e := (lt.rotates a 0).venue
  rw [add_zero] at e
  rw [e]
  intro x
  have n : Cal.niceM d (a.turn.pos x) := fun l m => ((frozen bd).entry l m).holAt _
  have p : Price 0 a.turn.mc.transpose := fun l m => a.turn.affine_price_mc m l
  rw [Raw.div, a.turn.affine_div (venue_metric t _) n]
  exact (p.mulVec (hd _)).mono (zero_add q).ge

omit [Request] [Design] [Forecast] in
def spin (d : MF) (i : SeatIndex) : MF := (Sky.turn i.2).pull d

omit [Request] [Design] [Forecast] in
lemma center (d : MF) : spin d (atSky 0) = d := by
  simp [spin]

include t lt y h in
/-- Rotate the tensorial demand to all sky seats and apply with
the sash tape. -/
theorem demand [Cal.ZoomTheory] [EE.Theory] (bd : C.Boxed s v r k d)
    (pack : ∀ l m, C.Sash s v k s.lastBand σ
      (fun z => z.1.turn.pull d z.2 l m))
    (dp : Price q d) (dv : Price (q + s.fy (c 190)) (Raw.div (C.full.venue 0) d)) :
    HardDemand C.z b (order C s σ v k) q (spin d) where
  armor := armor y h
  support hf _ a X ne := h.hard _ _ (y.support (test.mp hf) a X ne).1
  tensor := {
    symm i x := unmat_sym _ (bd.sym _)
    real i x := unmat_real _ (fun l m => congrArg (fun f : MF => f ((Sky.turn i.2).pos x) l m) bd.real)
    rows l m := test.mpr (pack l m)
    rotate := by
      rintro i j φ ⟨rfl, hp⟩
      rw [← Rotate.Iso.pull_eq_iff, center]
      rcases hp with rfl | ⟨rfl, a, ha, rfl⟩
      · rfl
      rw [center, bd.periodic a ha]
  }
  price _ := iso_pull_price _ dp
  compatible i := by
    rw [t.currency.future]
    exact compatible t lt bd.toCut dv i.2

/-! ## Reading the reply -/

lemma sky_pair (a) : (order C s σ v k).pair (atSky a) (atSky 0) a.turn := ⟨rfl, .inl rfl⟩
lemma period_pair {a} (ha : Period s a) : (order C s σ v k).pair (atSky 0) (atSky 0) a.turn :=
  ⟨rfl, .inr ⟨rfl, a, ha, rfl⟩⟩

include t y in
lemma tail_zero {f} (hf : (order C s σ v k).P f) {X} (hx : C.ann.level X ≤ -2 * s.front) :
    f () (0, X) = 0 := by
  by_contra n
  have le := (y.support (test.mp hf) 0 _ n).2
  have front : 0 < s.front := mon_pos _
  linarith only [hx, le, t.proper.positive_xJ, front]

lemma pull_pair {H} (m : Tensor (order C s σ v k) H) {i j φ} (hp : (order C s σ v k).pair i j φ) :
    φ.pull (H j) = H i :=
  (φ.pull_eq_iff ..).mpr (m.rotate hp)

include t y in
lemma box {H} (m : Tensor (order C s σ v k) H) : C.Boxed s v r k (H (atSky 0)) := by
  have hs l n : C.Sash s v k s.lastBand σ
      (fun z => z.1.turn.pull (H (atSky 0)) z.2 l n) := by
    simp_rw [pull_pair m (sky_pair _)]
    exact test.mp (m.rows l n)
  exact {
    wide := UniformZ.matrix fun l n => y.wide (hs l n)
    periodic a ha := pull_pair m (period_pair ha)
    tail hx := Matrix.ext fun l n => tail_zero t y (m.rows l n) hx
    sym := m.symm _
    real := funext fun X => Matrix.ext (m.real _ X)
    cargo l n := y.copper (hs l n) }

variable {U : SeatIndex → C.full.Program}

lemma in_sash (f : Signal b (order C s σ v k) U) (i) : C.Sash s v k s.lastBand σ
    (fun z => U (atSky 0) i (z.1.turn.pos z.2)) := by
  simp_rw [f.rotate (sky_pair _)]
  exact test.mp (f.fields i)

include t y h in
lemma plays (f : Signal b (order C s σ v k) U) (hq : 40.1 * C.p ≤ q)
    (fee : Price (q - s.fy (c 194) - 24*C.p) (U (atSky 0))) :
    C.Plays s A (U (atSky 0)) where
  paired := f.real _
  wide i := y.wide (in_sash f i)
  price i := (fee i).mono (by
    have : C.z.x * c 194 ≤ 0.1 * C.p := by eprice [C.z.pos]
    rw [t.currency.future] at this
    change s.fy (c 194) ≤ 0.1 * C.p at this
    linarith only [this, hq])
  periodic a ha := f.rotate (period_pair ha)
  support i X ne := by
    have hi : i ∈ b.slots := by
      by_contra n
      exact ne (congrFun (f.outside _ n) _)
    apply h.allow i hi
    rintro a X' rfl
    exact (y.support (in_sash f i) a X' ne).1

variable [RawTheory] [HullTheory] [Logic.Theory]

include t in
/-- Superpose the other metric edit while using the program. The residual
change sees its bare linearization in addition to the hard response. -/
lemma payout {H : MF} {f : C.full.Program}
    (width : UniformZ C.gauge H)
    (cost : Cost ∅ C.z 0 q H f)
    (fit : Price (q + C.z.x * c 176) (C.full.response ∅ 0 H f - d))
    {w₁ w₂ g} (h₁ : C.Live s A w₁) (h₂ : C.Live s A w₂)
    (dg : w₂.g 0 = w₁.g 0 + (g + H)) (df : w₂.f 0 = w₁.f 0 + f)
    (hg : Price (q - s.fy (c 194)) g) :
    Price (q + s.fy (c 176)) ((w₂.take 0).F1 - (w₁.take 0).F1 -
      Raw.L C.full.Λ (C.full.venue 0) g - d) := by
  have gu : UniformZ C.gauge g := by
    rw [show g = w₂.g 0 - w₁.g 0 - H by rw [dg, add_sub_cancel_left, add_sub_cancel_right]]
    exact (h₂.wears.uniform.sub h₁.wears.uniform).sub width
  have budget : Cost ∅ C.z 0 q (g + H) f :=
    ⟨Price.add (by rw [t.currency.future]; exact hg) cost.metric, cost.program⟩
  have he := t.full.edit (h₁.fine t) (h₁.bid t).warm (h₂.fine t) (h₂.bid t).warm budget
    (by rw [Wind.metric_zero, Wind.metric_zero, dg, add_sub_cancel_left])
    (by rw [Wind.program_zero, Wind.program_zero, df, add_sub_cancel_left])
  rw [Params.fy, ← t.currency.future]
  apply Price.sub_trans _ fit
  rw [response, ← sub_add_eq_sub_sub, ← add_assoc, ← RawTheory.L_add gu width]
  exact he.mono (by gcongr 1; eprice [C.z.pos])

include t y h in
lemma remit {H} (res : HardReply ∅ C.z 0 b (order C s σ v k) q (spin d) H U)
    (hq : 40.1 * C.p ≤ q) :
    C.Remit s v A k r d q (H (atSky 0)) (U (atSky 0)) := by
  have fee : Price (q - s.fy (c 194) - 24*C.p) (U (atSky 0)) := by
    intro i
    have hs := (res.cost (atSky 0)).program i
    rw [Rescue.charge, ite_eq_right (Set.notMem_empty _), t.currency.future] at hs
    exact hs
  have fit := res.fit (atSky 0)
  rw [center, show (order C s σ v k).sky (atSky 0) = 0 from still_zero] at fit
  have boxed := box t y res.space
  exact {
    metric := boxed
    plays := plays t y h res.signal hq fee
    send i := y.copper (in_sash res.signal i)
    tail X hx i := tail_zero t y (res.signal.fields i) hx.le
    price := by rw [Params.fy, ← t.currency.future]; exact (res.cost _).metric
    fee := fee
    pays := payout t (frozen boxed.toCut) (res.cost _) fit }

variable [Cal.ZoomTheory] [EE.Theory] [LoaderTheory]
  [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]

include t lt h in
theorem deal (hb : B.Valid s) (hv : v.Valid s s.lastBand) : C.Dealer s v A := by
  obtain ⟨χ, hχ⟩ := FlapCut.exists_flap s σ
  refine ⟨σ, χ, hχ, ?_⟩
  intro k r tier z hz patch d q bound price div
  have cellar := LoaderTheory.cellar t lt hb hv tier
  have yard := cellar.yard h.ring
  have rate : 38 * C.p ≤ q := le_trans (by eprice [C.z.pos]) bound
  obtain ⟨H, U, res⟩ := h.card.rescue rate
    (demand t lt yard h (cellar.wrap hz).density (yard.pack hz patch) price div)
  exact ⟨_, _, remit t yard h res bound⟩

end Tender

/-! ## Geometry of the aperture

Around an available narrow center, the hard ring and angular support
of the tape are still well within the aperture, and on the deck of
stageable signals. The price geometry here is particularly simple:
the tape support is very narrow compared to all the dial widths in
use. -/

namespace Aperture
open T.Glide

variable {C s σ} {G : Rest} {w : ℝ} {j : Metric} (t : C.Ticket s G w j)
  (center : C.dial.Ap C.ann 1000 (C.ann.a * σ))
  (width : 0 < C.dial.Δ)
  (size : Low (s.fy (s.w / 2)) C.dial.Δ)

include t

lemma near {u} (hu : Tassel s σ u) :
    ∃ z, Turn z ∧ Price (s.fy s.w) (C.ann.a * u - (C.ann.a * σ + C.ann.a * z)) := by
  obtain ⟨z, hz, p⟩ := hu
  refine ⟨z, hz, ?_⟩
  rw [sub_add_eq_sub_sub, ← mul_sub, ← mul_sub]
  simpa using t.proper.price_factor.mul p

include center width size in
theorem allows : C.AllowsTassel s σ := by
  intro u hu
  obtain ⟨z, hz, p⟩ := near t hu
  apply (center.turn hz).move
  have small := (p.high (by eprice [s.weight_pos])).abs_lt size
  rw [abs_of_pos width] at small
  exact small.le.trans (le_mul_of_one_le_left width.le (by norm_num))

theorem pockets [RoomTheory] (ha : C.AllowsTassel s σ) {X} (hx : X ∈ C.tussock s σ) :
    C.dial.Admit C.ann 500 X ∧ Price (s.fy s.w) (C.ann.level X) ∧
    ∃ q ∈ C.ann.pocketBand, C.ann.pocketChart q = X ∧
      ∃ z, Turn z ∧ Price (s.fy s.w) (q 3 - (C.ann.a * σ + C.ann.a * z)) := by
  obtain ⟨q, ⟨wand, hinge⟩, rfl⟩ := hx
  have pitch : Price (s.fy s.w) (C.pJ - q 2) := by
    have p := wand.mul (show Price _ s.α from Price.mon _)
    rw [Chamber.wand, div_mul_cancel₀ _ (show s.α ≠ 0 from (mon_pos _).ne')] at p
    exact p.mono (by eprice [s.weight_pos])
  have hq : q ∈ C.Q s := by
    have := pitch.neg
    rw [neg_sub] at this
    exact this.high (by eprice [s.weight_pos])
  have band := t.proper.kit.Q_band hq
  refine ⟨⟨q, band, rfl, ha _ hinge⟩, ?_, C.ann.unpocket q, ?_, ?_, ?_⟩
  · rw [← t.proper.regular.pitch_chart band] at pitch
    simpa using t.proper.exact_xJ.price.sub (t.proper.pay_depth pitch)
  · have back y (hyp : C.ann.pocket y ∈ C.ann.band) : y ∈ C.ann.pocketBand := hyp
    apply back
    rwa [t.proper.regular.pocket_unpocket]
  · rw [Ann.pocketChart, Function.comp_apply, t.proper.regular.pocket_unpocket]
  · rw [show C.ann.unpocket q 3 = C.ann.a * q 3 from mul_comm ..]
    exact near t hinge

end Aperture
end Chamber

section
variable [Zoom] [Request] [Design] [Forecast]

lemma frame_sync {r : Purse} (v : r.Valid) (u : Bench r) {a} (h : Chamber.Period u.s a) :
    Clip.Sync r.y.time r.h.mz 0 0 a.turn := by
  have bm : D.Beat .merged r.y.time r.h.mz (still a) := ⟨h.2, rfl, h.1⟩
  have rnd := (v.finer.back bm).round
  exact ⟨a 0, a 1, by rw [sub_self]; exact rnd, h.2, by
    rw [show (0 : Sky).turn.symm = (0 : Sky).turn by simp]
    change a.turn = (((0 : Sky).turn).trans a.turn).trans _
    rw [← Sky.turn_add, ← Sky.turn_add, zero_add, add_zero]⟩

namespace Bench

open Chamber

variable {r : Purse} (u : Bench r)

/-- Position close to the chosen center. -/
structure Bright (σ X) : Prop where
  aperture : r.z.dial.Admit r.h.ann 500 X
  shallow : |r.h.level X| ≤ 2e-7 * r.z.dial.Ldiam
  pocket : ∃ q ∈ r.h.ann.pocketBand, r.h.ann.pocketChart q = X ∧
    ∃ z, T.Glide.Turn z ∧
      |q 3 - (r.h.ann.a * σ + r.h.ann.a * z)| ≤ 0.0011 * Geo.Row.low.ℓ r.z.dial

omit [Request] [Design] [Forecast] in
lemma inner {x y : K} {p q : ℝ} (hx : Price p x) (hy : ExactPrice q y)
    (h : q < p) (pos : 0 < y) (a : ℝ) (ha : 0 < a)
    {k : K} (cast : K.real a = k) : |x| ≤ k * y := by
  have pe : ExactPrice 0 (K.real a) := .real ha.ne'
  have gt : 0 < K.real a := by simpa using K.real_strictMono ha
  rw [← cast, ← abs_of_pos (mul_pos gt pos)]
  exact ((hx.high (by simpa)).abs_lt (pe.mul hy).low).le

lemma aperture [RoomTheory] {σ G w j} (t : u.c.Ticket u.s G w j)
    (center : r.z.dial.Ap r.h.ann 1000 (r.h.ann.a * σ))
    (Δ : r.z.dialPrices.Δ = r.z.x / r.y.page.v 244.8)
    (δ : r.z.dialPrices.δ = r.z.x * db r.y.page) :
    u.c.AllowsTassel u.s σ ∧ ∀ X ∈ u.c.tussock u.s σ, Bright (r := r) σ X := by
  have x : r.z.x = u.s.weight := t.currency.future
  have page : r.y.page = u.s.m := rfl
  have cheap : r.z.dialPrices.Δ ≤ u.s.fy (u.s.w / 2) := by
    rw [Δ, x, page]; eprice [u.s.weight_pos]
  have small : r.z.dialPrices.δ < u.s.fy (u.s.w / 2) := by
    rw [δ, x, page]; eprice [u.s.weight_pos]
  have half : u.s.fy (u.s.w / 2) = u.s.fy u.s.w / 2 := (mul_div_assoc ..).symm
  rw [half] at small
  have pos : 0 < u.s.fy u.s.w := by eprice [u.s.weight_pos]
  have allows := Aperture.allows t center r.z.dial_Δ_pos (r.z.dial_Δ.low.mono cheap)
  refine ⟨allows, ?_⟩
  intro X hX
  obtain ⟨a, fee, q, hq, e, z, hz, p⟩ := Aperture.pockets t allows hX
  have few : 2 * r.z.dialPrices.δ < u.s.fy u.s.w := by linarith only [small]
  have cheap' : Geo.Row.low.fee r.z < u.s.fy u.s.w := small.trans (half_lt_self pos)
  exact {
    aperture := a
    shallow := inner fee r.z.L_price few r.z.L_pos 2e-7 (by norm_num)
      (by rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific])
    pocket := ⟨q, hq, e, z, hz,
      inner p (r.z.ℓ_price _) cheap' (r.z.ℓ_pos _) 0.0011 (by norm_num)
        (by rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific])⟩ }

end Bench
end

/-! ## Settlement on the compact step -/

open Silo Ext.Stage

attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]
open D.Clip
section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

lemma bright_cell [WalletTheory] {σ : K}
    (center : purse.z.dial.Ap purse.h.ann 1000 (purse.h.ann.a * σ)) :
    ∃ a ∈ (cabinet false).cells, ∃ e,
      ∀ X, Bench.Bright (r := purse) σ X → StageableAll a e X := by
  obtain ⟨f, h⟩ := WalletTheory.shelter
  have total := h.sum (center.mono purse.z.dial_Δ_pos.le (by norm_num))
  obtain ⟨a, ha, one⟩ := Finset.exists_ne_zero_of_sum_ne_zero (total.trans_ne one_ne_zero)
  obtain ⟨e, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero one
  refine ⟨a, ha, e, ?_⟩
  rintro X ⟨ap, sh, q, hq, rfl, z, hz, p⟩
  have nz := (h.turn a e _ hz).trans_ne ne
  exact h.highlight nz q hq p ap sh

lemma fund_booth [WalletTheory] [Clip.Valid] [RoomTheory] {u : Bench purse}
    {G w j} (t : u.c.Ticket u.s G w j) :
    ∃ σ b, u.c.Tender u.s u.allow σ b := by
  let σ := purse.h.ann.center 0
  have center : purse.z.dial.Ap purse.h.ann 1000 (purse.h.ann.a * σ) :=
    WalletTheory.center 0
  obtain ⟨ha, bright⟩ := u.aperture t center WalletTheory.Δ WalletTheory.delta
  obtain ⟨a, mem, e, pos⟩ := bright_cell center
  refine ⟨σ, booth a e, Valid.hard mem e, ha, ?_, ?_, ?_, ?_⟩
  · intro v X hx
    exact (pos X (bright X hx)).self.hard _
  · intro i hi X hx v X' he
    apply mem_tent.mpr
    rw [hi.1, hi.2]
    exact pos X' (bright X' (hx v X' he))
  · intro v
    have h := Sync.rotates purse.y.time purse.h.mz v 0
    rw [add_zero] at h
    exact h
  · intro v hv
    exact frame_sync WalletTheory.valid u hv

end

public theorem makeWardRescue [RawTheory] [HullTheory] [Logic.Theory]
    [Cal.ZoomTheory] [EE.Theory] [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
    [RoomTheory] [LoaderTheory] [WalletTheory] [Clip.Valid] :
    WardRescue where
  fund t lt hb hv := by
    obtain ⟨σ, b, h⟩ := fund_booth t
    exact h.deal t lt hb hv

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeWardRescue

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
