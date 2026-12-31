module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.FieldKeyCap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage.Valid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Junction scale and arithmetic for isolated slots

We work in a broad window as in ADS jbelt. On each test reed
we shall vary temporal frequency slightly more than the tuning
width. Here we fix scales and check gap and perturbation conditions,
starting with the glider arithmetic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped DPrice XPay KArith
open ZoomCalc
open scoped Matrix ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

-- Use a common list of background assumptions for these proofs.

set_option linter.unusedSectionVars false

variable [Zoom] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
variable [TransferTheory] [FilterTheory] [Cal.ZoomTheory]
variable [ProfileTheory] [PlaneTheory] [LightTheory]
variable [EnergyTheory]

variable [Request] [Design] [Forecast] {s : Stage}

variable {w : ℝ} {n j : Note} {r : Reed} {l : Label}

/-! ## Budgets

Amounts `fee`, `range`, `pinLoss`, `pinR` (in that order) are all
much larger than broad-window costs. `fee` will cover the other
small divisors around one slot. `range` is the temporal variation
width used in proofs; `shoulder` is a little smaller as a price,
to allow cheap costs. The large gain for actual-vs-plane approximation
starts near F-exponent 0.49.
-/

abbrev fee (s : Stage) := s.ny (s.v 230.450001)
abbrev shoulder (s : Stage) := s.ny (s.v 230.4500015)
abbrev range (s : Stage) := s.ny (s.v 230.450002)

/-- Geometric setting, at width w. -/
structure Scene (s : Stage) (w : ℝ) : Prop extends s.Valid where
  narrow : w ≤ s.fy s.b'
  plane : s.toPlane.Valid w

theorem scene (h : s.Valid) : Scene s (s.fy s.b') :=
  ⟨h,le_rfl,h.frame.plane.weakenField (by xpay s.weight_pos [])⟩

namespace Scene
open scoped ZoomCalc.KRing

variable (h : Scene s w)
include h

theorem drift : s.toDrift.Valid (s.fy s.geom) := h.frame.drift

theorem time : Price (-s.bandN) s.τ ∧ Low s.bandN s.τ := by
  dprice s.weight_pos [h.drift.τ_pos.ne',h.drift.τ_price,h.drift.τ_inv_price]

theorem slope_model {q : K} (hq : Price (-s.bandN) q) (lo : Low 0 q) :
    Price (-s.bandR) (2*q*s.τ) ∧ Low s.bandR (2*q*s.τ) := by
  dprice s.weight_pos [hq,lo,h.time]

theorem offset (a : s.Audible l) {d} (hq : Price (-d) l.q) :
    Price (-(2*s.pitchR + d)) (l.b^2/l.q) := by
  rw [show l.b^2/l.q = l.pitch^2*l.q by unfold Label.pitch; kring [a.low.ne_zero]]
  exact ((a.pitch.pow 2).mul hq).mono (by push_cast; karith)

theorem span (a : s.Audible l) : Span s.toPlane w s.bandR s.bandR l :=
  ⟨⟨h.narrow.trans (by xpay s.weight_pos []), by xpay s.weight_pos [],
      le_rfl, a.low.ne_zero, (h.offset a a.top).mono (by xpay s.weight_pos [])⟩,
    h.plane,a.top.mono (by xpay s.weight_pos []),a.low⟩

end Scene

/-! ## Probe notes -/

/-- Probe a slightly wider width than tuning. -/
structure Probe (s : Stage) (n : Note) : Prop where
  valid : n.Valid
  audible : s.Audible n.lab
  level : Price (-s.bandN) n.level
  near : Price (shoulder s) (s.Λ n)

theorem probe (hn : s.Tuned n) : Probe s n :=
  ⟨hn.valid,hn.audible,hn.level,hn.near.mono (by xpay s.weight_pos [])⟩

theorem base_zero (s : Stage) (r : Reed) : s.Λ (s.baseNote r) = 0 := sub_self (s.baseKey r)

theorem testReed (valid : r.Valid) (a : s.Audible (s.baseNote r).lab)
    (level : Price (-s.bandN) r.level) :
    s.TestReed r :=
  ⟨valid,a,level,by rw [base_zero]; exact .zero⟩

namespace Probe

variable (hn : Probe s n)
include hn

theorem top : Price (-s.bandN) n.q := hn.audible.top

theorem low : Low 0 n.q := hn.audible.low

theorem spin : Price 0 n.spin := price_spin hn.valid.spin

theorem test : s.TestReed n.flat :=
  testReed hn.valid ⟨hn.top,hn.low,hn.audible.pitch⟩ hn.level

theorem key (hs : s.Valid) : Price (-s.bandR) n.key := by
  rw [← sub_add_cancel n.key (s.baseKey n.flat)]
  exact (hn.near.mono (by xpay s.weight_pos [])).add
    ((Stage.baseKey_price (r:=n.flat) hs hn.top hn.low hn.audible.pitch hn.spin hn.level).mono
      (by xpay s.weight_pos []))

theorem tone (h : Scene s w) : ClearTone s.toPlane w s.bandR s.bandR n :=
  ⟨⟨h.span hn.audible,hn.valid,hn.level.mono (by xpay s.weight_pos []),hn.key h.toValid⟩,
    (h.span hn.audible).top⟩

theorem lab_price (h : Scene s w) : Price (-s.bandR) n.lab :=
  ((hn.tone h).b_cost.pair (hn.tone h).axial).pair (hn.key h.toValid)

/-! ### Small divisors -/

omit hn in
private theorem int_spin {σ : K} (h : σ = 1 ∨ σ = -1) : IntK σ := by
  rcases h with rfl|rfl
  · exact .one
  · exact IntK.one.neg

def polarity (n : Note) : K := |n.q|/n.q

theorem polarity_sign : polarity n = 1 ∨ polarity n = -1 := by
  unfold polarity
  rcases lt_or_gt_of_ne hn.low.ne_zero with e | e
  · right; rw [abs_of_neg e,neg_div,div_self hn.low.ne_zero]
  · left; rw [abs_of_pos e,div_self hn.low.ne_zero]

/-- Gap outside the probe index, in the broad window. -/
theorem exact_gap (hs : s.Valid) :
    GapOff s.toPlane s.bandR n.lab n.2 (s.ny s.D₀) := by
  intro i hi ne lev
  let b := i.spin - n.spin
  let j := polarity n * (i.level - n.level)
  let m := i.key - n.key
  have bn : Price (s.fy (-(100*s.b'))) b :=
    ((price_spin hi.spin).sub hn.spin).mono (by xpay s.weight_pos [])
  have jn : Price (-(s.ny (s.v 230.449))) j := by
    unfold j
    dprice s.weight_pos [price_spin hn.polarity_sign,lev,hn.level]
  have off : (0:K) ≠ 0 ∨ b ≠ 0 ∨ j ≠ 0 ∨ m ≠ 0 := by
    have nz : polarity n ≠ 0 :=
      div_ne_zero (abs_ne_zero.mpr hn.low.ne_zero) hn.low.ne_zero
    by_contra! z
    exact ne (Prod.ext (sub_eq_zero.mp z.2.1)
      (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp z.2.2.1).resolve_left nz))
        (sub_eq_zero.mp z.2.2.2)))
  have gap := hs.smallDivisor .zero ((int_spin hi.spin).sub (int_spin hn.valid.spin))
    ((int_spin hn.polarity_sign).mul (hi.int.sub hn.valid.int)) hi.twist .zero bn jn off
  have e : s.Λ (n.lab.note i) =
      (s.τ*(0*s.fast) + b*s.Ω + j*s.Φ + m) + s.Λ n := by
    change i.key - -(s.c*n.b^2/n.q + i.spin*s.Ω + polarity n*s.Φ*(i.level+1/2)) =
      _ + (n.key - -(s.c*n.b^2/n.q + n.spin*s.Ω + polarity n*s.Φ*(n.level+1/2)))
    unfold b j m
    karith
  rw [e]
  exact gap.add (hn.near.high (by xpay s.weight_pos []))

theorem gap (hs : s.Valid) :
    GapOff s.toPlane s.bandR n.lab n.2 (fee s) :=
  fun i hi ne lev => (hn.exact_gap hs i hi ne lev).mono (by xpay s.weight_pos [])

theorem route (h : Scene s w) :
    Route s.rest s.bandR s.bandR n.lab (s.dual n) (fee s) :=
  ((hn.tone h).retained (hn.tone h).voice (hn.tone h).mem
    (by xpay s.weight_pos []) (hn.exact_gap h.toValid)).mono (by xpay s.weight_pos [])

end Probe

/-- Supported through the pitch range. -/
def Small (s : Stage) (u : MF) : Prop :=
  ∀ X, u X ≠ 0 → Price (-s.pitchR) (X 2)

namespace Small

variable {u v : MF}

theorem outside (h : Small s u) {X : K4} (hx : ¬ Price (-s.pitchR) (X 2)) :
    u X = 0 :=
  by_contra fun e => hx (h X e)

theorem of_outside (h : ∀ X : K4, ¬ Price (-s.pitchR) (X 2) → u X = 0) :
    Small s u :=
  fun X ne => by_contra fun hx => ne (h X hx)

theorem sub (h : Small s u) (g : Small s v) :
    Small s (u-v) :=
  of_outside fun _ hx => by rw [Pi.sub_apply,h.outside hx,g.outside hx,sub_self]

theorem scale (h : Small s u) (a : K) : Small s (a • u) :=
  of_outside fun _ hx => by rw [Pi.smul_apply,h.outside hx,smul_zero]

theorem carry (h : Small s u) (ξ) : Small s (Build.carry ξ u) :=
  of_outside fun _ hx => by rw [Build.carry,h.outside hx,smul_zero]

theorem short (h : Small s u) : Short u := ⟨_,h⟩

theorem jet (h : Small s u) {X : K4} (hx : ¬ Price (-s.pitchR) (X 2)) :
    jet4 u X = 0 := by
  rw [jet4_congr (g:=0),jet4_zero]
  · rfl
  refine mem_nhdsZ.mpr ⟨-s.pitchR,fun Y hy => h.outside fun py => hx ?_⟩
  rw [← sub_sub_cancel (Y 2) (X 2)]
  exact py.sub ((mem_disc.mp hy).price.apply 2)

theorem duo (h : Small s u) (ru : Reg u) (G ξ) :
    Small s (Build.duo G ξ u) := by
  refine of_outside fun X hx => Matrix.ext fun i j => ?_
  simp only [duo_apply G ξ ru, boost_zero (h.jet hx),mul_zero,zero_mul,
    Finset.sum_const_zero,Matrix.zero_apply]

end Small

/-- Sector implies localization through the pitch range,
by using radial energy cost twice pitch cost plus actual charge cost. -/
theorem Probe.small (hn : Probe s n) (h : Scene s w)
    {u : MF} (hu : Profile n.lab u) (sector : s.MatrixSector n.lab n.level n.key 0 w u) :
    Small s u := by
  obtain ⟨b,hb⟩ := exists_exact (hn.tone h).charge
  have lo : b ≤ 0 := hb.low_iff.mp hn.low
  have hi : -s.bandN ≤ b := hb.price_iff.mp hn.top
  have top : Price (- -b) n.lab.q := hb.price.mono (by karith)
  let P := 2*s.pitchR + -b
  have room : s.bandN ≤ P := by
    unfold P; karith [lo, show s.bandN ≤ 2*s.pitchR by xpay s.weight_pos []]
  have fit : FitsWindow w P s.bandR n.lab := {
    geometry := (hn.tone h).geometry
    nonneg := (show 0 ≤ s.bandN by xpay s.weight_pos []).trans room
    radial := by
      unfold P
      karith [hi, show 2*s.pitchR+s.bandN ≤ s.bandR by xpay s.weight_pos []]
    charge := hb.ne_zero
    offset := h.offset hn.audible top
  }
  have wide : Window P s.bandR n.lab u := by
    refine .matrix fun i j => ((hn.tone h).spectral.window_iff fit (hu.entry i j)).mpr ?_
    apply sector_weak (sector i j) fit.nonneg fit.geometry
    · rw [sub_zero]; exact hn.level.mono (by karith [room])
    · rw [sub_zero]; exact hn.key h.toValid
  exact fun X ne => (Roc.price_of_energy hb.low (wide.within X ne)).mono (by unfold P; karith)

theorem Λ_opp (s : Stage) (n : Note) : s.Λ n.opp = -s.Λ n := by
  change -n.key - -(s.c*(-n.b)^2/(-n.q)+ -n.spin*s.Ω+|-n.q|/(-n.q)*s.Φ*(n.level+1/2)) =
    -(n.key - -(s.c*n.b^2/n.q+n.spin*s.Ω+|n.q|/n.q*s.Φ*(n.level+1/2)))
  rw [abs_neg,neg_sq,div_neg,div_neg]
  karith

theorem tuned_opp (hn : s.Tuned n) : s.Tuned n.opp where
  valid := ⟨by
    change -n.spin = 1 ∨ -n.spin = -1
    rcases (show n.spin = 1 ∨ n.spin = -1 from hn.valid.spin) with e|e <;> simp [e],
    hn.valid.int,hn.valid.nonneg⟩
  audible := ⟨hn.audible.top.neg,hn.audible.low.neg,by
    change Price _ (-n.b / -n.q); rw [neg_div_neg_eq]; exact hn.audible.pitch⟩
  level := hn.level
  near := by rw [Λ_opp]; exact hn.near.neg

theorem baseKey_opp (s : Stage) (r : Reed) : s.baseKey r.opp = -s.baseKey r :=
  have e := Λ_opp s (s.baseNote r)
  by
    rw [base_zero,neg_zero] at e
    exact (sub_eq_zero.mp e).symm

theorem baseNote_opp (s : Stage) (r : Reed) : s.baseNote r.opp = (s.baseNote r).opp := by
  rw [Plane.baseNote,baseKey_opp]
  rfl

theorem test_opp (hr : s.TestReed r) : s.TestReed r.opp := by
  rw [Stage.TestReed,baseNote_opp]
  exact tuned_opp hr

/-! ## The geometry for keyboards -/

/-- Fix plane and drift definitionally; the keyboard can be actual or ideal. -/
structure Piano (s : Stage) where
  G : Rest
  α : K

def Piano.keys (t : Piano s) : Keyboard :=
  ⟨⟨s.toPlane,s.toDrift,t.α⟩,t.G⟩

def Piano.skew (t : Piano s) : K :=
  t.α * s.ct / s.τ

def actual (s : Stage) (G : Rest) : Piano s :=
  ⟨G.pen s.α,s.α⟩

def ideal (s : Stage) : Piano s :=
  ⟨s.rest,0⟩

abbrev reach (s : Stage) := s.fy 0.3

structure Setup (t : Piano s) (w : ℝ) : Prop extends Scene s w where
  skew : Price (s.fy 0.49) t.skew
  coat : t.G.Coat (-reach s) w
  close : Match s.bandR (s.fy 0.49) s.rest t.G
  deep (X : K4) (hx : Price (-reach s) (X 2)) : Price (-6*reach s) (t.G.base X)

theorem reach_lt (s : Stage) : -reach s < -s.bandR := by xpay s.weight_pos []

theorem ideal_skew (s : Stage) : (ideal s).skew = 0 := by simp [Piano.skew,ideal]

abbrev goalα (s : Stage) := s.fy ((1-s.β)/2)

theorem α_price (s : Stage) : ExactPrice (goalα s) s.α := ExactPrice.mon _

variable {t : Piano s} {G H : Rest}

namespace Scene

variable (h : Scene s w)
include h

theorem geom : w ≤ s.bandR :=
  h.narrow.trans (by xpay s.weight_pos [])

theorem nonneg : 0 ≤ s.bandR := h.plane.nonneg.trans h.geom

theorem canvas : Canvas s.bandR s.rest :=
  ⟨(h.plane.fieldTape.coat _).mono le_rfl h.geom,h.nonneg,
    fun _ hx => (h.plane.fieldTape.tape h.nonneg hx 0).base.center⟩

theorem idealSetup : Setup (ideal s) w :=
  ⟨h,by rw [ideal_skew]; exact .zero, h.plane.fieldTape.coat _, h.canvas.refl,
    fun _ hx => (h.plane.fieldTape.tape (by xpay s.weight_pos []) hx 0).base.center⟩

variable (pilot : Pilot s.toPlane w (goalα s) G)
include pilot

theorem tape {X : K4} (hx : Price (-s.bandR) (X 2)) :
    Rest.Tape s.bandR (goalα s - s.bandR - 6*w) s.rest (G.pen s.α) (G.pen (-s.α)) X :=
  h.plane.fieldTape.tape_pen pilot (α_price s) le_rfl h.nonneg
    (by eprice [s.weight_pos,h.geom]) hx

theorem actualCoat : (G.pen s.α).Coat (-reach s) w :=
  (h.plane.fieldTape.coat_pen pilot (α_price s)).mono (by eprice [s.weight_pos,h.geom]) le_rfl

theorem actualCanvas : Canvas s.bandR (G.pen s.α) :=
  ⟨(h.actualCoat pilot).mono (by xpay s.weight_pos []) h.geom,
    h.nonneg, fun _ hx => (h.tape pilot hx).base.plus⟩

theorem actualSetup : Setup (actual s G) w where
  toScene := h
  skew := by
    change Price _ (s.α*s.ct/s.τ)
    dprice s.weight_pos [α_price s,h.drift.ct_price,h.time]
  coat := h.actualCoat pilot
  close := ⟨h.canvas,h.actualCanvas pilot,fun _ hx =>
    (h.tape pilot hx).base.gap.sub_symm.mono (by eprice [s.weight_pos,h.geom])⟩
  deep _ hx := (h.plane.fieldTape.tape_pen pilot (α_price s) le_rfl
    (by xpay s.weight_pos []) (by eprice [s.weight_pos,h.geom]) hx).base.plus

omit pilot in
private theorem onDisc {X Y : K4} (hx : Price (-s.bandR) (X 2)) (hy : Y ∈ disc s.bandR X) :
    Price (-s.bandR) (Y 2) := by
  rw [← sub_add_cancel (Y 2) (X 2)]
  exact (((mem_disc.mp hy).price.apply 2).mono (by karith [h.nonneg])).add hx

private theorem cost {X : K4} (hx : Price (-s.bandR) (X 2)) :
    (G.pen s.α).CostAt s.bandR (6*s.bandR) X := by
  have un := ((h.actualCoat pilot).mono (reach_lt s).le h.geom).sleeve.uniform
  rw [max_eq_right (by karith [h.nonneg])] at un
  refine ⟨un.hol _, fun _ hy => (h.tape pilot (h.onDisc hx hy)).g.plus.mono (by karith),
    (h.tape pilot hx).lam.plus.mono (by karith [h.nonneg])⟩

variable (pilot' : Pilot s.toPlane w (goalα s) H)
variable {p : ℝ} (lam : Price p (G.lam-H.lam))
variable (g : ∀ X : K4, Price (s.fy 0.4) (X 2) → Price p (G.g X-H.g X))

omit h pilot in
private theorem dilPrice {X : K4} (hx : Price (-s.bandR) (X 2)) :
    Price (s.fy 0.4) (dil s.α X 2) :=
  ((α_price s).price.mul hx).mono (by xpay s.weight_pos [])

omit h pilot in
private theorem dilCheap (s : Stage) (i) : Price 0 (dilWeight s.α i) := by
  have a := (α_price s).price.mono (show 0 ≤ goalα s by xpay s.weight_pos [])
  fin_cases i
  · exact a
  · simpa using! a.pow 2
  · exact a
  · exact Price.one

include pilot' lam g

theorem lipschitz : Match s.bandR (p-s.fy 3) (G.pen s.α) (H.pen s.α) := by
  refine ⟨h.actualCanvas pilot,h.actualCanvas pilot',fun X hx => ?_⟩
  apply Price.mono ((h.actualCoat pilot).toValid.fieldCost.price_base_sub
    (h.actualCoat pilot').toValid h.nonneg (by karith [h.nonneg]) (h.cost pilot hx)
      (h.cost pilot' hx) (q:=p-s.fy 1) _ _) (by eprice [s.weight_pos])
  · intro Y hy i j
    have c : Price (-s.fy 1) (dilWeight s.α i * dilWeight s.α j / s.α^2) := by
      dprice s.weight_pos [dilCheap s i,dilCheap s j,α_price s]
    simp only [Rest.pen,dilate,Matrix.sub_apply,Matrix.of_apply, ← mul_sub]
    exact (c.mul ((g _ (dilPrice (h.onDisc hx hy))).entry i j)).mono (by karith)
  · simp only [Rest.pen, ← mul_sub]
    exact (((α_price s).price.pow 2).mul lam).mono (by eprice [s.weight_pos])

omit pilot lam g pilot' in
private theorem shift {δ : K} (hδ : Price p δ) :
    Price (-s.bandR+p) (s.frame.lab (δ,0)) := by
  rw [Frame.lab_delta]
  have a := (α_price s).price.mul (h.drift.ct_price.mul hδ)
  exact ⟨⟨a.mono (by eprice [s.weight_pos]),.zero⟩,
    (h.drift.τ_price.mul hδ).mono (by eprice [s.weight_pos])⟩

theorem stability : Stability s (G.pen s.α) (H.pen s.α) p := by
  constructor
  intro l _ hl Y _ c pass vac light wide slot δ sd bd _ wf sym _ goal _ _ sol wu _ pu
  rw [modulate_eq,modulate_eq,modulate_eq] at sol
  have link : Link s.bandR (s.frame.lab (δ,0)) l _ :=
    ⟨by rw [Frame.lab_delta], (h.shift bd).mono (by karith), rfl⟩
  have lp : p-s.fy 3 ≤ p := sub_le_self _ (by xpay s.weight_pos [])
  exact ((h.lipschitz pilot pilot' lam g).compare (h.span hl) link
    ((h.shift sd).mono (by karith [lp])) ⟨pass,(h.actualCoat pilot).toValid⟩ vac light wide
    (slot.mono lp) ⟨wf,sym⟩ goal sol wu pu).mono (by eprice [s.weight_pos])

end Scene

/-! ## Playing the same reed -/

theorem play_reed (f : Frame) (n : Note) : f.play (f.reed n) n.key = n :=
  Prod.ext (Prod.ext (sub_add_cancel ..) rfl) rfl

theorem reed_play (f : Frame) (r k) : f.reed (f.play r k) = r :=
  Prod.ext (Prod.ext (add_sub_cancel_right ..) rfl) rfl

theorem play_opp (f : Frame) (r k) : f.play r.opp (-k) = (f.play r k).opp :=
  Prod.ext (Prod.ext (by
    change -r.B + _*(-k) = -(r.B+_*k)
    rw [mul_neg,neg_add]) rfl) rfl

theorem reed_opp (f : Frame) (n) : f.reed n.opp = (f.reed n).opp := by
  conv_lhs => rw [← play_reed f n,← play_opp, reed_play]

/-- Key at temporal offset z from the plane zero. -/
def key (s : Stage) (r : Reed) (z : K) :=
  s.baseKey r + s.τ*z

namespace Piano

variable (t : Piano s)

/-- Offset from the *plane* zero, measured in temporal frequency. -/
def off (n : Note) :=
  (n.key - s.baseKey (t.keys.reed n)) / s.τ

def tap (r : Reed) (z : K) : Note :=
  t.keys.play r (key s r z)

/-- Carrier along one reed, relative to the plane zero. -/
def shift (r : Reed) (z : K) : Label :=
  ((t.skew * key s r z, 0), s.τ*z)

theorem reed_tap (r z) : t.keys.reed (t.tap r z) = r := reed_play ..

theorem shift_lab (r z) : (t.tap r z).lab - (s.baseNote r).lab = t.shift r z :=
  Prod.ext (Prod.ext (add_sub_cancel_left ..) (sub_self _)) (add_sub_cancel_left ..)

theorem tap_opp (r z) : t.tap r.opp (-z) = (t.tap r z).opp := by
  rw [tap,tap,key,key,baseKey_opp,mul_neg,← neg_add,play_opp]

theorem tap_rawPin (r z) :
    t.keys.rawPin (t.tap r z) = carry (t.shift r z) (s.dual (s.baseNote r)) := by
  unfold Keyboard.rawPin
  rw [reed_tap]
  funext X
  change KC.phase (((r.B + t.skew * key s r z) - r.B)*X 0 +
      (s.baseKey r + s.τ*z - s.baseKey r)*X 3) • s.dual (s.baseNote r) X =
    KC.phase (t.skew * key s r z * X 0 + 0*X 1 + s.τ*z*X 3) • _
  rw [add_sub_cancel_left, add_sub_cancel_left, zero_mul, add_zero]

variable {t}

theorem ideal_tap_zero (s : Stage) (r) : (ideal s).tap r 0 = s.baseNote r := by
  change ((r.B + (ideal s).skew*_,r.q),r.spin,r.level,key s r 0) = _
  rw [ideal_skew,zero_mul,add_zero,key,mul_zero,add_zero]
  rfl

theorem ideal_shift_zero (s : Stage) (r) : (ideal s).shift r 0 = 0 := by
  rw [← shift_lab,ideal_tap_zero,sub_self]

end Piano

namespace Setup

variable (h : Setup t w)
include h

theorem valid : t.G.Valid := h.coat.toValid

theorem τ_ne : s.τ ≠ 0 := h.drift.τ_pos.ne'

theorem tap_off (n) : t.tap (t.keys.reed n) (t.off n) = n := by
  rw [Piano.tap,key,Piano.off,mul_div_cancel₀ _ h.τ_ne,add_sub_cancel,play_reed]

theorem off_tap (r z) : t.off (t.tap r z) = z := by
  rw [Piano.off,Piano.reed_tap]
  change (s.baseKey r+s.τ*z-s.baseKey r)/_ = _
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ h.τ_ne]

theorem slide_tap (r z δ) : t.keys.slide δ (t.tap r z) = t.tap r (z+δ) := by
  have skew : t.skew*s.τ = t.α*s.ct := div_mul_cancel₀ _ h.τ_ne
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl (Prod.ext rfl ?_))
  · change r.B+t.skew*(s.baseKey r+s.τ*z)+t.α*s.ct*δ = r.B+t.skew*(s.baseKey r+s.τ*(z+δ))
    karith [skew * δ]
  · change s.baseKey r+s.τ*z+s.τ*δ = s.baseKey r+s.τ*(z+δ)
    karith

theorem lab_slide (n δ) : (t.keys.slide δ n).lab = t.keys.lab (δ,0)+n.lab := by
  rw [Frame.lab_delta]
  refine Prod.ext (Prod.ext ?_ (zero_add _).symm) (add_comm ..)
  change n.b + t.α*s.ct*δ = t.α*(s.ct*δ)+n.b
  karith

theorem shift_add (r z δ) :
    t.shift r (z+δ) = t.keys.lab (δ,0) + t.shift r z := by
  rw [← t.shift_lab, ← t.shift_lab, ← h.slide_tap,h.lab_slide,add_sub_assoc]

end Setup

/-- Near reeds (e will be nonnegative in our applications). -/
structure Twin (s : Stage) (r v : Reed) (e : ℝ) : Prop where
  charge : v.q = r.q
  spin : v.spin = r.spin
  level : v.level = r.level
  diff : Price e (v.B-r.B)

variable {v : Reed} {e : ℝ} {k z : K}

namespace Twin

theorem refl : Twin s r r e :=
  ⟨rfl,rfl,rfl,by rw [sub_self]; exact .zero⟩

variable (a : Twin s r v e)
include a

theorem test (he : 0 ≤ e) (hr : s.TestReed r) : s.TestReed v := by
  have valid : r.Valid := hr.valid
  refine testReed ⟨by rw [a.spin]; exact valid.spin, by rw [a.level]; exact valid.int,
      by rw [a.level]; exact valid.nonneg⟩ ⟨?_,?_,?_⟩ (by rw [a.level]; exact hr.level)
  · change Price _ v.q; rw [a.charge]; exact hr.audible.top
  · change Low _ v.q; rw [a.charge]; exact hr.audible.low
  · change Price _ (v.B/v.q)
    rw [a.charge,← sub_add_cancel v.B r.B,add_div]
    have low : Low 0 r.q := hr.audible.low
    exact ((a.diff.div low).mono (by karith [he, show 0 ≤ s.pitchR by xpay s.weight_pos []])).add
      hr.audible.pitch

variable (h : Scene s w) (hr : s.TestReed r) (hv : s.TestReed v)
include h hr hv

theorem base :
    Price (-s.bandR+e) (s.baseKey v - s.baseKey r) := by
  rw [Plane.baseKey,Plane.baseKey,a.charge,a.spin,a.level,
    ← neg_sub', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← sub_div,
    ← mul_sub, sq_sub_sq]
  have sum : Price (-s.bandR) (v.B+r.B) :=
    ((probe hv).tone h).b_cost.add ((probe hr).tone h).b_cost
  have low : Low 0 r.q := hr.audible.low
  exact ((h.plane.bounds.c.price.mul (sum.mul a.diff)).div low).neg.mono (by karith)

theorem align :
    Align s.toPlane w s.bandR e (s.baseNote r) (s.baseNote v) :=
  ⟨(probe hr).tone h, (probe hv).tone h, a.charge, a.spin, a.level,
   ⟨⟨a.diff.mono (by karith [h.nonneg]),show Price _ (v.q-r.q) by
     rw [a.charge,sub_self]; exact .zero⟩, a.base h hr hv⟩⟩

end Twin

namespace Setup

variable (h : Setup t w)
include h

theorem skew_mul (pk : Price (-s.bandR) k) :
    Price (s.fy 0.489) (t.skew*k) :=
  (h.skew.mul pk).mono (by xpay s.weight_pos [])

theorem outTwin (hn : Probe s n) :
    Twin s n.flat (t.keys.reed n) (s.fy 0.489) :=
  ⟨rfl,rfl,rfl,by
    change Price _ (n.b - t.skew*n.key - n.b)
    rw [sub_right_comm,sub_self,zero_sub]
    exact (h.skew_mul (hn.key h.toValid)).neg⟩

theorem reed (hn : Probe s n) : s.TestReed (t.keys.reed n) :=
  (h.outTwin hn).test (by xpay s.weight_pos []) hn.test

theorem key_close (hn : Probe s n) {b} (pb : Price b (s.Λ n))
    (cap : b ≤ s.fy 0.48) :
    Price b (n.key-s.baseKey (t.keys.reed n)) :=
  pb.sub_trans (((h.outTwin hn).base h.toScene hn.test (h.reed hn)).mono
    (cap.trans (by xpay s.weight_pos []))).sub_symm

theorem off_price (hn : Probe s n) {b} (pb : Price b (s.Λ n))
    (cap : b ≤ s.fy 0.48) :
    Price (b-s.bandN) (t.off n) :=
  (h.key_close hn pb cap).div h.time.2

theorem off_range (hn : s.Tuned n) : Price (range s) (t.off n) :=
  (h.off_price (probe hn) hn.near (by xpay s.weight_pos [])).mono (by xpay s.weight_pos [])

theorem playTwin (pk : Price (-s.bandR) k) :
    Twin s r (t.keys.play r k).flat (s.fy 0.489) :=
  ⟨rfl,rfl,rfl,by
    change Price _ (r.B+t.skew*k-r.B)
    rw [add_sub_cancel_left]
    exact h.skew_mul pk⟩

variable (hr : s.TestReed r)
include hr

theorem key_price (pk : Price (shoulder s) (k-s.baseKey r)) :
    Price (-s.bandR) k := by
  rw [← sub_add_cancel k (s.baseKey r)]
  exact (pk.mono (by xpay s.weight_pos [])).add ((probe hr).key h.toValid)

private theorem playBoth (pk : Price (shoulder s) (k-s.baseKey r)) :
    Probe s (t.keys.play r k) ∧
      (Price s.pinR (k-s.baseKey r) → s.Tuned (t.keys.play r k)) := by
  have twin := h.playTwin (r:=r) (h.key_price hr pk)
  have hj := twin.test (by xpay s.weight_pos []) hr
  have base := (twin.base h.toScene hr hj).sub_symm
  have a : s.Audible (t.keys.play r k).lab :=
    ⟨hj.audible.top,hj.audible.low,hj.audible.pitch⟩
  exact ⟨⟨hj.valid,a,hj.level, pk.sub_trans (base.mono (by xpay s.weight_pos []))⟩,
   fun pk' => ⟨hj.valid,a,hj.level, pk'.sub_trans (base.mono (by xpay s.weight_pos []))⟩⟩

theorem tuned_play :
    s.Tuned (t.keys.play r k) ↔ Price s.pinR (k-s.baseKey r) := by
  refine ⟨fun hn => ?_,fun pk => (h.playBoth hr (pk.mono (by xpay s.weight_pos []))).2 pk⟩
  have d := h.key_close (probe hn) hn.near (by xpay s.weight_pos [])
  rw [reed_play] at d
  exact d

omit hr in
theorem tap_delta (pz : Price (range s) z) :
    Price (shoulder s) (key s r z - s.baseKey r) := by
  rw [key, add_sub_cancel_left]
  exact (h.time.1.mul pz).mono (by xpay s.weight_pos [])

variable (pz : Price (range s) z)
include pz

theorem probe_tap : Probe s (t.tap r z) :=
  (h.playBoth hr (h.tap_delta pz)).1

theorem key_z : Price (-s.bandR) (key s r z) :=
  h.key_price hr (h.tap_delta pz)

/-- Adjusting the shift price for a more accurate location. -/
theorem shift_price {e} (pe : Price e z) (cap : e ≤ s.fy 0.49) :
    Price (-s.bandR+e) (t.shift r z) :=
  ⟨⟨(h.skew.mul (h.key_z hr pz)).mono (by karith [cap]),.zero⟩,
   (h.time.1.mul pe).mono (by karith [show s.bandN ≤ s.bandR by xpay s.weight_pos []])⟩

theorem align {e} (pe : Price e z) (cap : e ≤ s.fy 0.49) :
    Align s.toPlane w s.bandR e (s.baseNote r) (t.tap r z) :=
  ⟨(probe hr).tone h.toScene,(h.probe_tap hr pz).tone h.toScene,rfl,rfl,rfl,
    by rw [t.shift_lab]; exact h.shift_price hr pz pe cap⟩

theorem link :
    Link s.bandR (t.shift r z) (s.baseNote r).lab (t.tap r z).lab := by
  rw [← t.shift_lab]
  exact (h.align hr pz pz (by xpay s.weight_pos [])).link

/-! ### Contracting perturbations

First invert with the modulation on the plane itself (to give a
convenient bridge for inheritance). We also check the direct
contraction to the actual slot, useful for tracking the column.
-/

private theorem shift_cost : Price (-s.bandR+range s) (t.shift r z) :=
  h.shift_price hr pz pz (by xpay s.weight_pos [])

theorem plane_slide :
    Slide s.toPlane w s.bandR (s.baseNote r).lab s.rest s.rest (s.dual (s.baseNote r))
      (fee s) (range s) (t.shift r z) (t.tap r z).lab :=
  ⟨((probe hr).tone h.toScene).toSpan, (probe hr).route h.toScene,
    h.canvas.refl, h.link hr pz, h.shift_cost hr pz, by xpay s.weight_pos []⟩

theorem back_slide :
    Slide s.toPlane w s.bandR (t.tap r z).lab s.rest s.rest (s.dual (t.tap r z))
      (fee s) (range s) (-t.shift r z) (s.baseNote r).lab :=
  ⟨((h.probe_tap hr pz).tone h.toScene).toSpan, (h.probe_tap hr pz).route h.toScene,
    h.canvas.refl, (h.link hr pz).symm, (h.shift_cost hr pz).neg, by xpay s.weight_pos []⟩

theorem raw_slide :
    Slide s.toPlane w s.bandR (s.baseNote r).lab s.rest t.G (s.dual (s.baseNote r))
      (fee s) (range s) (t.shift r z) (t.tap r z).lab :=
  ⟨((probe hr).tone h.toScene).toSpan, (probe hr).route h.toScene,
    h.close.mono (by xpay s.weight_pos []), h.link hr pz, h.shift_cost hr pz,
    by xpay s.weight_pos []⟩

theorem raw_on_plane :
    Route s.rest s.bandR s.bandR (t.tap r z).lab (t.keys.rawPin (t.tap r z)) (fee s) := by
  rw [t.tap_rawPin]; exact (h.plane_slide hr pz).route

theorem raw_route :
    Route t.G s.bandR s.bandR (t.tap r z).lab (t.keys.rawPin (t.tap r z)) (fee s) := by
  rw [t.tap_rawPin]; exact (h.raw_slide hr pz).route

theorem raw_pin_ne : t.keys.rawPin (t.tap r z) ≠ 0 := by
  rw [t.tap_rawPin, Ne, carry_zero_iff]; exact ((probe hr).tone h.toScene).ne

theorem raw_pin_price :
    Price (-s.bandR) (t.keys.rawPin (t.tap r z)) := by
  rw [t.tap_rawPin]
  exact price_carry _ ((probe hr).tone h.toScene).price_dual

theorem raw_pin_close {e} (pe : Price e z) (cap : e ≤ s.fy 0.49) :
    Price (e-4*s.bandR) (t.keys.rawPin (t.tap r z) - s.dual (t.tap r z)) := by
  rw [t.tap_rawPin, ← t.shift_lab]
  exact (h.align hr pz pe cap).dual.sub_symm

omit hr pz

/-- Change the background perturbatively. -/
theorem thicken {c : ℝ} {Y} (rte : Route s.rest s.bandR s.bandR l Y c)
    (span : Span s.toPlane w s.bandR s.bandR l) (bound : c ≤ s.fy 0.2) :
    Slide s.toPlane w s.bandR l s.rest t.G Y c (s.fy 0.49) 0 l :=
  ⟨span,rte,h.close,.refl,.zero,sub_pos.mpr (bound.trans_lt (by xpay s.weight_pos []))⟩

/-! ### Inversions -/

theorem vacant (hl : s.Audible l) {g} (hg : 0 ≤ g) (cheap : g ≤ s.fy 0.1)
    (gap : s.Gap l g) :
    Vacant s t.keys w l g := by
  have span := h.span hl
  have rte := span.vacant hg gap
  have sl := h.thicken rte span
    ((add_le_add_left cheap _).trans (by xpay s.weight_pos []))
  have inh := sl.inheritance (reach_lt s) h.coat
  have fan {L W} (hL : 0 ≤ L) (hW : w ≤ W) : Fan s.toPlane w s.bandR l L W :=
    ⟨span,hL,hW⟩
  refine ⟨(sl.still.mono (add_le_add_right (by xpay s.weight_pos []) _)).toPass,
    inh,span.osc_zero rte,?_,?_⟩
  · intro i k L W hL hW
    have f := fan hL hW
    exact f.shade.osc_price (f.vacant gap) rte fun _ _ => f.shade.stable.zero
  · intro i k L W hL hW
    have f := fan hL hW
    exact inh f.shade.stable (f.vacant gap) fun _ _ => f.shade.stable.zero

include hr pz

theorem fan :
    Fan s.toPlane w s.bandR (t.tap r z).lab 0 w :=
  ⟨((h.probe_tap hr pz).tone h.toScene).toSpan,le_rfl,le_rfl⟩

theorem raw_sect :
    ((h.fan hr pz).shade (h₀:=(t.tap r z).level) (k₀:=(t.tap r z).key)).HasM
      (t.keys.rawPin (t.tap r z)) := by
  have pn := h.probe_tap hr pz
  have tone := pn.tone h.toScene
  have f := h.fan hr pz
  rw [t.tap_rawPin, ← neg_neg (t.shift r z)]
  exact f.shade.shift (f.retained (pn.gap h.toValid))
    ((probe hr).tone h.toScene).toTone (base_zero ..) (h.back_slide hr pz)
      (tone.spectral.wave_sector tone.charge pn.valid).2

theorem raw_small :
    Small s (t.keys.rawPin (t.tap r z)) ∧
      Small s (t.G.answer (t.keys.rawPin (t.tap r z)) 0 1).1 := by
  have pn := h.probe_tap hr pz
  have f := h.fan hr pz
  have sec := h.raw_sect hr pz
  have sl := h.thicken (h.raw_on_plane hr pz) f.toSpan (by xpay s.weight_pos [])
  have ne := h.raw_pin_ne hr pz
  refine ⟨pn.small h.toScene sec.wide.toProfile sec.each,
    pn.small h.toScene (sl.still.col ne).profile ?_⟩
  exact (sl.inheritance (reach_lt s) h.coat) f.shade.stable
    (f.retained (pn.gap h.toValid)) sec.each .zero .zero (fun e => (ne e).elim)
    (fun _ _ => f.shade.stable.zero)

/-- Retention (needs just weak bounds on the normalizer). -/
theorem retained (hne : t.keys.r₀ r ≠ 0) (price : Price (-s.bandR) (t.keys.r₀ r))
    (e : (t.tap r z).lab.Syn l) :
    Retained s t.keys w l (t.tap r z) := by
  let m := t.tap r z
  have pin : t.keys.pin m = (t.keys.r₀ r)⁻¹ • t.keys.rawPin m := by
    unfold m
    rw [Keyboard.pin,t.reed_tap]
  have ne : t.keys.pin m ≠ 0 :=
    pin.symm ▸ smul_ne_zero (inv_ne_zero hne) (h.raw_pin_ne hr pz)
  have rte := ((h.raw_on_plane hr pz).adjust hne h.nonneg price).syn e
  rw [← pin] at rte
  have span := (h.fan hr pz).toSpan.syn e
  have sl := h.thicken rte span (by xpay s.weight_pos [])
  have inh := sl.inheritance (reach_lt s) h.coat
  have gap := gapOff_syn ((h.probe_tap hr pz).gap h.toValid) e
  have f {L W} (hL : 0 ≤ L) (hW : w ≤ W) : Fan s.toPlane w s.bandR l L W :=
    ⟨span,hL,hW⟩
  have slot {L W} (hL : 0 ≤ L) (hW : w ≤ W) :
      Each (s.Sector l m.level m.key L W) (t.keys.pin m) := by
    rw [pin,← cast_smul]
    intro i j
    exact sector_weak (sector_syn (((h.raw_sect hr pz).smul _).each i j) e)
      hL hW (by unfold m; simp) (by unfold m; simp)
  have keep {L W} (hL : 0 ≤ L) (hW : w ≤ W) :=
    inh (f hL hW).shade.stable ((f hL hW).retained gap) (slot hL hW)
  exact {
    pass := (sl.still.mono (by xpay s.weight_pos [])).toPass
    inheritance := inh
    pin_sector := slot le_rfl le_rfl
    X_sector := keep le_rfl le_rfl .zero .zero (fun z => (ne z).elim)
      (fun _ _ => (f le_rfl le_rfl).shade.stable.zero)
    gap := gap
    osc_sector := fun hL hW =>
      (f hL hW).shade.osc_price ((f hL hW).retained gap) rte (slot hL hW)
    sector := keep
  }

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Build
