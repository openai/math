module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Tailor.TestGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Temper
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory

/-!
# Measuring the frequency response

Complement to Gauge. We clear Laurent denominators and normalize
jointly in seat (pitch) and the other reed parameters. A slightly
larger frequency range than the one used for actual readout enters
background estimates; we control the loss by polynomial growth.

See ADS jfabric and F E5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Tailor

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Soft

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {k : K} {p q : ℝ} {r : Reed} {G : Rest} {H : MF}

abbrev ink_tol (s : Stage) := s.fy (s.v 230.069)
abbrev ink_cost (s : Stage) := s.fy (s.v 230.06)

lemma mass_pos (s : Stage) : 0 < s.n := mon_pos _

lemma mass (s : Stage) : ExactPrice (-s.bandN) s.n := by
  rw [Params.n, show -s.bandN = s.fy (-s.β) by eprice []]
  exact ExactPrice.mon _

namespace Clearing

open MvPolynomial

/-- Homogenize an evaluation expression. -/
def clear (P : MvPolynomial (Fin 4) KC) (d : ℕ) (x : K) (A : Fin 4 → K) : KC :=
  ∑ v ∈ P.support,
    (x ^ (d - ∑ i ∈ v.support, v i) * ∏ i ∈ v.support, A i ^ (v i)) • P.coeff v

variable {P : MvPolynomial (Fin 4) KC} {d : ℕ}

section
omit [Request] [Design] [Forecast]

lemma cleared (hp : P.totalDegree ≤ d) (x : K) (a : Fin 4 → K) :
    clear P d x (fun i => x * a i) = x ^ d • P.eval (fun i => (a i : KC)) := by
  rw [clear, eval_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i ∈ v.support, v i ≤ d := (le_totalDegree hv).trans hp
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel this, mul_smul,
    KC.smul_def (∏ i ∈ v.support, a i ^ v i)]
  push_cast
  rw [mul_comm (P.coeff _)]

lemma poly (hp : P.totalDegree ≤ d)
    {x : K → K} {A : K → Fin 4 → K} (hx : LowDegree 1 x)
    (ha : ∀ i, LowDegree 3 (fun t => A t i)) :
    LowDegree (3 * d) (fun t => clear P d (x t) (A t)) := by
  refine LowDegree.sum fun v hv => LowDegree.smul_const ?_ _
  refine ((hx.pow _).mul (LowDegree.prod fun i _ => (ha i).pow _)).mono ?_
  have : ∑ i ∈ v.support, v i ≤ d := (le_totalDegree hv).trans hp
  rw [← Finset.mul_sum]
  omega

end

/-- Substitution variables multiplied through by normalized charge. -/
def args (s : Stage) (z Q I : K) : Fin 4 → K :=
  let a := s.n * Q
  ![Q * a, s.n⁻¹, Q * (a * unseat s z), Q * (a * I - 1/2)]

lemma poly_args {z Q I : K → K}
    (hz : LowDegree 1 z) (hq : LowDegree 1 Q) (hi : LowDegree 1 I)
    (j : Fin 4) : LowDegree 3 (fun t => args s (z t) (Q t) (I t) j) := by
  have a := hq.const_mul s.n
  have u : LowDegree 1 (fun t => unseat s (z t)) := by
    simp only [unseat, div_eq_mul_inv]; exact hz.mul_const _
  fin_cases j
  · exact (hq.mul a).mono (by decide)
  · exact LowDegree.const _
  · exact hq.mul (a.mul u)
  · exact hq.mul ((a.mul hi).sub (LowDegree.const _))

lemma subst_args (s : Stage) (hr : 0 < r.q) :
    args s (seat s (asLeg s r).y) (asLeg s r).q (asLeg s r).I =
      fun i => (asLeg s r).q * r.args i := by
  change args s (seat s (r.B / r.q)) (r.q / s.n) ((r.level + 1/2) / |r.q|) =
    fun i => (r.q / s.n) * r.args i
  simp only [args, seat, unseat, mul_div_cancel_left₀ _ (mon_pos _).ne', abs_of_pos hr,
    mul_div_cancel₀ _ (mass_pos s).ne', mul_div_cancel₀ _ hr.ne', add_sub_cancel_right]
  funext i; fin_cases i
  · rfl
  · change s.n⁻¹ = r.q / s.n * r.q⁻¹
    field_simp
  · rfl
  · rfl

end Clearing

/-- Cleared approximant. -/
def printSet (s : Stage) (P : K → MvPolynomial (Fin 4) KC) : Stamps :=
  fun z a Q I =>
    (mon (inkPrice s))⁻¹ • Clearing.clear (P a) (inkPower s) Q (Clearing.args s z Q I)

def StampPoly (s : Stage) (S : Stamps) : Prop :=
  ∀ (a : K) {z Q I : K → K}, LowDegree 1 z → LowDegree 1 Q → LowDegree 1 I →
    LowDegree (shadeDegree s) (fun t => S (z t) a (Q t) (I t))

def reading (s : Stage) (S : Stamps) (r : Reed) : KC :=
  let b := asLeg s r
  (S (seat s b.y)).read s r.spin b.q b.I

section
variable {P : K → MvPolynomial (Fin 4) KC} (hp : ∀ a, (P a).totalDegree ≤ inkPower s)
include hp

lemma poly_printSet : StampPoly s (printSet s P) := by
  have : 3 * inkPower s ≤ shadeDegree s := by
    exact_mod_cast (show (3:ℝ) * s.v 230.08 ≤ s.v 230.085 by eprice [])
  exact fun a _ _ _ hz hq hi =>
    ((Clearing.poly (hp a) hq (Clearing.poly_args hz hq hi)).mono this).const_smul _

lemma read_printSet (hq : 0 < r.q) : reading s (printSet s P) r =
    (mon (inkPrice s))⁻¹ • (P r.spin).eval (fun i => (r.args i : KC)) := by
  have h : 0 < (asLeg s r).q := div_pos hq (mass_pos s)
  unfold reading Stamp.read printSet
  dsimp only
  rw [Clearing.subst_args _ hq, Clearing.cleared (hp _), smul_comm,
    inv_smul_smul₀ (pow_pos h _).ne']

end

/-! ## Grid estimate -/

/-- The level lattice suffices for interpolation. -/
private lemma grid_point {a z Q I : K} (ha : SpinOK a) (hz : Price 0 z)
    (pos : 0 < Q) (hq : ExactPrice 0 Q) (nn : 0 ≤ I) (hi : Price 0 I) :
    ∃ r, s.TestReed r ∧ 0 < r.q ∧ r.spin = a ∧ seat s (asLeg s r).y = z ∧
      (asLeg s r).q = Q ∧ High 0 ((asLeg s r).I - I) := by
  let c := Q * s.n
  have hc : 0 < c := mul_pos pos (mass_pos s)
  have cp : ExactPrice (-s.bandN) c := by simpa using hq.mul (mass s)
  have bn : -s.bandN < 0 := by eprice [s.weight_pos]
  let L := K.floor (I*c)
  have ln : 0 ≤ L := IntK.zero.le_floor_iff.mpr (mul_nonneg nn hc.le)
  have lp : Price (-s.bandN) L := (by simpa using hi.mul cp.price : Price (-s.bandN) (I*c)).of_abs_le
    ((abs_of_nonneg ln).le.trans ((K.floor_le _).trans (le_abs_self _)))
  have y : unseat s z * c / c = unseat s z := mul_div_cancel_right₀ _ hc.ne'
  refine ⟨((unseat s z * c, c), a, L),
    ⟨⟨ha, IntK.floor _, ln⟩, ⟨cp.price, cp.low.mono bn.le, ?_⟩, lp, ?_⟩, hc, rfl,
    (congrArg (seat s) y).trans (seat_unseat s z), mul_div_cancel_right₀ _ (mass_pos s).ne', ?_⟩
  · change Price _ (unseat s z * c / c)
    rw [y, unseat]
    exact (hz.div (ExactPrice.mon _).low).mono (by eprice [s.weight_pos])
  · rw [Plane.Λ_baseNote]; exact Price.zero
  · change High 0 ((L+1/2) / |c| - I)
    rw [abs_of_pos hc, div_sub' hc.ne', mul_comm c I]
    have b : Price 0 (L+1/2-I*c) := Price.one.of_abs_le (by
      rw [abs_one, abs_le]
      dsimp [L]
      constructor <;> linarith only [K.floor_le (I*c), K.lt_floor_add_one (I*c)])
    exact (b.div cp.low).high (by linarith only [bn])

-- Internal lemmas below share the following ambient theories.

set_option linter.unusedSectionVars false
variable [ArcTheory] [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory]
variable [EE.Theory] [Cal.ZoomTheory] [PlaneTheory]
variable [ElemTheory]

variable {S : Stamps}

lemma grid_estimate (h : StampPoly s S)
    (hr : ∀ r, s.TestReed r → 0 < r.q → Price p (reading s S r)) :
    Price p (blots S) := by
  refine price_blots.mpr fun z hz a q I ha hq hi => ?_
  have grid : Roomy (fun i : Node s => (i.val.succ : K)) :=
    Roomy.natCast.comp (Nat.succ_injective.comp Fin.val_injective)
  refine (h a (.const z) .X (.const I)).price_grid grid (fun i => ?_) q hq
  let Q : K := i.val.succ
  have pos : 0 < Q := Nat.cast_pos.mpr (Nat.succ_pos _)
  have ex : ExactPrice 0 Q := ⟨grid.price i, by
    simpa only [Nat.cast_zero, sub_zero] using Roomy.natCast.gap (Nat.succ_ne_zero i.val)⟩
  choose r tr pr spin st eq diff using fun j : Node s =>
    grid_point (s := s) ha hz pos ex (Nat.cast_nonneg _) (grid.price j)
  refine (h a (.const z) (.const Q) .X).price_grid (grid.perturb diff) (fun j => ?_) I hi
  have b := hr _ (tr j) (pr j)
  simp only [reading, Stamp.read, eq, st, spin] at b
  simpa only [smul_inv_smul₀ (pow_pos pos _).ne', mul_zero, zero_add]
    using (ex.price.pow (inkPower s)).smul b

/-! ## Witness and covariance -/

structure Ink (s : Stage) (G : Rest) (k : K) (H : MF) (p : ℝ) (S : Stamps) : Prop where
  poly : StampPoly s S
  price : Price (p - ink_cost s) (blots S)
  read : k = 0 → ∀ r, s.TestReed r → 0 < r.q →
    Price (p + ink_tol s) (paint s G H r - reading s S r)
  opp : k = 0 → ∀ r, s.TestReed r → s.TestReed r.opp ∧ paint s G H r.opp = paint s G H r
  blank : k ≠ 0 ∨ Dead s G H → S = 0

lemma P_scale (t : Keyboard) (H : MF) (r : Reed) (c : K) :
    t.P (c • H) r = c • t.P H r := by
  rw [← IsScalarTower.algebraMap_smul KC c H]
  unfold Keyboard.P Keyboard.direct Rest.trio
  rw [couple_smul_left, Algebra.smul_def]

lemma paint_scale (c : K) :
    paint s G (c • H) r = c • paint s G H r := by rw [paint, paint, P_scale, smul_comm]

lemma Ink.scale (h : Ink s G k H p S) {c : K} (hc : ExactPrice q c) :
    Ink s G k (c • H) (q+p) (c • S) := by
  refine ⟨fun a _ _ _ x y z => (h.poly a x y z).const_smul c, ?_, fun hk r hr hr' => ?_,
    fun hk r hr => ⟨(h.opp hk r hr).1, by rw [paint_scale, paint_scale, (h.opp hk r hr).2]⟩, ?_⟩
  · rw [add_sub_assoc]; exact hc.price.smul h.price
  · have eq : reading s (c • S) r = c • reading s S r := smul_comm _ c _
    rw [paint_scale, eq, ← smul_sub, add_assoc]
    exact hc.price.smul (h.read hk r hr hr')
  · intro hb
    refine (congrArg (c • ·) (h.blank (hb.imp_right fun d r hr => ?_))).trans (smul_zero _)
    have e := d r hr
    rw [P_scale, smul_eq_zero] at e
    exact e.resolve_left hc.low.ne_zero

lemma ink_exists (b : Mode.Board s (s.keys G))
    (h : k = 0 → Reg H ∧ Still H ∧ Mode.CorePrice s (p - s.fy 100) H ∧ Mode.RadialData s (p - s.fy 100) H) :
    ∃ S, Ink s G k H p S := by
  have opp : k = 0 → ∀ r, s.TestReed r → s.TestReed r.opp ∧ paint s G H r.opp = paint s G H r := by
    intro hk r hr
    have c := b.calibration hr
    have i := b.insertions.note (h hk).1 (h hk).2.1 c.center
    have eq : (s.keys G).center r.opp = ((s.keys G).center r).opp := by
      rw [Keyboard.center, c.root_opp]; exact Frame.play_opp ..
    exact ⟨c.opp, by rw [paint, paint, Keyboard.P, eq, i.opp]; rfl⟩
  by_cases hb : k ≠ 0 ∨ Dead s G H
  · refine ⟨0, fun _ _ _ _ _ _ _ => .const 0, ?_, fun hk r hr _ => ?_, opp, fun _ => rfl⟩
    · exact price_blots.mpr fun _ _ _ _ _ _ _ _ => Price.zero
    · simp [paint, reading, Stamp.read, (hb.resolve_left (not_not.mpr hk)) r hr, Price.zero]
  obtain ⟨reg,still,core,rad⟩ := h (not_not.mp fun hn => hb (.inl hn))
  choose P deg near using b.polynomial.response reg still rad
  have poll := poly_printSet deg
  have fee := (ExactPrice.mon (inkPrice s)).low.inv
  have see r (hr : s.TestReed r) (hq : 0 < r.q) :
      Price (p + ink_tol s) (paint s G H r - reading s (printSet s P) r) := by
    rw [paint, read_printSet deg hq, ← smul_sub]
    refine (fee.smul (near _ r hr rfl hq)).mono ?_
    simp [inkPrice, Params.pole]
    eprice [s.weight_pos]
  refine ⟨_, poll, grid_estimate poll (fun r hr hq => ?_), fun _ => see, opp, fun e => (hb e).elim⟩
  have paint_bound : Price (p - ink_cost s) (paint s G H r) := by
    refine (fee.smul ((b.insertions.note reg still (b.calibration hr).center).direct core)).mono ?_
    simp [inkPrice, Params.pole]
    eprice [s.weight_pos]
  simpa using paint_bound.sub ((see r hr hq).mono (by eprice [s.weight_pos]))

/-! ## Estimates after normalization -/

namespace Ink

variable (h : Ink s G k H p S) (unit : Price 0 (blots S)) (lb : -5*crumb s ≤ p)
include h unit lb

lemma prints : Prints s k (paint s G H) (Dead s G H) S := by
  have b := price_blots.mp unit
  refine ⟨fun a Q I _ => h.poly a .X (.const Q) (.const I),
    fun {z} hz => ⟨fun a I _ => h.poly a (.const z) .X (.const I),
      fun a Q _ => h.poly a (.const z) (.const Q) .X, b _ hz⟩,
    fun {z} hz r hk hr pos => ?_, ?_⟩
  · dsimp only
    intro hn hq hi
    refine ((h.read hk r hr pos).mono (by eprice [s.weight_pos, lb])).sub_trans ?_
    unfold reading Stamp.read
    dsimp only
    rw [← smul_sub]
    have diff := (h.poly r.spin .X (.const (asLeg s r).q) (.const (asLeg s r).I)).lip
      (fun x hx => b x hx _ _ _ hr.valid.spin hq.price hi) (nearby hz hn) hz hn
    exact ((hq.pow _).low.inv.smul diff).mono (by simp)
  · intro z _ e
    rw [h.blank e]
    exact fun _ _ _ _ _ _ => Price.zero

private lemma paint_growth (hk : k = 0) {y : ℝ} (hy : y ≤ 0)
    (hr : s.TestReed r) (pos : 0 < r.q) (hz : Price y (seat s (asLeg s r).y)) :
    Price (shadeDegree s * y - s.ny (s.v 230.10)) (paint s G H r) := by
  have top : Price (-s.bandN) r.q := hr.audible.top
  have bot : Low 0 r.q := hr.audible.low
  have qp : Price 0 (asLeg s r).q := (top.div (mass s).low).mono (by simp)
  have ql : Low s.bandN (asLeg s r).q := (bot.div (mass s).price (mass_pos s).ne').mono (by simp)
  have bn : -s.bandN ≤ 0 := by eprice [s.weight_pos]
  have ip : Price (-s.bandN) (asLeg s r).I :=
    ((hr.level.add (by ezprice [bn])).div bot.abs).mono (by simp)
  have zy : (shadeDegree s : ℝ) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
  rw [← sub_add_cancel (paint s G H r) (reading s S r)]
  refine ((h.read hk r hr pos).mono (by eprice [s.weight_pos, lb, zy])).add ?_
  exact ((ql.pow _).inv.smul ((h.poly r.spin .X (.const _) (.const _)).grow
    (fun z bz => (h.poly r.spin (.const z) (.const _) .X).grow
      (fun i bi => price_blots.mp unit z bz _ _ _ hr.valid.spin qp bi) bn ip) hy hz)).mono
    (by eprice [s.weight_pos])

lemma growth (hk : k = 0) {y : ℝ} (hy : y ≤ 0)
    (hr : s.TestReed r) (hz : Price y (seat s (asLeg s r).y)) :
    Price (inkPrice s + (shadeDegree s * y - s.ny (s.v 230.10))) ((s.keys G).P H r) := by
  suffices Price (shadeDegree s * y - s.ny (s.v 230.10)) (paint s G H r) by
    simpa only [paint, smul_inv_smul₀ (mon_pos _).ne'] using (Price.mon (inkPrice s)).smul this
  have hn : r.q ≠ 0 := hr.audible.low.ne_zero
  rcases lt_or_gt_of_ne hn with neg|pos
  · have e := h.opp hk r hr
    have eq : (asLeg s r.opp).y = (asLeg s r).y := neg_div_neg_eq _ _
    rw [← e.2]
    exact h.paint_growth unit lb hk hy e.1 (neg_pos.mpr neg) (by rwa [eq])
  · exact h.paint_growth unit lb hk hy hr pos hz

end Ink

/-! ## Joint normalization -/

variable {i : Beat} {v : Ribbon} {u : K → Splits} {T : MF}

def mirror (i : Beat) (v : Ribbon) : Prop := i = 0 ∧ revR v = v

def SizedHere (s : Stage) (G : Rest) (i : Beat) (v : Ribbon) : Prop :=
  let k := index i
  let H := test s G i v
  TestSize s G i v ∧
    ∃ T, Lawn s k H T ∧
      (i = 0 → Lawn s k (dark H) (dark T)) ∧
      Exhibition s k T s.siteF (mirror i v) (paint s G H) (Dead s G H)

/-- Cost before joint normalization. -/
lemma readings_price {flag : Prop} (g : Gauge s i flag p H T u)
    (h : Ink s G (index i) H p S) :
    Price (p - s.fy (s.v 230.16)) (readings u S) :=
  ⟨g.price.mono (by eprice [s.weight_pos]), h.price.mono (by eprice [s.weight_pos])⟩

lemma sized (l : Loom s i (mirror i v)) (f : Scion s (index i) (test s G i v))
    (ex : ExactPrice p v)
    (g : Gauge s i (mirror i v) p (test s G i v) T u)
    (h : Ink s G (index i) (test s G i v) p S)
    (unit : ExactPrice 0 (readings u S)) :
    SizedHere s G i v := by
  have lawn := g.lawn l unit.price.1 f
  have lb := g.lower unit.price.1
  refine ⟨⟨ex.price.mono (by eprice [s.weight_pos, lb]), ?_, ?_, ?_, ?_⟩, T, lawn,
    fun eq => ?_, l.exhibition g unit (h.prints unit.price.2 lb)⟩
  · intro e
    exact unit.low ((readings_price g h).high (by eprice [s.weight_pos, e.le ex.low]))
  · intro hb e
    have price : Price (p - s.ny (s.v 230.38)) (readings u S) := by
      rw [h.blank (hb.imp_left (mt (zero_beat l.static)))]
      exact ⟨g.price, price_blots.mpr fun _ _ _ _ _ _ _ _ => Price.zero⟩
    exact unit.low (price.high (by eprice [s.weight_pos, e.le ex.low]))
  · rintro r rfl hr
    have hz : Price (-s.pitchR) (seat s (asLeg s r).y) :=
      ((Price.mon _).mul hr.audible.pitch).mono (by eprice [s.weight_pos])
    exact (h.growth unit.price.2 lb rfl (by eprice [s.weight_pos] : -s.pitchR ≤ 0) hr hz).mono
      (by eprice [s.weight_pos])
  · rintro r rfl hr hz
    exact (h.growth unit.price.2 lb rfl le_rfl hr hz).mono (by simp [sub_eq_add_neg])
  · subst i; exact l.lawn_dark lawn

lemma scion_scale (f : Scion s k H) (c : K) : Scion s k (c • H) :=
  ⟨f.reg.const_smul _, f.sym.const_smul _, f.flo.const_smul _, fun t => (Hol.const c).smul (f.hol t)⟩

lemma normalize (l : Loom s i (mirror i v)) (f : Scion s (index i) (test s G i v))
    (scale : ∀ c : K, test s G i (c • v) = c • test s G i v)
    (rev : ∀ c : K, revR (c • v) = c • revR v)
    (ex : ExactPrice p v)
    (g : Gauge s i (mirror i v) p (test s G i v) T u)
    (h : Ink s G (index i) (test s G i v) p S) :
    ∃ c : K, 0 < c ∧ SizedHere s G i (c • v) := by
  have low : Low (p + 5*crumb s) (readings u S) :=
    fun ⟨_,a,b⟩ => g.low ⟨_,a,b.1⟩
  obtain ⟨q,hq⟩ := between (readings_price g h) low
  have hc := ExactPrice.mon (-q)
  have e : mirror i (mon (-q) • v) = mirror i v := by
    rw [mirror, mirror, rev, smul_right_inj hc.low.ne_zero]
  refine ⟨_, mon_pos _, sized (e.symm ▸ l) (by rw [scale]; exact scion_scale f _) (hc.smul ex)
    (by rw [e, scale]; exact l.gauge_scale g hc) (by rw [scale]; exact h.scale hc) ?_⟩
  have exact := hc.smul hq
  rw [neg_add_cancel] at exact
  exact exact

/-! ## Bringing in the tests -/

variable [Test] [ModeTheory]

lemma resize (l : Loom s i (mirror i v)) (calm : Calm s G)
    (e : Eligible s i v) (ex : ExactPrice p v) :
    ∃ c : K, 0 < c ∧ SizedHere s G i (c • v) := by
  let t := Test.rules l.val calm
  have ti : TestIn s i v := ⟨⟨e.pad.lifts, fun a h =>
    (e.pad.freq a h).mono (by eprice [s.weight_pos])⟩, e.free, e.tick, e.pure⟩
  obtain ⟨F,broad,shell,cost,matchOn⟩ := t.broad ti e.pad
  have sc : Scion s (index i) (test s G i v) := by
    refine ⟨(t.band ti).reg, (t.normal ti).sym, by rw [← lab_tag e.pure]; exact (t.band ti).flo,
      fun r => ((shell 0 r).mono (fun z hz => ⟨?_, hz.2⟩)).congr (fun z hz => (matchOn hz.1).symm)⟩
    rw [mem_disc, sub_zero]
    exact Price.high hz.1 (by eprice [s.weight_pos])
  have core {X : K4} (hx : Price (-s.pitchR) (X 2)) : X ∈ Soft.core s :=
    hx.mono (by eprice [s.weight_pos])
  have ready : index i = 0 →
      Reg (test s G i v) ∧ Still (test s G i v) ∧
      Mode.CorePrice s (p - s.fy 100) (test s G i v) ∧ Mode.RadialData s (p - s.fy 100) (test s G i v) := by
    intro hk
    have flo := sc.flo
    rw [hk, tag_zero] at flo
    have b := cost p ex.price
    refine ⟨sc.reg, flo.still, fun X hx => by rw [matchOn (core hx)]; exact b _,
      onSlice F, broad.profile.reg.sec, fun _ _ hx => (matchOn (core hx)).symm,
      fun r => (shell 0 r).comp (.pair .id (.const r)) (fun _ hx => ⟨hx, by simp⟩),
      fun _ _ _ => b _⟩
  obtain ⟨S,h⟩ := ink_exists ((ModeTheory.ensemble l.val).keys calm.timber) ready
  let sh := Test.shade l.val e.tick e.pure
  have d := sh.spec e.pad e.free
  have tw : Twig s (ell s i) 8 (shade s i v) := ⟨d.uniform, d.flo, d.poly⟩
  have m : mark s i (shade s i v) = 0 := by
    funext a
    have f := congrFun e.free a
    have g := congrFun d.trace a
    by_cases pp : Pin s i a
    · have n : ¬ Free s i a := fun b => b.1 pp
      simp [sight, keep, mask, pins, mark, pp, n] at f g ⊢
      exact g.trans f.symm
    · simp [mark, pins, mask, pp]
  have even : mirror i v → revF (shade s i v) = shade s i v := by
    rintro ⟨rfl,hv⟩
    rw [← sh.rev e.pad e.free, neg_zero, hv]
  have low {q} (b : Balm q (shade s i v)) : q ≤ p + crumb s := by
    rw [← sub_le_iff_le_add]
    refine Price.le ?_ ex.low
    rw [← d.trace, sight]
    have pate := l.tether.pat_price d.uniform b
    apply Price.add <;> intro a <;> simp only [pins, keep, mask] <;> split
    · exact pate a
    · exact Price.zero
    · exact pate a
    · exact Price.zero
  obtain ⟨u,g⟩ := l.gauge_exists (H := test s G i v) tw d.normal d.jacobi m even
    (sh.price e.pad e.free ex.price) low (fun x hx r => t.compare ti e.pad p ex.price x r hx)
  refine normalize l sc (fun c => ?_) (fun c => ?_) ex g h
  · rw [← IsScalarTower.algebraMap_smul KC c v, ← IsScalarTower.algebraMap_smul KC c]
    exact ((Test.tools l.val).linear calm).smul _ ti
  · funext a; simp only [revR, Pi.smul_apply]; split <;> simp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Tailor
