module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve.Money
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Sheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Origin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Money of the station scores

ADS demit, the real return equations and the weighted screen inverse.
From the seals (glider ringing, and readings for screened harmonics),
we are to set up one return map. Here we value the two groups of
directly controlled returns, in each case
  * first getting the token expenditure back (a possibly large price),
  * then pricing by the unit corresponding to a full transaction.

This makes those equations, controlled separately, in particular
consistent with our global Picard solve by nominal leading identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc Glider Polar Fees

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Pricing the two kinds of seal -/

variable {f : Gateway}

def scoreD (q : Book f) (j : f.Glider) (tail : K) : K :=
  (coastD f.c)⁻¹ * (period f.c * q.mass j * (mon (-detPrize f.c) * tail))

abbrev Banner (f : Gateway) := Fin f.c.banner

abbrev pins (f : Gateway) (t : f.Target) (n : Banner f) : ℕ :=
  (n.val + 1) * (f.crew (f.port t)).len

abbrev prize (f : Gateway) (t : f.Target) (n : Banner f) :=
  emPrize f.c (n.val + 1) (pins f t n)

def scoreE (f : Gateway) (t : f.Target) (n : Banner f) (i : Fin 2) (knot : KC) : KC :=
  -(↑(coastE f.c i) : KC)⁻¹ * (mon (-prize f t n) * knot)

abbrev gain (c : Chance) := c.ω * 1e-18
abbrev mote (c : Chance) := c.ω * 1e-14

/-- Less than the salary bonus. -/
abbrev surplus (c : Chance) : ℝ := c.f * c.m.v 217

abbrev sourceD (c : Chance) := c.bellWidth + (radius c + (rate c + mote c))
abbrev laneE (c : Chance) (i) := rate c + c.ω + hue c i + mote c
abbrev sourceE (c : Chance) (i) := radius c + laneE c i

abbrev dean (c : Chance) : ℝ :=
  rate c + (c.ω * 0.5 + tip c) + inkFee c + c.bellWidth
abbrev twin (c : Chance) (i : Fin 2) : ℝ :=
  (c.ω * 0.5 + tip c) + ticketE c i

lemma dean_lt (c : Chance) : gain c ≤ -(dean c) + sourceD c := by
  xpay c.y.pos []

lemma fee_lt (c : Chance) : sourceD c ≤ -(tip c) + -(100*c.ω) + surplus c := by
  xpay c.y.pos []

lemma hue_cases (c : Chance) (i : Fin 2) : hue c i = 0 ∨ hue c i = c.dWidth := by
  unfold hue; split <;> simp

lemma hue_bounds (c : Chance) (i : Fin 2) : 0 ≤ hue c i ∧ hue c i ≤ c.dWidth := by
  rcases hue_cases c i with e | e <;> xpay c.y.pos [e]

lemma twin_lt (c : Chance) (i : Fin 2) :
    gain c ≤ -(twin c i) + sourceE c i := by
  rcases hue_cases c i with e | e <;> xpay c.y.pos [e]

lemma lane_lt (c : Chance) (i : Fin 2) : sourceE c i ≤ surplus c := by
  xpay c.y.pos [hue_bounds c i]

lemma low_coastD {c : Chance} (v : c.Valid) : Low (dean c) (coastD c) :=
  ((((ExactPrice.mon _).low.mul (radial_low v)).mul (ExactPrice.mon _).low).mul
    (ExactPrice.mon _).low)

lemma low_coastE {c : Chance} (v : c.Valid) (i) : Low (twin c i) (coastE c i) :=
  (radial_low v).mul (ExactPrice.mon _).low

lemma price_coastD {c : Chance} (v : c.Valid) : Price (-(surplus c)) (coastD c) :=
  ((((Price.mon _).mul (radial_price v)).mul (Price.mon _)).mul (Price.mon _)).mono
    (by xpay c.y.pos [])

lemma price_coastE {c : Chance} (v : c.Valid) (i) :
    Price (-(surplus c)) (coastE c i) :=
  ((radial_price v).mul (Price.mon _)).mono (by xpay c.y.pos [hue_bounds c i])

/-- To get leading identity, single out the leading test
`paid`, in denomination **after** taking the token expenditure back.
Thus the candidate `paid` may come from pulling the pricing through
the slot solve by linearity. -/
lemma exactD {q : Book f} (v : f.c.Valid) (hq : q.Pilot) {j tail paid target}
    (reduce : Price (surplus f.c) (mon (-detPrize f.c) * tail - paid))
    (test : Price (sourceD f.c) (period f.c * q.mass j * paid - coastD f.c * target)) :
    Price (gain f.c) (scoreD q j tail - target) := by
  have m := low_coastD v
  have p := ((period_width v).val.mul (hq.column j).normalization.val).mul reduce
  rw [mul_sub] at p
  have lead := (p.mono (fee_lt _)).add test
  rw [sub_add_sub_cancel] at lead
  have cost := (m.inv.mul lead).mono (dean_lt _)
  rw [mul_sub, inv_mul_cancel_left₀ m.ne_zero] at cost
  exact cost

lemma exactE (v : f.c.Valid) {t n i} {knot paid target : KC}
    (reduce : Price (surplus f.c) (mon (-prize f t n) * knot - paid))
    (test : Price (sourceE f.c i) (paid + coastE f.c i * target)) :
    Price (gain f.c) (scoreE f t n i knot - target) := by
  have m := (low_coastE v i).ofK
  have lead := (reduce.mono (lane_lt _ i)).add test
  rw [← add_assoc, sub_add_cancel] at lead
  have cost := (m.inv.mul lead).mono (twin_lt _ i)
  rw [mul_add, inv_mul_cancel_left₀ m.ne_zero] at cost
  rw [scoreE, neg_mul, ← neg_add']
  exact cost.neg

lemma collectD {q : Book f} (v : f.c.Valid) (hq : q.Pilot)
    {p j tail} (h : Price p (scoreD q j tail)) : Price p tail := by
  have lo := ((price_coastD v).inv (low_coastD v).ne_zero).mul
    (((low_pos (period_width v)).mul (low_pos (hq.column j).normalization)).mul
      (ExactPrice.mon (-detPrize f.c)).low)
  have low := lo.mono (q := 0) (by xpay f.c.y.pos [legs_cast f.c])
  rw [scoreD, ← mul_assoc _ (mon _) tail, ← mul_assoc] at h
  have g := low.inv.mul h
  rwa [inv_mul_cancel_left₀ low.ne_zero, neg_zero, zero_add] at g

private lemma em_min (c : Chance) (m k : ℕ) : surplus c ≤ emPrize c m k := by
  have km : emPrize c 0 0 ≤ emPrize c m k := by
    unfold emPrize
    gcongr
    all_goals first | xpay c.y.pos [] | omega
  have h : surplus c ≤ emPrize c 0 0 := by
    rw [emPrize, Nat.cast_zero]
    xpay c.y.pos [legs_cast c]
  exact h.trans km

lemma collectE (v : f.c.Valid) {p t n i knot}
    (h : Price p (scoreE f t n i knot)) : Price p knot := by
  have lo := ((price_coastE v i).ofK.inv (low_coastE v i).ofK.ne_zero).neg.mul
    (ExactPrice.mon (-prize f t n)).low.ofK
  have low := lo.mono (q := 0) (by rw [neg_neg, ← sub_eq_add_neg, sub_nonpos]; exact em_min ..)
  rw [scoreE, ← mul_assoc] at h
  have g := low.inv.mul h
  rwa [inv_mul_cancel_left₀ low.ne_zero, neg_zero, zero_add] at g

/-! ## The direct part of the score -/

open Classical

def valueD (q : Book f) (tail : RowsG f) : RowsG f :=
  fun j w => scoreD q j (tail j w)

def valueE (f : Gateway) (target knot : RowsE f) : RowsE f :=
  fun t n z i =>
    if Payable f.c (n.val + 1) then scoreE f t n i (knot t n z i)
    else target t n z i

lemma validD {q : Book f} (hq : q.Pilot) {tail} (h : RoundRow f.c tail) :
    RoundRow f.c (valueD q tail) where
  lifts := .mul (.const _) (.mul (.mul (.const _) (LiftsOn.id.fst.post hq.lift_mass))
    (.mul (.const _) h.lifts))
  hol j w := .mul (.const _) (.mul (.const _) (.mul (.const _) (h.hol j w)))
  deck turn j w := by simp only [valueD, h.deck turn]

lemma arcD {q : Book f} {tail} (h : Arc tail) : Arc fun s => valueD q (tail s) :=
  arc_pi_iff.mpr (fun j => arc_pi_iff.mpr (fun w =>
    .mul (.const _) (.mul (.const _) (.mul (.const _) ((h.apply j).apply w)))))

lemma arcE {target knot} (h : Arc target) (g : Arc knot) :
    Arc fun s => valueE f (target s) (knot s) := by
  refine arc_pi_iff.mpr (fun t => arc_pi_iff.mpr (fun n =>
    arc_pi_iff.mpr (fun z => arc_pi_iff.mpr (fun i => ?_))))
  unfold valueE
  split
  · exact .mul (.const _) (.mul (.const _) ((((g.apply t).apply n).apply z).apply i))
  · exact (((h.apply t).apply n).apply z).apply i

lemma validE (win : f.Won) {target knot} (h : RowsE.Valid f target) (g : RowsE.Valid f knot) :
    RowsE.Valid f (valueE f target knot) where
  lifts := by
    refine .pi fun i => ?_
    refine Canvas.lifts_select (g := fun n (p : f.Target × Banner f × _) =>
      valueE f target knot p.1 n p.2.2 i) LiftsOn.id.snd.fst (fun n => ?_)
    have l := LiftsOn.id (A := f.Target × Banner f × Spool.Slice) (U := Set.univ)
    have a := l.fst.pair ((LiftsOn.const n).pair l.snd.snd)
    unfold valueE
    split
    · have k := ((l.fst.post win.good.lift_port).post f.lift_crew).word_len
      exact .mul (.const _) (.mul (k.standard fun m =>
        (mon (-emPrize f.c (n.val+1) ((n.val+1)*m)) : KC)) ((a.post g.lifts).apply i))
    · exact (a.post h.lifts).apply i
  trace t n := by
    unfold valueE
    split
    · exact {
        inner := fun h => (g.trace t n).inner (fun e => h (by funext i; simp [e,scoreE]))
        hol := fun p y => hol_pi_iff.mpr (fun i => .mul (.const _) (.mul (.const _)
          (((g.trace t n).hol p y).apply i)))
        period := fun h h' _ => by rw [(g.trace t n).period h h'] }
    · exact h.trace t n

/-! ## Glider test -/

variable [IntegrationTheory] [GenericTheory]

omit [Request] [Design] [Forecast] in
private lemma mean {T a p} {u : K → K} (h : T ≠ 0) (l : Lifts u)
    (hu : ∀ t, Price p (u t - a)) :
    Price p (integralZ (boxZ 0 T) u / T - a) := by
  have e := RoadRates.exact_price h
  have g := (price_integralZ_finite (μ := boxZ 0 T)
    (by rw [boxZ_mass_k,sub_zero]; exact e.price)
    ((l.sub (.const a)).mono (Set.subset_univ _)) (fun t _ => hu t)).div e.low
  rwa [add_sub_cancel_left, integralZ_sub, integralZ_const, boxZ_mass_k, sub_zero,
    smul_eq_mul, sub_div, mul_div_cancel_left₀ _ h] at g

abbrev far (c : Chance) := rate c + 2*c.ω
abbrev laneD (c : Chance) := rate c + mote c

def Stripe (f : Gateway) (s : f.Stop) (y : K) : Prop :=
  ∃ i z, f.c.DeckY z ∧ Price f.c.bellWidth (y - f.seat (.inl (s,i)) - z)

omit [IntegrationTheory] [GenericTheory] in
lemma offStripe (win : f.Won) {j : f.Glider} {y} (hy : ¬Stripe f j.1 y) (k : Kit f)
    (x o) : k.profileD j x y o = 0 := by
  have e (i) : f.bell (.inl (j.1,i)) y = 0 :=
    of_not_not fun h => hy ⟨i, win.banners.seat h⟩
  simp [Kit.profileD,e]

variable [ElemTheory]
variable {k : Kit f} (v : f.c.Valid) (win : f.Won) (ok : k.Good)
include v win ok

/-- A price estimate for a time average followed by a radial and
an angular integral. The off-axis assumption is exact here
(the glider test will have strict support). -/
lemma d_test {j : f.Glider} {target : f.Glider → K}
    {T} (hT : T ≠ 0)
    {B : K → K → K → K}
    (lift : Lifts fun p : K × K × K => B p.1 p.2.1 p.2.2)
    (main : ∀ y x t, Price 0 (f.across j.1 x) →
      Price (laneD f.c) (B y x t - k.profileD j x y (mixD k target)))
    (tiny : ∀ y x t, Price 0 (f.across j.1 x) → ¬Stripe f j.1 y →
      Price (far f.c) (B y x t))
    (off : ∀ y x t, ¬Price 0 (f.across j.1 x) → B y x t = 0) :
    Price (sourceD f.c)
      (((∫ᶻ y in (0 : K)..period f.c, ∫ᶻ x in (-1 : K)..1, ∫ᶻ t in (0 : K)..T, B y x t) / T)
        - coastD f.c * target j) := by
  let P y x := k.profileD j x y (mixD k target)
  let d y x := integralZ (boxZ 0 T) (B y x) / T - P y x
  suffices Price (sourceD f.c)
      (∫ᶻ y in (0 : K)..period f.c, ∫ᶻ x in (-1 : K)..1, d y x) by
    rw [← receiveD v win ok]
    simpa only [d,P, integralZ_sub, div_eq_mul_inv, integralZ_mul_const] using this
  have ld : Lifts (Function.uncurry d) :=
    ((LiftsOn.integralZ_finite
      ((LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)).post lift)).div
        (.const _) (fun _ _ => hT)).sub
          ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (lift_profileD v win ok _ _))
  have r {p y} (h : ∀ x t, Price 0 (f.across j.1 x) → Price p (B y x t - P y x)) :
      Price (radius f.c + p) (integralZ (boxZ (-1) 1) (d y)) := by
    have res {x q} (g : ∀ t, Price 0 (f.across j.1 x) → Price q (B y x t - P y x)) :
        Price q (d y x) := by
      refine mean hT (((LiftsOn.const y).pair ((LiftsOn.const x).pair .id)).post lift) ?_
      intro t
      by_cases hc : Price 0 (f.across j.1 x)
      · exact g t hc
      · have hp : P y x = 0 := offD ok hc ..
        rw [off _ _ _ hc, hp, sub_self]
        exact Price.zero
    refine radial_gain v (whole (j := j.1) v win)
      (((LiftsOn.const y).pair .id).post ld) (fun x _ => res (h x))
      (fun _ _ hx => res (fun _ g => (hx g).elim))
  refine angle v (fun i => f.seat (.inl (j.1,i)))
    (LiftsOn.integralZ_finite (ld.mono (Set.subset_univ _))) (fun y _ => r (main y)) ?_
  intro y _ no
  have hy : ¬Stripe f j.1 y := fun ⟨i,h⟩ => no i h
  have e (x) : P y x = 0 := offStripe win hy ..
  exact (r (p:=far f.c) (by simpa [e,hy] using tiny y)).mono (by xpay f.c.y.pos [])

/-! ## Emitter test -/

omit win in
/-- Price estimate for a backwards radial integral of a pair component,
using angular coverage at just one angle at a time. -/
lemma e_test {t a b} (band : Band f (f.port t).1 a b)
    {s : Finset f.Cell} {y n} (hs : ∀ x ∈ s, f.aim x = (t,n))
    (hy : ∑ x ∈ s, f.bell (.inr (x,true)) y = 1)
    {B : K → KC} (lift : LiftsOn B (Set.Icc a b))
    {target : Targets f} {i}
    (main : ∀ x ∈ Set.Icc a b, Price 0 (f.across (f.port t).1 x) →
      Price (laneE f.c i) (B x - k.profileE t x y (mixE k target) s i))
    (tiny : ∀ x ∈ Set.Icc a b, ¬ Price 0 (f.across (f.port t).1 x) → Price (far f.c) (B x)) :
    Price (sourceE f.c i) (integralZ (boxZ b a) B + coastE f.c i * target t n i) := by
  let P x := k.profileE t x y (mixE k target) s i
  have h : Price (radius f.c + laneE f.c i) (∫ᶻ x in a..b, B x - P x) := by
    have g {p x} (hx : x ∈ Set.Icc a b) (hoff : ¬ Price 0 (f.across (f.port t).1 x)) (hp : p ≤ far f.c) :
        Price p (B x - P x) := by
      have e : P x = 0 := offE ok hoff ..
      rw [e, sub_zero]
      exact (tiny x hx hoff).mono hp
    refine radial_gain v band (lift.sub ((lift_profileE v ok ..).mono (Set.subset_univ _))) ?_
      (fun _ hx he => g hx he (by xpay f.c.y.pos [hue_bounds f.c i]))
    intro x hx
    by_cases hc : Price 0 (f.across (f.port t).1 x)
    · exact main x hx hc
    · exact g hx hc (by xpay f.c.y.pos [hue_bounds f.c i])
  rw [integralZ_sub] at h
  rw [boxZ_symm_k (by rwa [Set.uIcc_of_le band.le]), ← receiveE v ok band hs hy,
    ← sub_neg_eq_add, ← neg_sub']
  exact h.neg

end

section
open ZoomCalc Glider Polar Fees Spool

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {n : ℕ} {b : GLine}

/-! ## Taking back a token expenditure

Compensating by a monomial to look through the linear
solvers. Only at returns with no direct launch in their slot.
-/

abbrev refund (p : ℝ) := (mon (-p) : KC)

private lemma lane_refund {r : Road} {ℓ} (h : r.LaneAt n ℓ .regular b)
    (u : KC) : r.LaneAt n ℓ .regular (u • b) where
  bed e := h.bed (fun z => e (by rw [Pi.smul_apply, z, smul_zero]))
  live e := h.live (fun z => e (by rw [Pi.smul_apply, z, smul_zero]))
  hol p := (h.hol p).linear ((LinearMap.lsmul KC KM u).restrictScalars K)
  period d y z := congrArg (u • ·) (h.period d y z)

section
variable {ℓ : f.register.Label}

lemma ask_refund (h : Ask f n ℓ b 0) (p : ℝ) : Ask f n ℓ (refund p • b) 0 where
  size := h.size
  gliding := h.gliding
  demand := {
    lifts := .smul (.const (refund p)) h.demand.lifts
    symm := fun z => (h.demand.symm z).smul (refund p)
    lane := lane_refund h.demand.lane _ }
  launch := h.launch

lemma ring_refund (q : Book f) (p) :
    q.ring ℓ (refund p • b, 0) = refund p • q.ring ℓ (b,0) := by
  rw [← map_smul]
  congr 1
  exact Prod.ext rfl (smul_zero _).symm

lemma input_refund (h : ED.Input f.road ℓ n b 0) (p) :
    ED.Input f.road ℓ n (refund p • b) 0 where
  cap := h.cap
  hard := h.hard
  allowed := h.allowed
  bed := lane_refund h.bed _
  trace := h.trace
  launch := h.launch
  lifts_b := .smul (.const (refund p)) h.lifts_b
  lifts_a := h.lifts_a
  rich := by
    obtain ⟨p', hb, _⟩ := h.rich
    exact ⟨_, fun z => (Price.mon _).ofK.smul (hb z), fun _ => Price.zero⟩

lemma echo_refund (s : ED.Slate f.road) (p) :
    s.z ℓ (refund p • b) 0 = refund p • s.z ℓ b 0 := by
  have e := map_smul (s.solve ℓ) (refund p) (b,0)
  rw [Prod.smul_mk, smul_zero] at e
  exact congrArg Prod.snd e

end

/-! ## Hearing the glider transaction -/

def heard (q : Book f) (j : f.Glider) (b : GLine) (z : Place) :=
  (contract (star (q.wave j z.2)) (b z)).re

private lemma lift_heard {q : Book f} (hq : q.Pilot) (lift : Lifts b)
    (j : f.Glider) : Lifts (heard q j b) := by
  have w : Lifts fun z : Place => q.wave j z.2 :=
    ((LiftsOn.const j).pair LiftsOn.id.snd).post hq.lift_wave
  refine .re (.sum fun i _ => .sum fun k _ => ?_)
  exact .mul ((w.apply k).apply i).conj ((lift.apply i).apply k)

private abbrev beat (c : Chance) (w y x t : K) : Place :=
  ((t, w - c.y.time.slow * t), x, y)

private abbrev fast (c : Chance) := 2 * K.pi / c.y.time.inherited

omit [Request] [Design] [Forecast] in
lemma re_mul (x : K) (z : KC) : ((x:KC)*z).re = x * z.re := by simp

omit [Request] [Design] [Forecast] in
lemma re_div (z : KC) (x : K) : (z/(x:KC)).re = z.re/x := by
  rw [div_eq_mul_inv, ← KC.ofK_inv, mul_comm, re_mul, mul_comm, div_eq_mul_inv]

private lemma re_reading (v : f.c.Valid) (q : Book f) (j : f.Glider) (w : K) :
    period f.c * (q.reading j b w).re =
      (∫ᶻ y in (0 : K)..period f.c, ∫ᶻ x in (-1 : K)..1, ∫ᶻ t in (0 : K)..fast f.c,
        heard q j b (beat f.c w y x t)) / fast f.c := by
  unfold Book.reading
  rw [re_div, re_div, ← mul_div_assoc, mul_div_cancel₀ _ (period_width v).pos.ne']
  simp only [re_integralZ]
  rfl

structure PatternD (q : Book f) (k : Kit f) (j : f.Glider) (b : GLine)
    (x : State f) : Prop where
  cash : Price (-(surplus f.c)) b
  main (p : Place) : Price 0 (f.across j.1 p.2.1) →
    Price (laneD f.c)
      (heard q j b p - k.profileD j p.2.1 p.2.2 (mapD k x (f.c.slowAngle p.1)))
  tiny (p : Place) : Price 0 (f.across j.1 p.2.1) → ¬Stripe f j.1 p.2.2 →
    Price (far f.c) (heard q j b p)

lemma hearing [ElemTheory] [IntegrationTheory] [GenericTheory]
    (v : f.c.Valid) (win : f.Won) {q : Book f} (hq : q.Pilot) (listen : q.Audible)
    {k : Kit f} (ok : k.Good) {j} (ask : Ask f n (.primary j 1) b 0)
    {x} (h : PatternD q k j b x) (w) :
    Price (sourceD f.c)
      (period f.c * q.mass j * (q.ring (.primary j 1) (b,0) w).re -
        coastD f.c * x.2.1 j w) := by
  rw [mul_assoc, ← sub_add_sub_cancel _ (period f.c * (q.reading j b w).re)]
  refine .add ?_ ?_
  · rw [← mul_sub, ← re_mul _ (q.ring _ _ w), ← KC.sub_re]
    exact ((period_width v).val.mul (listen j ask h.cash w).re).mono (by xpay f.c.y.pos [])
  obtain ⟨_, vt⟩ := v.time
  have ne : fast f.c ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) K.pi_pos.ne') vt.inherited_low.ne_zero
  rw [re_reading v]
  refine d_test (target := sliceD x w) v win ok ne ?_ ?_
    (fun y r t => h.tiny (beat f.c w y r t)) ?_
  · exact ((LiftsOn.id.snd.snd.pair
      ((LiftsOn.const w).sub ((LiftsOn.const _).mul LiftsOn.id.snd.snd))).pair
      (LiftsOn.id.snd.fst.pair LiftsOn.id.fst)).post (lift_heard hq ask.demand.lifts j)
  · intro y r t hr
    have e := h.main (beat f.c w y r t) hr
    rw [Chance.slowAngle] at e
    dsimp only [beat] at e
    rw [sub_add_cancel] at e
    exact e
  · intro y r t hr
    have g : q.wave j (r,y) = 0 :=
      of_not_not fun hg => hr ((hq.column j).core (.inl hg))
    simp [heard, beat, contract, g]

/-! ## Short E returns -/

omit [Request] [Design] [Forecast] in
private lemma weak {a b : K} (h : a ≤ b) : Chance.fog a b :=
  fun _ he => h.trans (le_add_of_nonneg_right (mul_nonneg (by simpa using (K.real_strictMono he).le) (abs_nonneg _)))

lemma active (f : Gateway) {x} (h : Price f.c.outletRate (x - f.center)) :
    f.road.Act x := by
  have cx := Price.mon (f.c.ω * 0.275)
  have e : Price (f.c.ω * 0.275) x := by
    rw [← sub_add_cancel x f.center]
    exact (h.mono (by xpay f.c.y.pos [])).add cx
  have l : f.center / 2 ≤ x := by
    have g : High (f.c.ω * 0.275) (2 * (x - f.center)) :=
      ((Price.ofNat 2).mul h).high (by xpay f.c.y.pos [])
    have := (abs_lt.mp g.abs_lt_mon).1
    change -f.center < _ at this
    linarith
  exact ⟨⟨weak (le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mon_pos _).le)
      ((half_pos (mon_pos _)).le.trans l)),
    weak (abs_lt.mp ((e.high (by xpay f.c.y.pos [])).abs_lt_mon)).2.le⟩, weak l⟩

lemma active_core (v : f.c.Valid) (win : f.Won) {j x}
    (h : Price 0 (f.across j x)) : f.road.Act x :=
  active f ((spread v win h).price.mono (by xpay f.c.y.pos []))

abbrev dock (f : Gateway) (t : f.Target) := (f.port t).1

private lemma crosses (f : Gateway) (s) {x}
    (hx : x ∈ Set.Icc (ED.cut f.road s) (ED.upper f.road s)) :
    f.road.Act x ∧ f.road.InHalf s x := by
  have bound : f.center - mon f.c.outletRate ≤ x ∧ x ≤ f.center + mon f.c.outletRate := by
    cases s
    · exact ⟨(sub_le_self _ (mon_pos _).le).trans hx.1, hx.2⟩
    · exact ⟨hx.1, hx.2.trans (le_add_of_nonneg_right (mon_pos _).le)⟩
  constructor
  · apply active
    refine (Price.mon _).of_abs_le ?_
    rw [abs_of_pos (mon_pos _), abs_le]
    constructor <;> linarith
  · cases s
    · exact Or.inl hx.1
    · exact Or.inl hx.2

private lemma anchored (v : f.c.Valid) (win : f.Won) (t) :
    Band f (dock f t) (ED.cut f.road (f.half t)) (ED.upper f.road (f.half t)) := by
  have h := win.good.port_side t
  generalize f.half t = s at *
  cases s
  · exact wire v win h
  · exact gate v win h

abbrev sound (f : Gateway) (t : f.Target) (n : Banner f) : f.register.Label :=
  .note (f.carrier t) (n.val+1 : ℕ)

lemma pure (f : Gateway) (t n) : (sound f t n).PureE := ⟨_, _, by omega, rfl⟩

abbrev thin (c : Chance) := rate c + 0.999 * c.ω

def ping (f : Gateway) (t n) (b : GLine) (z : Place) :=
  (ED.gauge f.c false z).ears (ED.mom f.road (sound f t n) z) (ED.rad f.road (sound f t n) z)
    (b z)

def Seats (f : Gateway) (t : f.Target) (n : Banner f) (y : K)
    (s : Finset f.Cell) : Prop :=
  ∀ a, a ∈ s ↔ f.aim a = (t,n) ∧ f.bell (.inr (a,true)) y ≠ 0

abbrev whereE (f : Gateway) (t : f.Target) (z : Slice) :=
  (f.front (f.carrier t)).Inner f.c (z.1.1,z.2)

structure PatternE (k : Kit f) (t : f.Target) (n : Banner f) (b : GLine)
    (x : State f) : Prop where
  slim : ED.Thin f.road (sound f t n) (thin f.c) b (f.half t)
  main (z : Place) : f.road.Act z.2.1 → f.road.InHalf (f.half t) z.2.1 →
    whereE f t (z.1,z.2.2) → Price 0 (f.across (dock f t) z.2.1) →
    ∀ s, Seats f t n z.2.2 s → ∀ i, Price (laneE f.c i)
      (ping f t n b z i -
        k.profileE t z.2.1 z.2.2 (mapE k x (z.1,z.2.2)) s i)
  tiny (z : Place) : f.road.Act z.2.1 → f.road.InHalf (f.half t) z.2.1 →
    whereE f t (z.1,z.2.2) → ¬Price 0 (f.across (dock f t) z.2.1) →
    Price (far f.c) (ping f t n b z)

lemma emitting [ElemTheory] [IntegrationTheory] [GenericTheory]
    (v : f.c.Valid) (win : f.Won) {Λp m H z} {k : Kit f} (ok : k.Good)
    {t r} (light : ED.Light f.road (sound f t r) m b 0 H z Λp) (lift : Lifts (ping f t r b))
    {x} (hx : Valid f x) (h : PatternE k t r b x) (w : Slice) (i) :
    Price (sourceE f.c i) (z (f.half t) w i + coastE f.c i * x.1 t r w i) := by
  by_cases hw : whereE f t w
  swap
  · have hz : z (f.half t) w = 0 :=
      of_not_not fun e => hw (((light.ends _).trace (by omega) rfl).inner e)
    have he : x.1 t r w = 0 := of_not_not fun e => hw ((hx.e.trace t r).inner e)
    simp [hz, he]
  rw [← sub_add_cancel (z (f.half t) w i) (ED.leading f.road (sound f t r) (f.half t) b w i),
    add_assoc]
  obtain ⟨all,weak⟩ := light.short (pure ..) rfl h.slim w
  apply Price.add
  · by_cases hi : i = 0
    · subst i; exact weak.mono (by xpay f.c.y.pos [hue_bounds f.c 0])
    · have e : hue f.c i = 0 := by unfold hue; simp [hi]
      exact (all.apply i).mono (by xpay f.c.y.pos [e])
  obtain ⟨s,hs,hy⟩ := win.banners.cover t r _ _ hw.outer
  rw [ED.leading, integralZ_apply]
  refine e_test (target := sliceE x w) v ok (anchored v win t)
    (fun a ha => ((hs a).mp ha).1) hy ?_ ?_ ?_
  · exact (((LiftsOn.const w.1).pair (LiftsOn.id.pair (.const w.2))).post lift).apply i
  · intro d hd hc
    obtain ⟨ha,hg⟩ := crosses _ _ hd
    exact h.main (w.1,d,w.2) ha hg hw hc s hs i
  · intro d hd hc
    obtain ⟨ha,hg⟩ := crosses _ _ hd
    exact h.tiny (w.1,d,w.2) ha hg hw hc i

/-! ## Launching with given pins and traces -/

open Wave

def rig (a : Rail f) (u : Canvas f) : Rail f :=
  { a with shoot := Canvas.shoot u }

/-- The idle detuning launches are fixed entirely by the layout
information before glider selection. -/
def chord (p : Foundry) (l : p.Leaf) (y : K) (j : Fin 2) : KC :=
  if j = 0 then (↑(mon (p.token l).gross) : KC) * p.shade l y else 0

def Fixed (a : Rail f) : Prop :=
  ∀ l, (f.token l).det → ∀ z, a.shoot l z = chord f.toFoundry l z.2

lemma rig_fixed (a : Rail f) (u : Canvas f) : Fixed (rig a u) := by
  rintro ⟨d|⟨c,b⟩,j⟩ h z
  · funext i
    change Canvas.shoot u _ _ _ = _
    rw [Canvas.shoot, Canvas.paint_prelude d h]
    rfl
  · unfold Press.token at h
    dsimp only at h
    split at h <;> contradiction

private abbrev shootLoad (f : Gateway) := f.c.m.v 241.35

private lemma cost_ok (win : f.Won) (l) :
    f.pay.cost (.beam l 1) ≤ shootLoad f := by
  refine (win.bound.cost_le _).trans ?_
  rw [Register.Label.size_beam, Int.natAbs_one, one_mul]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add,Nat.cast_one]
  xpay []

lemma rig_ready (v : f.c.Valid) (win : f.Won)
    {a : Rail.Path f} {u : K → Canvas f} (ha : Rail.Ready a)
    (ok : ∀ s, Canvas.OK f (u s))
    (lift : Lifts fun p : K × _ × _ => u p.1 p.2.1 p.2.2)
    (hol : ∀ t, Hol u (disc 0 t)) :
    Rail.Ready fun s => rig (a s) (u s) := by
  have t := tools v win
  have shoot := Canvas.shoot_lifts win t lift
  have hw : shootLoad f ≤ f.c.wall :=
    (Nat.cast_le (α := ℝ)).mp (by xpay [])
  exact {
    funded := fun s => {
      pin := (ha.funded s).pin
      trace := (ha.funded s).trace
      shoot := fun l => (ok s).shoot_at win t l hw
        (f.c.m.pos (by decide +kernel)) (cost_ok win l)
      still := fun h _ q y =>
        (rig_fixed _ _ _ h _).trans (rig_fixed (a s) (u s) _ h (q,y)).symm
      lift_pin := (ha.funded s).lift_pin
      lift_trace := (ha.funded s).lift_trace
      lift_shoot := ((LiftsOn.const s).pair .id).post shoot
      pin_price := (ha.funded s).pin_price
      trace_price := (ha.funded s).trace_price
      shoot_price := fun l => ((ok s).shoot_price win t l).mono
        (sub_le_self _ (by xpay f.c.y.pos [])) }
    lift_pin := ha.lift_pin
    lift_trace := ha.lift_trace
    lift_shoot := shoot
    pin := ha.pin
    trace := ha.trace
    shoot := fun s => hol_pi_iff.mpr fun _ =>
      hol_pi_iff.mpr fun _ => Canvas.shoot_hol (hol s) _ _ }

lemma blank_rail (f : Gateway) : (⟨0, 0, 0⟩ : Rail f).Funded where
  pin _ := ⟨⟨.const _, fun _ => .const _⟩, fun _ _ => rfl⟩
  trace _ := ⟨fun h => (h rfl).elim, fun _ _ => .const _, fun _ _ _ => rfl⟩
  shoot _ := ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ _ => .const _, fun _ _ => rfl⟩
  still _ _ _ _ := rfl
  lift_pin := .const _
  lift_trace := .const _
  lift_shoot := .const _
  pin_price := Price.zero
  trace_price := Price.zero
  shoot_price _ := Price.zero

/-- For probing with fixed idle launches. -/
lemma rig_zero (v : f.c.Valid) (win : f.Won) : ∃ a : Rail f, Fixed a ∧ a.Funded :=
  ⟨_, rig_fixed _ _,
    (rig_ready v win (blank_rail f).ready (fun _ => Canvas.zero)
      (.const _) (fun _ => .const _)).funded 0⟩

end

open Classical ZoomCalc Glider Polar Fees Wave Spool

variable [Request] [Design] [Forecast] [Zoom]

variable {f : Gateway} {σ : Type} [Finite σ]

abbrev tone (f : Gateway) (j : f.Glider) : f.register.Label :=
  .primary j 1

abbrev dE (f : Gateway) (t : f.Target) (n : Banner f) : Index f.c σ :=
  dEm n (Solve.pins f t n)

abbrev nat (f : Gateway) (n : Banner f) : ℤ := (n.val+1 : ℕ)

def rawD (s : Sheet f σ) (cap : ℕ) : RowsG f :=
  fun j w => (s.tails cap j w).re

def rawE (s : Sheet f σ) (cap : ℕ) : RowsE f :=
  fun t n => s.knots cap (f.half t) (f.carrier t) (nat f n)

variable {s : Sheet f σ} {Λp : KC} {q : Book f} {a : Rail f}

section
variable {cap : ℕ} (r : s.Ready cap Λp q a)
include r

lemma rawD_valid : RoundRow f.c (rawD s cap) where
  lifts := by
    unfold Function.uncurry
    simp only [rawD, Sheet.tails, Finset.sum_apply]
    exact .re (.sum fun _ h => (r.row (MI.mem_cap.mp h)).seals.lift_tail)
  hol j w := by
    unfold rawD
    simp only [Sheet.tails, Finset.sum_apply]
    exact (Hol.sum fun _ h =>
      ((r.row (MI.mem_cap.mp h)).seals.tail j).regular.hol w).linear KC.reₗ
  deck turn j w := by
    simp only [rawD, Sheet.tails, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl (fun _ h => ((r.row (MI.mem_cap.mp h)).seals.tail j).deck turn w)

lemma rawE_valid : RowsE.Valid f (rawE s cap) where
  lifts := by
    simp only [rawE, Sheet.knots, Finset.sum_apply]
    have l := LiftsOn.id (A := f.Target × Banner f × Spool.Slice) (U := Set.univ)
    have net := (l.fst.post f.lift_half).pair ((l.fst.post f.lift_carrier).pair
      ((l.snd.fst.standard (nat f)).pair l.snd.snd))
    exact .sum fun _ h => net.post (r.row (MI.mem_cap.mp h)).seals.lift_knot
  trace t n := by
    unfold rawE
    simp only [Sheet.knots, Finset.sum_apply]
    have step {d} (h : d ∈ MI.cap cap) := (r.row (MI.mem_cap.mp h)).seals.knot
      (f.half t) (f.carrier t) (nat f n)
    constructor
    · intro _ _ h
      by_contra ne
      apply h
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun d hd => of_not_not fun e => ne ((step hd).inner e)
    · intro p y
      rw [show (∑ c ∈ MI.cap cap, s.knot c (f.half t) (f.carrier t) (nat f n)) = fun w =>
        ∑ c ∈ MI.cap cap, s.knot c (f.half t) (f.carrier t) (nat f n) w from
        funext fun _ => Finset.sum_apply ..]
      exact .sum fun _ hd => (step hd).hol p y
    · intro _ _ h₁ h₂ z
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun _ e => (step e).period h₁ h₂ z

end

/-! ## Through-cap corner estimates -/

lemma ticketD (f : Gateway) (j) : f.road.Tickets (tone f j) :=
  Road.allowed_primary _ _ (f.c.m.pos (by decide +kernel))

lemma ticketsE (f : Gateway) (t n) : f.road.Tickets (sound f t n) := by
  have h : f.c.banner ≤ f.c.wall := (Nat.cast_le (α := ℝ)).mp (by xpay [])
  exact Road.allowed_note _ _ (by rw [Int.natAbs_natCast]; exact n.isLt.trans_le h)

private lemma small_port (f : Gateway) (t n) : Solve.pins f t n ≤
    (n.val+1)*(2*f.c.singers) := by
  refine Nat.mul_le_mul_left _ ?_
  rw [← Kiosk.toll_target]
  exact f.toll_le ..

section
variable {c : Chance}

omit [Finite σ] in
lemma no_probe : ¬Probe (dDt : Index c σ) := by
  rintro ⟨e, h, he⟩
  refine h.2 (.dt c.mark) (fun hz => ?_) rfl
  have := congrFun he (.inl (.dt c.mark))
  rw [Pi.add_apply, token, MI.basis_ne (by simp), hz] at this
  cases this

omit [Finite σ] in
lemma no_gl (a : Rail f) (j) : a.gl (dDt : Index f.c σ) (tone f j) = 0 := by
  rw [tone,Rail.gl_primary, ite_eq_right]
  intro h
  apply no_probe (σ := σ) (c := f.c)
  exact ⟨0, uses_zero, by simpa using h⟩

omit [Finite σ] in
lemma no_ed (a : Rail f) (t n) :
    a.ed (dE f t n : Index f.c σ) (sound f t n) = 0 := by
  rw [sound,Rail.ed_note, ite_eq_right]
  intro h
  have := congrFun h (.inl .trace)
  rw [token,MI.basis_self] at this
  cases this

private lemma cash_lower (z txn) :
    -(surplus c) ≤ -(detPrize c) + bill z txn (dDt : Index c σ) := by
  rw [clean_dDt.bill_eq,gross_dDt,size_dDt,Nat.cast_add,Nat.cast_one]
  xpay c.y.pos [legs_cast c]

end

/-- Facts for net expenditure and finding the corner. -/
structure Economy (z : Year) (txn : Set σ) (Λp : KC) (q : Book f)
    (s : Sheet f σ) (a : Rail f) : Prop where
  ready : s.Ready z.depth Λp q a
  cal : Fees.Calendar f.c z
  paid : s.Paid z.depth z txn
  origin {d ℓ} : d.size ≤ z.depth → Clean d → f.road.Tickets ℓ →
    ¬Stress.Origin f d ℓ → s.Silent d ℓ
  sharp_knot {d} : d.size ≤ z.depth → Clean d → Price (sharp d) (s.knot d)
  dual (h i n) : s.knots z.depth h i (-n) = star (s.knots z.depth h i n)
  tuned (j w) : Price (f.c.p0 + 2 * f.c.detCash)
    (∑ d ∈ MI.cap z.depth with Probe d, s.tail d j w).re

namespace Economy

variable {z : Year} {txn : Set σ} (h : Economy z txn Λp q s a)
variable {d : Index f.c σ}
include h

lemma v : f.c.Valid := h.ready.prepped.usable.valid
lemma win : f.Won := h.ready.prepped.usable.won
lemma pilot : q.Pilot := h.ready.prepped.ok.pilot

lemma sizeE (t) {n : Banner f} (pn : Payable f.c (n.val+1)) :
    (dE f t n : Index f.c σ).size ≤ z.depth :=
  h.cal.size_em_le pn (small_port f t n)

/-! ## Off the corner -/

lemma off_d (hd : d.size ≤ z.depth) (j)
    (probe : ¬Probe d) (ticket : d ≠ dDt) :
    Price (detPrize f.c + bonus f.c) (s.tail d j) := by
  by_cases e : s.tail d j = 0
  · rw [e]; exact Price.zero
  have hl := (h.ready.row hd).seals.load e
  have so (c : Cheap d) : Stress.Origin f d (tone f j) :=
    of_not_not fun ne => e ((h.origin hd c.1 (ticketD f j) ne).tail rfl)
  have g := h.cal.det_corner txn hl.1 (fun c => (so c).dt rfl)
  exact ((h.paid _ hd).tail.apply j).mono ((g.resolve_left probe).resolve_left ticket)

lemma off_e (hd : d.size ≤ z.depth) (t n)
    (pn : Payable f.c (n.val+1)) (ticket : d ≠ dE f t n) :
    Price (prize f t n + bonus f.c)
      (s.knot d (f.half t) (f.carrier t) (nat f n)) := by
  by_cases e : s.knot d (f.half t) (f.carrier t) (nat f n) = 0
  · rw [e]; exact Price.zero
  have so (c : Clean d) : Stress.Origin f d (sound f t n) :=
    of_not_not fun ne => e ((h.origin hd c (ticketsE f t n) ne).knot rfl _)
  have addr := (h.ready.row hd).seals.address e
  have money := h.cal.em_corner txn (d := d) pn (small_port f t n)
    (by simpa only [nat,Int.natAbs_natCast] using addr.letters)
    (by simpa only [nat,Int.natAbs_natCast,Kiosk.toll_target,Solve.pins,
      mul_comm (n.val+1)] using addr.load)
  have full (c : Clean d) (d') (hd' : Plain d')
      (add : d = token (.dart n) + d') (j) (hj : j ≠ f.c.mark) :
      0 < d (.inl (.idle j)) := by
    refine (so c).dart (n := n) rfl ?_ hj
    have e' : d' (.inl (.dart n)) = 0 := of_not_not (hd'.2 _)
    rw [add, Pi.add_apply, e', add_zero, token, MI.basis_self]
  rcases money full with r | r | ⟨c,r⟩
  · exact (ticket r).elim
  · exact ((((h.paid d hd).knot.apply _).apply _).apply _).mono r
  · exact ((((h.sharp_knot hd c).apply _).apply _).apply _).mono r

/-- Refunded real glider seal, through a generous surplus =
just the real seal at the detuner degree.
Two sums in the error:
 * probe sum (already tuned);
 * other degrees (costly on their own).
-/
lemma reduced_d (j w) : Price (surplus f.c)
    (mon (-detPrize f.c) * rawD s z.depth j w -
      (refund (detPrize f.c) * s.tail dDt j w).re) := by
  rw [refund,re_mul, ← mul_sub]
  refine ((Price.mon _).mul (show Price (detPrize f.c + bonus f.c) _ from ?_)).mono
    (by rw [neg_add_cancel_left]; xpay f.c.y.pos [])
  have m : dDt ∈ (MI.cap z.depth).filter (fun d : Index f.c σ => ¬Probe d) :=
    Finset.mem_filter.mpr ⟨MI.mem_cap.mpr (size_det_le ..), no_probe⟩
  simp only [rawD,Sheet.tails,Finset.sum_apply]
  rw [← Finset.sum_filter_add_sum_filter_not _ Probe, ← Finset.sum_erase_add _ _ m,
    ← add_assoc, KC.add_re, add_sub_cancel_right, KC.add_re]
  refine Price.add ((h.tuned j w).mono (by xpay f.c.y.pos [legs_cast f.c])) ?_
  refine Price.re (Price.sum fun d hd => ?_)
  obtain ⟨ne,hd⟩ := Finset.mem_erase.mp hd
  obtain ⟨mem,out⟩ := Finset.mem_filter.mp hd
  exact (h.off_d (MI.mem_cap.mp mem) j out ne).apply w

/-- Refunded emitter seal = seal at the emitter degree,
again through a surplus. Here all other degrees are costly
on their own. -/
lemma reduced_e (t n) (pn : Payable f.c (n.val+1)) (w i) :
    Price (surplus f.c) (mon (-prize f t n) * rawE s z.depth t n w i -
      refund (prize f t n) * s.knot (dE f t n) (f.half t) (f.carrier t) (nat f n) w i) := by
  rw [refund, ← mul_sub]
  refine ((Price.mon _).ofK.mul (show Price (prize f t n + bonus f.c) _ from ?_)).mono
    (by rw [neg_add_cancel_left]; xpay f.c.y.pos [])
  simp only [rawE, Sheet.knots, Finset.sum_apply]
  rw [← Finset.sum_erase_add _ _ (MI.mem_cap.mpr (h.sizeE t pn)), add_sub_cancel_right]
  refine Price.sum fun d hd => ?_
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
  exact ((h.off_e (MI.mem_cap.mp mem) t n pn ne).apply w).apply i

/-! ## Rates of return: sufficient to test the source on the bench -/

section
variable [ElemTheory] [IntegrationTheory] [GenericTheory]
variable {k : Kit f} (ok : k.Good) {x : State f}
include ok

/-- Glider rows. Take back the token expenditure (prize), here
on the slot source itself. If the pattern test on this
refunded slot succeeds, the hearing formula and corner
estimate combine to give the identity leading matrix. -/
lemma rateD [FourierTheory] (listen : q.Audible)
    (test : ∀ j (b : GLine), Price (-(surplus f.c)) b →
      Set.EqOn b (refund (detPrize f.c) • s.sl dDt (tone f j)) f.bench →
      PatternD q k j b x) :
    Price (gain f.c) (valueD q (rawD s z.depth) - x.2.1) := by
  intro j w
  apply exactD h.v h.pilot (h.reduced_d j w)
  have hd := size_det_le (σ := σ) f.c z
  have r := h.ready.row hd
  have g := (r.slot (ticketD f j)).glide ⟨rfl, rfl, by simp [tone]⟩
  have a0 := g.ask
  rw [no_gl] at a0
  rw [g.tail rfl, no_gl]
  have cash : Price (bill (c := f.c) z txn dDt) (s.gli dDt (tone f j)) := by
    intro p
    unfold Sheet.gli
    by_cases hp : p ∈ f.bench
    · rw [Set.indicator_of_mem hp]
      exact (h.paid _ hd).sl r _ p hp
    · rw [Set.indicator_of_notMem hp]
      exact Price.zero
  have pat := test j (refund (detPrize f.c) • s.gli dDt (tone f j))
    (((Price.mon _).ofK.smul cash).mono (cash_lower ..))
    (fun p hp => by rw [Pi.smul_apply,Pi.smul_apply,Sheet.gli, Set.indicator_of_mem hp])
  have hear := hearing h.v h.win h.pilot listen ok (ask_refund a0 _) pat w
  rw [ring_refund] at hear
  exact hear

/-- Likewise on emitter rows. But here the degree and expenditure
can vary even from seal to seal. Note the test doesn't ask that
we can simultaneously run any sweep with these refunds;
the sweep always runs with the actual prices. -/
lemma rateE (hx : Valid f x)
    (test : ∀ t (n : Banner f), Payable f.c (n.val+1) → ∀ b : GLine,
      ED.Input f.road (sound f t n) f.c.wall b 0 →
      Set.EqOn b (refund (prize f t n) • s.sl (dE f t n) (sound f t n)) f.bench →
      Lifts (ping f t n b) ∧ PatternE k t n b x) :
    Price (gain f.c) (valueE f x.1 (rawE s z.depth) - x.1) := by
  intro t n w i
  simp only [Pi.sub_apply,valueE]
  split
  swap
  · rw [sub_self]
    exact Price.zero
  rename_i pn
  apply exactE h.v (h.reduced_e _ _ pn w i)
  have r := h.ready.row (h.sizeE t pn)
  have hard : (sound f t n).Hard := by
    right
    rw [sound,Register.Label.E_note, ne_eq, Finsupp.single_eq_zero]
    omega
  obtain ⟨b,g⟩ := (r.slot (ticketsE f t n)).ed hard
  have a0 := g.input
  rw [no_ed] at a0
  have ask := input_refund a0 (prize f t n)
  rw [g.knot rfl, no_ed]
  obtain ⟨lift,pat⟩ := test t n pn _ ask
    (fun p hp => by rw [Pi.smul_apply,Pi.smul_apply,g.source hp])
  have hear := emitting h.v h.win ok (h.ready.slate.light ask) lift hx pat w i
  rw [echo_refund] at hear
  exact hear

end

/-! ## Cashing in the score -/

lemma clearD {p} (hp : Price p (valueD q (rawD s z.depth))) :
    Price p (rawD s z.depth) :=
  fun j w => collectD h.v h.pilot ((hp.apply j).apply w)

private lemma address {b i n} (ne : s.knots z.depth b i n ≠ 0) :
    n ≠ 0 ∧ ∃ t, f.half t = b ∧ f.carrier t = i := by
  by_contra out
  apply ne
  simp only [Sheet.knots,Finset.sum_apply]
  refine Finset.sum_eq_zero fun d hd => of_not_not fun e => out ?_
  have a := (h.ready.row (MI.mem_cap.mp hd)).seals.address e
  refine ⟨a.nonzero, f.endpoint b i, ?_⟩
  rcases i with i | i
  · cases b
    · exact ⟨rfl,rfl⟩
    · exact False.elim (a.internal rfl)
  · exact ⟨rfl,rfl⟩

lemma costly {n : ℤ} (hn : ¬Payable f.c n.natAbs) (b i) :
    Price (100 * z.p 0) (s.knots z.depth b i n) := by
  simp only [Sheet.knots,Finset.sum_apply]
  refine Price.sum fun d hd => ?_
  by_cases e : s.knot d b i n = 0
  · rw [e]
    exact Price.zero
  have a := (h.ready.row (MI.mem_cap.mp hd)).seals.address e
  exact ((((h.paid d (MI.mem_cap.mp hd)).knot.apply b).apply i).apply n).mono
    (h.cal.bill_unpaid txn hn a.letters)

lemma clearE {target} (hp : Price (100 * z.p 0) (valueE f target (rawE s z.depth))) :
    Price (100 * z.p 0) (s.knots z.depth) := by
  intro b i
  have ok (n) (hn : 0 ≤ n) : Price (100 * z.p 0) (s.knots z.depth b i n) := by
    by_cases pn : Payable f.c n.natAbs
    swap
    · exact h.costly pn b i
    by_cases e : s.knots z.depth b i n = 0
    · rw [e]
      exact Price.zero
    obtain ⟨ne,t,rfl,rfl⟩ := h.address e
    let m : Banner f := ⟨n.natAbs-1,lt_of_le_of_lt (Nat.sub_le ..) pn.banner⟩
    have v : m.val+1 = n.natAbs := by dsimp [m]; omega
    have eq : nat f m = n := by rw [nat,v]; omega
    rw [← v] at pn
    rw [← eq]
    intro w k
    have a := (((hp.apply t).apply m).apply w).apply k
    rw [valueE,ite_eq_left pn] at a
    exact collectE h.v a
  intro n
  rcases le_total 0 n with g|g
  · exact ok n g
  rw [← neg_neg n, h.dual]
  exact fun w k => (((ok (-n) (by omega)).apply w).apply k).conj

end Economy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve
