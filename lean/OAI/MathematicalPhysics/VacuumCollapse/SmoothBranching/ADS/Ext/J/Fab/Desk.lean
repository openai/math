module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJFabShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMAInstruments
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Wheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI

/-!
# Catalog arithmetic specification

For ADS (junction construction). Three drivers produce catalogs
(reserve, Tanner, solo). Here we isolate the arithmetic engine shared
by all three.

* Input to arithmetic: a shop with its seed chart. The pitches
  already have good charge behavior on short local words.
  The pairs are at the pole and there are exact demand totals.
* Persists on perturbing within the ledger budget: charge behavior
  (if we finally pay for demands), good geometry.
* Gap target: perturb within this budget, keeping demand totals and
  staying near the pole, so *whenever we finish by lifting to actual
  frequencies*, we'll have good arithmetic (spectral gaps and
  optical gaps).
* Lift target: lift with biases prescribed to high precision.
* Thus the output of arithmetic is a valid catalog on spec, with
  the initial biases matched to pair pole masses.

Below: precise requirements and persistence lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open scoped DPrice KArith

open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast]

/-- Charge exponent (single primary). -/
def toll (s : Stage) (w : Weight) : ℝ := if w.high then -s.bandN else 0

namespace Shop

variable (m : Shop) (s : Stage)

/-- Candidate pair (first index `i`). -/
def pair (x : m.Chart) (i : m.Wave) : Det.Bond :=
  (m.pipe x i, m.pipe x (m.bond i))

/-- The static assertions do not use voice or frequency. -/
structure Static : Prop extends m.Wired s where
  structural : m.Structural s
  priced : m.Priced s

/-- A total leg still has good q, and near pitch. -/
structure Rings (x : m.Chart) (a : Ink m.Wave) : Prop where
  band : Book.qBand s (a.word.dot x).q
  high : m.crew = .tanner → ExactPrice (-s.bandN) (a.word.dot x).q
  pitch (i) : i ∈ a → Price 0 ((a.word.dot x).pitch - (x i.2).pitch)

/-- Seed for arithmetic with threshold t>0 (we start pairs at t/2). -/
structure Seed (t : ℝ) (x : m.Chart) : Prop extends m.Static s where
  lifts : Lifts x
  voice : Lifts m.voice
  paid : m.Paid s x
  fixed : m.Fixed s x
  spaced : m.Spaced x
  q_price (i) : ExactPrice (toll s (m.weight i)) (x i).q
  pair (i) : m.first i = true → (m.pair x i).Valid s (t/2) (s.pole (m.weight i))
  location (i) : |(x i).pitch / mon (-s.belt) - m.crew.middle| ≤ 0.049
  lock (h) : m.Cluster x (m.lock h).ink
  probe (p) : m.Cluster x (m.probe p).ink
  spacing (i j) : m.crew ≠ .tanner →
    Price (-s.ny 10) ((x i).pitch - (x j).pitch) →
    Price 0 ((x i).pitch - (x j).pitch)
  bucket (i j) : Price 0 ((x i).pitch - (x j).pitch) →
    Price 0 ((m.bucket i).val - (m.bucket j).val)
  rings (a : Ink m.Wave) : a.card ≤ s.storeCap → m.Cluster x a → ¬ m.Clear a → m.Rings s x a

/-- Coordinates at key zero (final tuning). -/
def reeds (f : m.Tuning) : m.Chart := fun i => ((m.album f).reed s i).1

end Shop

/-- Fresh notes and positive pole gaps at birth, in a form that also
makes sense on appending. -/
structure Retail (b : Book) (s : Stage) (t : ℝ) : Prop where
  fresh (i) : Det.Fresh s (b.note s i)
  ne (i) : (b.lab s i).q ≠ (b.lab s (b.bond i)).q
  pair (i) : (b.lab s i).q < (b.lab s (b.bond i)).q →
    let z : Det.Bond := (b.reed s i, b.reed s (b.bond i))
    z.Valid s t (s.pole (b.weight i)) ∧ 0 < z.Gap s
  discrepancy (i) : (b.lab s i).q < (b.lab s (b.bond i)).q →
    let z : Det.Bond := (b.reed s i, b.reed s (b.bond i))
    Price (s.fy (3*s.e)) (z.Gap s - mon (s.pole (b.weight i)))

/-- Precision in bias matching is relative to nominal power. -/
def AtBirth (a : Album) (s : Stage) (G : Rest) : Prop :=
  ∀ i, (a.lab s i).q < (a.lab s (a.bond i)).q →
    let z : Det.Bond := (a.reed s i, a.reed s (a.bond i))
    ∀ j, j = i ∨ j = a.bond i →
      Price (s.fy 0.03 + 2 * s.amplitude (a.weight j))
        ((s.keys G).bias (a.note s j) + z.m₀ s * a.power (a.bond j))

/-- Specifications common to single-team catalogs. -/
structure Stock (a : Album) (s : Stage) (t : ℝ) (G : Rest) (team : Team) : Prop where
  only : a.Only team
  valid : a.Valid s
  wheel : Ray.Wheel s a.toBook team
  retail : Retail a.toBook s t
  birth : AtBirth a s G

namespace Shop

variable (m : Shop) (s : Stage)

/-- Output of arithmetic. -/
structure Win (t : ℝ) (G : Rest) (x : m.Chart) (f : m.Tuning) : Prop where
  meets : m.Meets (fun i => (f i).1)
  near : m.Nearby s (m.chart s f) x
  reeds : m.Nearby s (m.reeds s f) x
  order (i) : m.first i = true → (m.chart s f i).q < (m.chart s f (m.bond i)).q
  stock : Stock (m.album f) s t G m.crew

end Shop

class GapTheory [Request] [Design] [Forecast] : Prop where
  perturb [Zoom] {s : Stage} {m : Shop} {t : ℝ} {x : m.Chart} :
    s.Valid → 0 < t → m.Seed s t x →
    ∃ y, m.Ledger s x y ∧
      ∀ f, m.Job s y f →
        (m.album f).Nonres s ∧ Ray.Wheel s (m.album f).toBook m.crew

class BiasTheory [Request] [Design] [Forecast] : Prop where
  tune [Zoom] {s : Stage} {m : Shop} {t : ℝ} {x y : m.Chart} {G : Rest}
      (z : m.Wave → K) :
    s.Valid → 0 < t → s.Timber G → m.Seed s t x → m.Ledger s x y →
    Lifts z → (∀ i, Price (s.fy 1) (z i)) →
    ∃ f, m.Job s y f ∧ m.Hits s G f z

class EngineTheory [Request] [Design] [Forecast] : Prop where
  win [Zoom] {s : Stage} {m : Shop} {t : ℝ} {G : Rest} {x : m.Chart} :
    s.Valid → 0 < t → Det.Bond.TrueScale s t → s.Timber G → m.Seed s t x →
    ∃ f, m.Win s t G x f

/-! ## Bond estimates -/

section
omit [Request] [Design] [Forecast]

theorem pos_near {p : ℝ} {x y : K} (hx : 0 < x) (hl : Low p x) (h : High p (y - x)) :
    0 < y := by
  have hk := h.abs_lt hl
  rw [abs_of_pos hx, abs_lt] at hk
  simpa using hk.1
theorem pos_iff_near {p : ℝ} {x y : K} (hl : Low p x) (h : High p (y - x)) :
    0 < y ↔ 0 < x := by
  have ht : Low p y := by
    simpa [add_comm] using hl.add h
  exact ⟨fun u => pos_near u ht h.sub_symm, fun u => pos_near u hl h⟩

private theorem stays {x y : K} (h : Limited x) (e : High 0 (y-x)) :
    Limited y := by simpa using e.shadows.limited.add h

end

theorem n_price (s : Stage) : ExactPrice (-s.bandN) s.n := by
  unfold Params.n
  dprice s.weight_pos []

theorem α_price (s : Stage) : ExactPrice (s.fy ((1-s.β)/2)) s.α :=
  ExactPrice.mon _

namespace Gem
open Det

variable {s : Stage} {t E : ℝ} {z w : Bond} (h : z.Valid s t E)
include h

theorem δ_pos : 0 < z.δ := sub_pos.mpr h.lt

theorem right_pos : 0 < z.2.q := h.pos.trans h.lt

theorem ratio : Price 0 (z.δ / z.1.q) :=
  (Price.real t).of_le (div_pos (δ_pos h) h.pos).le h.ratio.le

theorem price1 : Price (-s.bandN) z.1.q := by
  have hn := (n_price s).ne_zero
  simpa only [zero_add, div_mul_cancel₀ _ hn] using h.charge.price.mul (n_price s).price

theorem lowδ : Low 0 z.δ := by
  dprice [h.low.price, (δ_pos h).ne']

theorem low1 : Low 0 z.1.q := by
  simpa [div_div_cancel₀ (δ_pos h).ne'] using
    (lowδ h).div (ratio h) (div_ne_zero (δ_pos h).ne' h.pos.ne')

theorem low2 : Low 0 z.2.q :=
  (low1 h).of_abs_le (by rw [abs_of_pos h.pos, abs_of_pos (right_pos h)]; exact h.lt.le)

theorem priceδ : Price (-s.bandN) z.δ := by
  simpa only [zero_add, div_mul_cancel₀ _ h.pos.ne'] using (ratio h).mul (price1 h)

theorem price2 : Price (-s.bandN) z.2.q := by
  simpa [Bond.δ] using (priceδ h).add (price1 h)

theorem level2 : Price (-s.bandN) z.2.level := by
  simpa only [zero_add, div_mul_cancel₀ _ (right_pos h).ne'] using h.level.price.mul (price2 h)

theorem level1 : Price (-s.bandN) z.1.level :=
  (level2 h).of_le h.fst.nonneg h.le_level

/-- Transportation of the pair conditions for small changes
of charge. Loosen the ratio threshold, and expect the gap to
be verified separately. -/
theorem move {u G : ℝ} (hu : t < u)
    (e₁ : w.1.2 = z.1.2) (e₂ : w.2.2 = z.2.2)
    (p : Price (room s) (w.1.q-z.1.q)) (q : Price (room s) (w.2.q-z.2.q))
    (hG : ExactPrice G (w.Gap s)) :
    w.Valid s u G := by
  have d : Price (room s) (w.δ-z.δ) := by
    unfold Bond.δ
    dprice s.weight_pos [p, q]
  have l₁ : w.1.level = z.1.level := congrArg Prod.snd e₁
  have l₂ : w.2.level = z.2.level := congrArg Prod.snd e₂
  refine {
    fst := ?_
    snd := ?_
    pos := pos_near h.pos (low1 h) (by dprice s.weight_pos [p])
    lt := sub_pos.mp (pos_near (δ_pos h) (lowδ h) (show High 0 (w.δ-z.δ) by
      dprice s.weight_pos [d]))
    ratio := ?_
    charge := stays h.charge (by dprice s.weight_pos [p, n_price s, price1 h])
    low := stays h.low (by dprice s.weight_pos [d, priceδ h, lowδ h])
    spin := by unfold Reed.spin; rw [e₁, e₂]; exact h.spin
    le_level := by rw [l₁, l₂]; exact h.le_level
    level := stays h.level ?_
    central := ?_
    gap := hG }
  · obtain ⟨a,b,c⟩ := h.fst
    constructor <;> simp only [Reed.spin, Reed.level, e₁] <;> assumption
  · obtain ⟨a,b,c⟩ := h.snd
    constructor <;> simp only [Reed.spin, Reed.level, e₂] <;> assumption
  · have tiny : High 0 (w.δ / w.1.q - z.δ / z.1.q) := by
      dprice s.weight_pos [d, p, priceδ h, low1 h]
    have hle := tiny.shadows.lt ((Shadows.real u).sub (Shadows.real t)) (sub_pos.mpr hu)
    karith [h.ratio, hle]
  · rw [l₂]
    dprice s.weight_pos [q, low2 h, level2 h]
  · unfold Bond.Central
    rw [l₁, l₂]
    rcases h.central with ⟨a,b⟩ | ⟨a,b,c,g,r⟩
    · left
      exact ⟨a, stays b (by dprice s.weight_pos [level2 h, d, q, priceδ h, low2 h])⟩
    · right
      refine ⟨stays a ?_, stays b ?_, c, g, stays r ?_⟩
      · dprice s.weight_pos [n_price s, p, low1 h]
      · dprice s.weight_pos [n_price s, d, lowδ h]
      · dprice s.weight_pos [p,q, low2 h, price1 h, level1 h, level2 h,
          (n_price s).sqrt (mon_pos _).le]

theorem gap_eq_offset : z.Gap s = s.κ + s.c * Coord.offset z.1.1 z.2.1 := by
  rw [Coord.offset_eq h.pos.ne' (right_pos h).ne' (δ_pos h).ne']
  unfold Bond.Gap Bond.shift Bond.δ Coord.q Coord.pitch Coord.b Reed.q Reed.B
  karith

variable (hE : 0 < E) (hb : s.toPlane.Bounds)
include hE hb

theorem exact_offset : ExactPrice 0 (Coord.offset z.1.1 z.2.1) := by
  have ep : ExactPrice 0 (z.Gap s - s.κ) := by
    rw [sub_eq_add_neg, add_comm]
    exact hb.κ.exactPrice.neg.add (h.gap.price.high hE)
  have pp := ep.div hb.c.exactPrice
  rw [gap_eq_offset h, add_sub_cancel_left, mul_div_cancel_left₀ _ hb.c.ne, sub_zero] at pp
  exact pp

theorem shift : Price 0 z.shift ∧ Low s.bandN z.shift := by
  have e : z.shift ^ 2 = Coord.offset z.1.1 z.2.1 * (z.δ / z.1.q) / z.2.q := by
    rw [Coord.offset_eq h.pos.ne' (right_pos h).ne' (δ_pos h).ne']
    change z.shift ^ 2 = z.1.q * z.2.q / z.δ * z.shift ^ 2 * _ / _
    field_simp [h.pos.ne', (right_pos h).ne', (δ_pos h).ne']
  have ep : Price 0 (z.shift ^ 2) ∧ Low (2*s.bandN) (z.shift ^ 2) := by
    dprice s.weight_pos [e, exact_offset h hE hb, ratio h, lowδ h,
      low1 h, price1 h, low2 h, price2 h]
  zprice [ep]

end Gem

theorem pole_pos (s : Stage) (w : Weight) : 0 < s.pole w := by
  unfold Params.pole
  split <;> eprice [s.weight_pos]

section
omit [Zoom] [Request] [Design] [Forecast]

variable {A T : Type} [Prices T] [AddCommGroup T] [PriceGroup T] {p : ℝ}

theorem price_zsmul (n : ℤ) {x : T} (h : Price p x) : Price p (n • x) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul]; exact Price.zero
  | succ m ih => rw [add_smul, one_smul]; exact ih.add h
  | pred m ih => rw [sub_smul, one_smul]; exact ih.sub h

theorem price_dot (w : Word A) {f : A → T}
    (h : ∀ i ∈ w.support, Price p (f i)) : Price p (w.dot f) :=
  Price.sum (fun i hi => price_zsmul (w i) (h i hi))

end

/-! ## Terrain persistence -/

namespace Shop

/-- Geometry available throughout a small perturbation,
even when not paying the demands. In particular, we continue
to have `Rings` as long as the word isn't clear (to be clear
uses only the word grammar, not any coordinate data). -/
structure Shelf (m : Shop) (s : Stage) (x : m.Chart) : Prop where
  static : m.Static s
  bench : m.Bench s x
  valid (i) : (m.pipe x i).Valid
  level (i) : Price (-s.bandN) (m.voice i).level
  voice : Lifts m.voice
  q_pos (i) : 0 < (x i).q
  q_price (i) : ExactPrice (toll s (m.weight i)) (x i).q
  order (i) : m.first i = true → (x i).q < (x (m.bond i)).q
  location (i) : |(x i).pitch / mon (-s.belt) - m.crew.middle| ≤ 0.05
  shift (i) : Price 0 ((x (m.bond i)).pitch - (x i).pitch)
  shift_low (i) : Low s.bandN ((x (m.bond i)).pitch - (x i).pitch)
  lock (h) : m.Cluster x (m.lock h).ink
  probe (p) : m.Cluster x (m.probe p).ink
  spacing (i j) : m.crew ≠ .tanner →
    Price (-s.ny 10) ((x i).pitch - (x j).pitch) →
    Price 0 ((x i).pitch - (x j).pitch)
  bucket (i j) : Price 0 ((x i).pitch - (x j).pitch) →
    Price 0 ((m.bucket i).val - (m.bucket j).val)
  rings (a : Ink m.Wave) : a.card ≤ s.storeCap → m.Cluster x a → ¬ m.Clear a → m.Rings s x a

variable {m : Shop} {s : Stage} {x y : m.Chart} {a : Ink m.Wave} {t : ℝ}

theorem Static.usable (h : m.Static s) : m.Usable s where
  toConsole := h.toConsole
  size := h.structural.wave_card
  bond_lifts := h.structural.lifts_bond
  inv := h.structural.bond_bond

theorem Usable.around (h : m.Usable s) {P : m.Wave → Prop}
    (step : ∀ i, m.first i = true → P i ∧ P (m.bond i)) (i) : P i := by
  cases hi : m.first i
  · simpa only [h.inv i] using (step (m.bond i) (by rw [h.second, hi]; rfl)).2
  · exact (step i hi).1

theorem toll_band {w : Weight} {q : K} (h : ExactPrice (toll s w) q) :
    Book.qBand s q := by unfold toll at h; split at h; exact Or.inl h; exact Or.inr h

theorem cost_band {q : K} (h : Book.qBand s q) :
    Price (-s.bandN) q ∧ Low 0 q := by
  rcases h with h|h <;> dprice s.weight_pos [h]

private theorem toll_move {w : Weight} {q z : K} (h : ExactPrice (toll s w) q)
    (e : Price (room s) (z-q)) : ExactPrice (toll s w) z := by
  unfold toll at *
  split_ifs at h ⊢ <;> dprice s.weight_pos [h,e]

omit [Request] [Design] [Forecast] in
private theorem mid_bound {crew : Team} {z : K} (h : |z - crew.middle| ≤ 0.05) :
    |z| ≤ 1 := by
  apply abs_le.mpr
  rw [abs_le] at h
  cases crew <;> simp only [Team.middle] at h <;> constructor <;> karith [h.1,h.2]

private theorem pitch_bound {p : K} {crew : Team}
    (h : |p / mon (-s.belt) - crew.middle| ≤ 0.05) : Price (-s.belt) p := by
  apply (Price.mon _).of_abs_le
  have a := mon_pos (-s.belt)
  have e := mid_bound h
  rw [abs_div, abs_of_pos a, div_le_iff₀ a, one_mul] at e
  rwa [abs_of_pos a]

theorem Bench.dp (h : m.Bench s x) (k : m.Bench s y)
    (e : m.Nearby s x y) (i) :
    Price (room s - 3*s.pitchR) ((x i).pitch - (y i).pitch) :=
  (h.leg i).pitch_lip (k.leg i) (e i)

theorem Cluster.move (ha : m.Cluster x a) (h : m.Bench s x) (k : m.Bench s y)
    (e : m.Nearby s x y) : m.Cluster y a := by
  intro i hi j hj
  exact Price.sub_trans (by dprice s.weight_pos [h.dp k e i.2])
    ((ha i hi j hj).sub_trans (by dprice s.weight_pos [h.dp k e j.2]))

theorem Bench.total (h : m.Bench s x) (w : Word m.Wave)
    (hb : Book.qBand s (w.dot x).q) : (w.dot x).Bounded s.pitchR where
  price := price_dot w fun i _ => (h.leg i).price
  low := by dprice s.weight_pos [cost_band hb]

theorem Rings.move (r : m.Rings s x a) (h : m.Bench s x) (k : m.Bench s y)
    (e : m.Nearby s y x) : m.Rings s y a := by
  have p : Price (room s) (a.word.dot y - a.word.dot x) := by
    rw [← Word.dot_sub]
    exact price_dot _ fun i _ => e i
  have q : Price (room s) ((a.word.dot y).q - (a.word.dot x).q) := p.snd
  have b : Book.qBand s (a.word.dot y).q := by
    rcases r.band with b|b
    · left; dprice s.weight_pos [b,q]
    · right; dprice s.weight_pos [b,q]
  refine ⟨b, fun ht => by dprice s.weight_pos [r.high ht,q], fun i hi => ?_⟩
  have h₁ := (k.total _ b).pitch_lip (h.total _ r.band) p
  have h₂ := h.dp k e.symm i.2
  exact Price.sub_trans (by dprice s.weight_pos [h₁])
    ((r.pitch i hi).sub_trans (by dprice s.weight_pos [h₂]))

namespace Seed

variable (h : m.Seed s t x)
include h

theorem q_cost (i) : Price (-s.bandN) (x i).q ∧ Low 0 (x i).q :=
  cost_band (toll_band (h.q_price i))

theorem location' (i) :
    |(x i).pitch / mon (-s.belt) - m.crew.middle| ≤ 0.05 :=
  (h.location i).trans (by norm_num)

theorem leg (i) : (x i).Bounded s.pitchR where
  price := by
    have pp := pitch_bound (h.location' i)
    have e := Coord.pitch_mul (h.q_cost i).2.ne_zero
    apply price_prod_iff.mpr
    dprice s.weight_pos [pp, h.q_cost i, e]
  low := by dprice s.weight_pos [h.q_cost i]

theorem bench : m.Bench s x := by
  refine ⟨h.lifts, ?_, h.spaced⟩
  refine h.usable.around ?_
  intro i hi
  rw [h.usable.inv i]
  suffices p : Coord.Two (x i) (x (m.bond i)) s.pitchR from ⟨p,p.symm⟩
  refine ⟨h.leg _, h.leg _, ?_⟩
  change Low _ (m.pair x i).δ
  dprice s.weight_pos [Gem.lowδ (h.pair i hi)]

theorem q_pos : ∀ i, 0 < (x i).q :=
  h.usable.around fun i hi => ⟨(h.pair i hi).pos, Gem.right_pos (h.pair i hi)⟩

theorem level : ∀ i, Price (-s.bandN) (m.voice i).level :=
  h.usable.around fun i hi => ⟨Gem.level1 (h.pair i hi), Gem.level2 (h.pair i hi)⟩

theorem valid : ∀ i, (m.pipe x i).Valid :=
  h.usable.around fun i hi => ⟨(h.pair i hi).fst, (h.pair i hi).snd⟩

theorem ledger : m.Ledger s x x := ⟨h.lifts, .refl, h.paid, h.fixed.fastened⟩

variable [PlaneTheory] (hs : s.Valid)
include hs

theorem shift :
    ∀ i, Price 0 ((x (m.bond i)).pitch - (x i).pitch) ∧
      Low s.bandN ((x (m.bond i)).pitch - (x i).pitch) := by
  refine h.usable.around ?_
  intro i hi
  rw [h.usable.inv i]
  have p : Price 0 ((x (m.bond i)).pitch - (x i).pitch) ∧
      Low s.bandN ((x (m.bond i)).pitch - (x i).pitch) :=
    Gem.shift (h.pair i hi) (pole_pos _ _) hs.frame.plane.bounds
  refine ⟨p, ?_⟩
  dprice s.weight_pos [p]

theorem shelf_near (ly : Lifts y) (e : m.Nearby s y x) : m.Shelf s y := by
  have k := h.bench.move ly e
  have py := k.dp h.bench e
  have diff (i j) : Price (room s - 3*s.pitchR)
      (((y i).pitch - (y j).pitch) - ((x i).pitch - (x j).pitch)) := by
    dprice s.weight_pos [py i, py j]
  refine {
    static := h.toStatic
    bench := k
    valid := fun i => ⟨(h.valid i).spin, (h.valid i).int, (h.valid i).nonneg⟩
    level := h.level
    voice := h.voice
    q_pos := fun i => pos_near (h.q_pos i) (h.q_cost i).2
      ((e i).snd.high (by eprice [s.weight_pos]))
    q_price := fun i => toll_move (h.q_price i) (e i).snd
    order := ?_
    location := ?_
    shift := fun i => by dprice s.weight_pos [h.shift hs i, diff (m.bond i) i]
    shift_low := fun i => by dprice s.weight_pos [h.shift hs i, diff (m.bond i) i]
    lock := fun i => (h.lock i).move h.bench k e.symm
    probe := fun i => (h.probe i).move h.bench k e.symm
    spacing := ?_
    bucket := fun i j p => h.bucket i j (by dprice s.weight_pos [p, diff i j])
    rings := fun a ha p q => (h.rings a ha (p.move k h.bench e) q).move h.bench k e }
  · intro i hi
    have l := h.pair i hi
    apply sub_pos.mp
    apply pos_near (Gem.δ_pos l) (Gem.lowδ l)
    change High 0 (_ - ((x (m.bond i)).q - (x i).q))
    dprice s.weight_pos [e i, e (m.bond i)]
  · intro i
    have d : High 0 (((y i).pitch - (x i).pitch) / mon (-s.belt)) := by
      dprice s.weight_pos [py i]
    have b := d.abs_lt (show Low 0 (0.001 : K) by
      rw [show (0.001 : K) = 1 / 1000 by norm_num]
      dprice [])
    norm_num only [abs_of_pos (show (0:K)<0.001 by norm_num)] at b
    rw [sub_div] at b
    exact (abs_sub_le _ ((x i).pitch / mon (-s.belt)) _).trans
      ((add_le_add b.le (h.location i)).trans (by norm_num))
  · intro i j hc hp
    have q := h.spacing i j hc (by dprice s.weight_pos [diff i j,hp])
    dprice s.weight_pos [diff i j,q]

theorem shelf : m.Shelf s x := h.shelf_near hs h.lifts .refl

end Seed

namespace Shelf

variable (h : m.Shelf s x)
include h

theorem zone (ha : a.card ≤ s.storeCap) (hc : m.Cluster x a) :
    m.Zone s a :=
  zone_of_close ha fun i hi j hj => h.bucket _ _ (hc i hi j hj)

theorem q_cost (i) : Price (-s.bandN) (x i).q ∧ Low 0 (x i).q :=
  cost_band (toll_band (h.q_price i))

theorem pitch (i) : Price (-s.belt) (x i).pitch :=
  pitch_bound (h.location i)

theorem audible (i l) : s.Audible (x i, l) :=
  ⟨(h.q_cost i).1, (h.q_cost i).2, (h.pitch i).mono (by eprice [s.weight_pos])⟩

theorem testReed (i) : s.TestReed (m.pipe x i) := by
  refine ⟨?_, h.audible i _, h.level i, ?_⟩
  · exact ⟨(h.valid i).spin,(h.valid i).int,(h.valid i).nonneg⟩
  · change Price _ (s.baseKey (m.pipe x i) - s.baseKey (m.pipe x i))
    rw [sub_self]
    exact Price.zero

theorem pipe_lifts : Lifts (m.pipe x) :=
  h.bench.lifts.pair (h.voice.fst.pair h.voice.snd.fst)

theorem pair_lifts : Lifts (m.pair x) :=
  h.pipe_lifts.pair (h.pipe_lifts.comp h.static.structural.lifts_bond (Set.mapsTo_univ ..))

theorem cone_lifts : Lifts (fun i => (x i).cone) :=
  Coord.lifts_cone.comp h.bench.lifts (fun i _ => (h.q_pos i).ne')

theorem pitch_lifts : Lifts (fun i => (x i).pitch) :=
  Coord.lifts_pitch.comp h.bench.lifts (fun i _ => (h.q_pos i).ne')

theorem spinTax_lifts : Lifts (m.spinTax s) :=
  (h.voice.fst.mul (.const _)).add (.mul (.const _) (h.voice.snd.fst.add (.const _)))

theorem key_lifts : Lifts (fun i => s.baseKey (m.pipe x i)) := by
  simp only [baseKey_eq (h.q_pos _)]
  exact (LiftsOn.mul (.const _) h.cone_lifts).sub h.spinTax_lifts

theorem spinTax_price (hb : s.toPlane.Bounds) (i) :
    Price (-s.bandN) (m.spinTax s i) := by
  have hp : Price 0 (m.voice i).spin := by
    have q : (m.voice i).spin = 1 ∨ (m.voice i).spin = -1 := (h.valid i).spin
    rcases q with q|q <;> rw [q] <;> dprice []
  unfold spinTax
  dprice s.weight_pos [hb.Ω.price, hb.Φ.price, hp, h.level i]

theorem key_price (hb : s.toPlane.Bounds) (i) :
    Price (-3*s.pitchR) (s.baseKey (m.pipe x i)) := by
  rw [baseKey_eq (h.q_pos i)]
  dprice s.weight_pos [hb.c.price, h.spinTax_price hb i, (h.bench.leg i).cone_price]

end Shelf

end Shop

/-! ## Finish a job -/

def labHom (F : Frame) : Freq →+ Label where
  toFun := F.lab
  map_zero' := by simp [Frame.lab]
  map_add' := by
    intros
    simp only [Frame.lab, Prod.fst_add, Prod.snd_add, mul_add, Prod.mk_add_mk]
    simp only [Prod.mk.injEq]
    refine ⟨⟨?_, trivial⟩, ?_⟩ <;> exact add_add_add_comm ..

omit [Request] [Design] [Forecast] in
theorem lab_dot (F : Frame) {A : Type} (w : Word A) (f : A → Freq) :
    F.lab (w.dot f) = w.dot (fun i => F.lab (f i)) :=
  w.map_dot (labHom F) f

namespace Shop

variable {m : Shop} {s : Stage} {x y : m.Chart} {f : m.Tuning} {t : ℝ}

theorem lab_charge (w : Word m.Wave) :
    (s.frame.lab ((m.album f).charge w)).1 = w.dot (m.chart s f) :=
  w.map_dot ((AddMonoidHom.fst _ _).comp (labHom s.frame)) (m.album f).freq

omit [Request] [Design] [Forecast] in
theorem album_clear (a : Ink m.Wave) : (m.album f).Clear a ↔ m.Clear a := .rfl

theorem Static.structural_album (h : m.Static s) (f : m.Tuning) :
    (m.album f).Structural s := { h.structural with }

theorem Static.priced_album (h : m.Static s) (f : m.Tuning) :
    (m.album f).Priced s := { h.priced with }

/-- The geography at the final frequencies. -/
structure Finish (m : Shop) (s : Stage) (f : m.Tuning) : Prop where
  shelf : m.Shelf s (m.chart s f)
  lifts : Lifts f
  meets : m.Meets (fun i => (f i).1)
  mesh (i) : s.OnMesh (f i).1
  twist (i) : IntK ((f i).2 - (s.frame.lab (f i).1).ell)
  tuned (i) : Price (s.fy 0.20) (s.Λ ((m.album f).note s i))

theorem Seed.current [PlaneTheory] (h : m.Seed s t x)
    (hs : s.Valid) (hl : m.Ledger s x y) : m.Shelf s y :=
  h.shelf_near hs hl.lifts hl.near

theorem Seed.finish [PlaneTheory] (h : m.Seed s t x)
    (hs : s.Valid) (hl : m.Ledger s x y) (hj : m.Job s y f) : m.Finish s f :=
  ⟨h.shelf_near hs hj.lifts_chart (hj.nearby.trans hl.near),
    hj.lifts, hj.meets, hj.mesh, hj.twist, hj.tuned⟩

namespace Finish

variable (h : m.Finish s f)
include h

theorem static : m.Static s := h.shelf.static

theorem fresh (i) : Det.Fresh s ((m.album f).note s i) where
  valid := h.shelf.valid i
  audible := h.shelf.audible _ _
  level := h.shelf.level i
  near := by dprice s.weight_pos [h.tuned i]
  resonance := by dprice s.weight_pos [h.tuned i]

theorem only : (m.album f).Only m.crew := h.static.only

theorem geography : (m.album f).Geography s where
  lifts_freq := h.lifts.fst
  lifts_voice := h.shelf.voice.fst.pair (h.shelf.voice.snd.fst.pair h.lifts.snd)
  voice_valid i :=
    let u := h.shelf.valid i
    ⟨u.spin,u.int,u.nonneg,h.twist i⟩
  onMesh := h.mesh
  tuned i := (h.fresh i).toTuned
  q_pos := h.shelf.q_pos
  q_price := h.shelf.q_price
  location i := by rw [h.only i]; exact h.shelf.location i
  bond_pitch := h.shelf.shift
  lock_local := h.shelf.lock
  probe_local := h.shelf.probe
  spacing i j := by rw [h.only i]; exact h.shelf.spacing i j

theorem clear_zero {a : Ink m.Wave} (ha : m.Clear a) :
    ((m.album f).charge a.word).2 = 0 := by
  obtain ⟨z,hz,-⟩ := ha
  change (AddMonoidHom.snd K K) (a.word.dot (fun i => (f i).1)) = _
  rw [hz, Book.read, Word.dot_dot, Word.map_dot]
  refine (Word.dot_congr z (g:=0) ?_).trans z.dot_zero
  rintro (u|u) -
  · exact congrArg Prod.snd (h.static.locks _ h.meets u)
  · exact congrArg Prod.snd (h.static.probes _ h.meets u)

set_option backward.isDefEq.respectTransparency.types false in
theorem balance : (m.album f).Balance s where
  charge_lock := h.static.locks _ h.meets
  charge_probe := h.static.probes _ h.meets
  clear {a} len hc hz := by
    by_contra hn
    have hr := h.shelf.rings a len hc hn
    apply (cost_band hr.band).2.ne_zero
    refine (congrArg Coord.q (lab_charge (m:=m) (f:=f) (s:=s) a.word).symm).trans ?_
    change s.frame.α^2 * s.frame.cu * ((m.album f).charge a.word).2 = _
    rw [hz, mul_zero]
  near {a} len hc hz := by
    have hr := h.shelf.rings a len hc (fun hc => hz (h.clear_zero hc))
    change ∀ i ∈ a, Price _ (Coord.pitch _ - _)
    rw [lab_charge]
    exact hr.pitch
  q_band {a} len hc hz := by
    have hr := h.shelf.rings a len hc (fun hc => hz (h.clear_zero hc))
    dsimp only [Label.q]
    rw [lab_charge]
    refine ⟨hr.band, fun ht => hr.high ?_⟩
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (s:=a) (by
      intro he
      rw [he,Ink.word_zero,Book.charge,Word.zero_dot] at hz
      exact hz rfl)
    exact (h.only i.2).symm.trans (ht i hi)

theorem valid (gap : (m.album f).Nonres s) : (m.album f).Valid s :=
  ⟨⟨h.static.structural_album _, h.geography, h.balance, gap⟩,
    h.static.priced_album _⟩

theorem reeds_lifts : Lifts (m.reeds s f) :=
  (h.shelf.bench.lifts.fst.sub ((LiftsOn.const _).mul h.lifts.snd)).pair h.shelf.bench.lifts.snd

theorem key_approx (i) :
    Price (s.fy 0.20) ((f i).2 - s.baseKey (m.pipe (m.chart s f) i)) :=
  h.tuned i

variable [PlaneTheory] (hs : s.Valid)
include hs

theorem key_price (i) : Price (-3*s.pitchR) (f i).2 := by
  dprice s.weight_pos [h.key_approx i, h.shelf.key_price hs.frame.plane.bounds i]

theorem reeds_close (i) : Price (s.fy 0.4) (m.reeds s f i - m.chart s f i) := by
  apply price_prod_iff.mpr
  constructor
  · change Price _ ((m.chart s f i).b - s.α * s.ct / s.τ * (f i).2 - (m.chart s f i).b)
    rw [sub_right_comm, sub_self, zero_sub, div_eq_mul_inv]
    have a : Price (-s.fy s.geom) s.ct := hs.frame.drift.ct_price
    have b : Price (-s.fy s.geom) s.τ⁻¹ := hs.frame.drift.τ_inv_price
    dprice s.weight_pos [h.key_price hs i, α_price s, a,b]
  · change Price _ ((m.chart s f i).q - (m.chart s f i).q)
    rw [sub_self]
    exact Price.zero

theorem reeds_near : m.Nearby s (m.reeds s f) (m.chart s f) := by
  intro i
  dprice s.weight_pos [h.reeds_close hs i]

end Finish

/-! ## Preservation of the pair pole -/

theorem Bench.gap_eq (h : m.Bench s x) (i) :
    (m.pair x i).Gap s = m.poleGap s x i := by
  rw [poleGap, Coord.offset_eq (h.leg _).ne (h.leg _).ne (h.pair i).low.ne_zero]
  change _ + s.c * (x i).q * (x (m.bond i)).q /
    ((x (m.bond i)).q - (x i).q) * ((x (m.bond i)).pitch - (x i).pitch)^2 = _
  karith

theorem Bench.gap_spec (h : m.Bench s x) (g : m.Fastened s x)
    (i) (hi : m.first i = true) :
    ExactPrice (s.pole (m.weight i)) ((m.pair x i).Gap s) ∧
      0 < (m.pair x i).Gap s := by
  rw [h.gap_eq]
  have p : ExactPrice (s.pole (m.weight i)) (m.setpoint s i) := ExactPrice.mon _
  have e := (g i hi).high (show s.pole (m.weight i) < _ by
    unfold Params.pole; split <;> eprice [s.weight_pos])
  exact ⟨by simpa [add_comm] using p.add e, pos_near (mon_pos _) p.low e⟩

theorem Shelf.order_iff (h : m.Shelf s x) (i) :
    (x i).q < (x (m.bond i)).q ↔ m.first i = true := by
  refine ⟨fun a => ?_, h.order i⟩
  by_contra hf
  apply a.not_gt
  simpa only [h.static.usable.inv i] using h.order (m.bond i) (by
    rw [h.static.second]; simpa using hf)

structure Window (m : Shop) (s : Stage) (t : ℝ) (x : m.Chart) : Prop where
  shelf : m.Shelf s x
  fastened : m.Fastened s x
  valid (i) : m.first i = true → (m.pair x i).Valid s t (s.pole (m.weight i))

namespace Seed

variable [PlaneTheory] (h : m.Seed s t x) (hs : s.Valid) (ht : 0 < t)

include h hs ht in
theorem window (ly : Lifts y) (e : m.Nearby s y x) (g : m.Fastened s y) :
    m.Window s t y := by
  have sy := h.shelf_near hs ly e
  refine ⟨sy, g, ?_⟩
  intro i hi
  exact Gem.move (h.pair i hi) (half_lt_self ht) rfl rfl (e i).snd (e _).snd
    (sy.bench.gap_spec g i hi).1

variable (hl : m.Ledger s x y) (hj : m.Job s y f)
include h hs hl

include ht in
theorem window_ledger : m.Window s t y :=
  h.window hs ht hl.lifts hl.near hl.fastened

include hj

theorem reeds_step (i) : Price (s.fy 0.06) (m.reeds s f i - y i) :=
  Price.sub_trans (by dprice s.weight_pos [(h.finish hs hl hj).reeds_close hs i]) (hj.near i)

theorem reeds_near : m.Nearby s (m.reeds s f) x :=
  ((h.finish hs hl hj).reeds_near hs).trans (hj.nearby.trans hl.near)

theorem job_fastened : m.Fastened s (m.chart s f) :=
  hl.fastened.move hs.frame.plane.bounds.c.price (h.current hs hl).bench
    (h.finish hs hl hj).shelf.bench (fun i => by dprice s.weight_pos [hj.near i])

include ht

theorem window_reeds : m.Window s t (m.reeds s f) := by
  have a := (h.finish hs hl hj).reeds_lifts
  have b := h.reeds_near hs hl hj
  refine h.window hs ht a b ?_
  exact hl.fastened.move hs.frame.plane.bounds.c.price (h.current hs hl).bench
    (h.shelf_near hs a b).bench (fun i => by dprice s.weight_pos [h.reeds_step hs hl hj i])

set_option backward.isDefEq.respectTransparency.types false in
theorem retail : Retail (m.album f).toBook s t where
  fresh := (h.finish hs hl hj).fresh
  ne i := (sub_ne_zero.mp ((h.finish hs hl hj).shelf.bench.pair i).low.ne_zero).symm
  pair i hi := by
    have w := h.window_reeds hs ht hl hj
    have first := (w.shelf.order_iff i).mp hi
    exact ⟨w.valid i first, (w.shelf.bench.gap_spec w.fastened i first).2⟩
  discrepancy i hi := by
    have w := h.window_reeds hs ht hl hj
    have first := (w.shelf.order_iff i).mp hi
    change Price _ ((m.pair (m.reeds s f) i).Gap s - m.setpoint s i)
    rw [w.shelf.bench.gap_eq]
    exact w.fastened i first

end Seed

/-! ## Matching the bias -/

open Det

/-!
It's not enough to predict the pole mass just by looking at
the initial seed. Compute the bias target *at the chart
just before lifting*. Both the coordinate displacement and
the change of gap in this last step are tiny on the scale
of the pole, so this computes the final target very accurately.
-/

private def head (m : Shop) (i : m.Wave) :=
  if m.first i then i else m.bond i

private def aim (m : Shop) (s : Stage) (x : m.Chart) (i : m.Wave) : K :=
  -((m.pair x (m.head i)).m₀ s * m.power (m.bond i))

private theorem Static.first_head (h : m.Static s) (i) : m.first (m.head i) = true := by
  unfold head
  cases e : m.first i <;> simp [h.second, e]

theorem pole_range (s : Stage) (w : Weight) : Bond.Range s (s.pole w) := by
  unfold Bond.Range Params.pole
  split <;> constructor <;> eprice [s.weight_pos]

private theorem pole_small (s : Stage) (w : Weight) : s.pole w ≤ s.fy 0.001 := by
  unfold Params.pole
  split <;> eprice [s.weight_pos]

private theorem Static.power_price (h : m.Static s) (i) :
    Price (2 * (s.amplitude (m.weight i) - s.ny 10)) (m.power (m.bond i)) := by
  rw [← h.structural.weight_bond i]
  apply Price.pow
  by_cases e : m.weight (m.bond i) = .tanPort
  · rw [e]; exact h.priced.port_price _ e
  · exact (h.priced.amp_price _ e).price.mono
      (sub_le_self _ (by eprice [s.weight_pos]))

namespace Window

variable [BondTheory] (h : m.Window s t x) (hs : s.Valid) (ht : Bond.TrueScale s t)
include h hs ht

private theorem aim_lifts : Lifts (m.aim s x) := by
  have hh := h.shelf.static
  have head : Lifts m.head := by
    apply (hh.first_lifts.eq (.const true)).split
    · exact LiftsOn.id.congr (fun _ h => by rw [Shop.head, ite_eq_left h.2])
    · exact (hh.structural.lifts_bond.mono (Set.subset_univ _)).congr
        (fun _ h => by rw [Shop.head, ite_eq_right h.2])
  have l (w : Weight) : LiftsOn (fun i => (m.pair x (m.head i)).m₀ s)
      {i | s.pole (m.weight (m.head i)) = s.pole w} :=
    (BondTheory.coupons hs ht (pole_range s w)).m₀_lifts.comp
      (h.shelf.pair_lifts.comp (head.mono (Set.subset_univ _)) (Set.mapsTo_univ ..))
      (fun i (hi : _ = _) => by
        change (_ : Bond).Valid _ _ _
        exact hi ▸ h.valid _ (hh.first_head i))
  have k : Lifts (fun i => (m.pair x (m.head i)).m₀ s) := by
    refine ((hh.structural.lifts_weight.comp head (Set.mapsTo_univ ..)).eq
      (.const .tanNode)).split ?_ ?_
    · exact (l .tanNode).mono (fun i h => congrArg _ h.2)
    · refine (l .resHi).mono ?_
      rintro i ⟨-,hi⟩
      simp [Params.pole, hi]
  exact (k.mul ((hh.priced.lifts_amp.pow 2).comp hh.structural.lifts_bond
    (Set.mapsTo_univ ..))).neg

private theorem aim_price (i) : Price (s.fy 1) (m.aim s x i) := by
  have a := h.valid _ (h.shelf.static.first_head i)
  have p := ((BondTheory.coupons hs ht (pole_range s _)).m₀_price _ a).1
  have q := h.shelf.static.power_price i
  apply ((p.mul q).neg).mono
  refine le_trans ?_ (add_le_add_left
    (sub_le_sub_right (neg_le_neg (pole_small s _)) _) _)
  cases m.weight i <;> simp only [Params.amplitude] <;>
    exact (ExactPrice.mon _).price_iff.mp (by dprice s.weight_pos [])

variable [PlaneTheory]

private theorem compare (hy : m.Window s t y)
    (e : ∀ i, Price (s.fy 0.06) (x i - y i))
    (i) (hi : m.first i = true) :
    Price (s.fy 0.04) ((m.pair x i).m₀ s - (m.pair y i).m₀ s) := by
  refine ((BondTheory.coupons hs ht (pole_range s _)).m₀_lip
    _ _ (s.fy 0.05) (h.valid i hi) (hy.valid i hi) rfl rfl ?_ ?_ ?_ ?_).mono ?_
  · have k (j) := (h.shelf.bench.leg j).pitch_lip (hy.shelf.bench.leg j) (e j)
    have l : 0 < (m.pair x i).shift ↔ 0 < (m.pair y i).shift :=
      pos_iff_near (hy.shelf.shift_low i)
        (show High _ (((x (m.bond i)).pitch - (x i).pitch) - _) by
          change High _ (_ - ((y (m.bond i)).pitch - (y i).pitch))
          dprice s.weight_pos [k (m.bond i), k i])
    simp only [Bond.sign, l]
  · exact (e i).snd.mono (by eprice [s.weight_pos])
  · exact (e (m.bond i)).snd.mono (by eprice [s.weight_pos])
  · rw [h.shelf.bench.gap_eq, hy.shelf.bench.gap_eq, poleGap, poleGap,
      add_sub_add_left_eq_sub, ← mul_sub]
    have k := (h.shelf.bench.pair i).offset_lip (hy.shelf.bench.pair i) (e i) (e _)
    unfold Params.pole
    have c : Price 0 s.c := hs.frame.plane.bounds.c.price
    split <;> dprice s.weight_pos [k,c]
  · unfold Params.pole
    split <;> eprice [s.weight_pos]

private theorem aim_compare (hy : m.Window s t y)
    (e : ∀ i, Price (s.fy 0.06) (x i - y i)) (i) :
    Price (s.fy 0.03 + 2*s.amplitude (m.weight i)) (m.aim s x i - m.aim s y i) := by
  unfold aim
  rw [← neg_sub', ← sub_mul]
  have p := h.compare hs ht hy e _ (h.shelf.static.first_head i)
  have k := p.mul (h.shelf.static.power_price i)
  exact k.neg.mono (by eprice [s.weight_pos])

end Window

private theorem accuracy_bound (m : Shop) (s : Stage) (i : m.Wave) :
    s.fy 0.03 + 2*s.amplitude (m.weight i) ≤ m.accuracy s i := by
  unfold accuracy
  cases m.weight i <;> simp only [Params.amplitude, reduceCtorEq, ↓reduceIte] <;>
    exact (ExactPrice.mon _).price_iff.mp (by dprice s.weight_pos [])

set_option backward.isDefEq.respectTransparency.types false in
private theorem pay [BondTheory] [PlaneTheory]
    (hs : s.Valid) (ht : Bond.TrueScale s t) {G : Rest}
    (wy : m.Window s t y) (wr : m.Window s t (m.reeds s f))
    (e : ∀ i, Price (s.fy 0.06) (m.reeds s f i - y i)) (hh : m.Hits s G f (m.aim s y)) :
    AtBirth (m.album f) s G := by
  intro i hi
  have fi := (wr.shelf.order_iff i).mp hi
  intro z j hj
  have hj' : m.head j = i := by
    rcases hj with rfl | rfl
    · simp only [head, ite_eq_left fi]
    · change m.head (m.bond i) = i
      have c := wr.shelf.static
      simp [head, c.second, fi, c.usable.inv i]
  have p := ((hh j).mono (accuracy_bound m s j)).sub_trans
    (wr.aim_compare hs ht wy e j).sub_symm
  unfold aim at p
  rw [hj', sub_neg_eq_add] at p
  exact p

end Shop

/-! ## Engine -/

omit [Zoom] in
theorem makeEngine [GapTheory] [BiasTheory] [PlaneTheory] [Det.BondTheory] :
    EngineTheory where
  win {_ s m t G x} hs ht ht' hG h := by
    obtain ⟨y,hl,hgap⟩ := GapTheory.perturb hs ht h
    have w := h.window_ledger hs ht hl
    obtain ⟨f,hj,hh⟩ := BiasTheory.tune _ hs ht hG h hl
      (w.aim_lifts hs ht') (w.aim_price hs ht')
    obtain ⟨gap,wheel⟩ := hgap f hj
    have k := h.finish hs hl hj
    exact ⟨f, hj.meets, hj.nearby.trans hl.near, h.reeds_near hs hl hj, k.shelf.order,
      k.only, k.valid gap, wheel, h.retail hs ht hl hj,
      Shop.pay hs ht' w (h.window_reeds hs ht hl hj) (h.reeds_step hs hl hj) hh⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Fab.makeEngine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab
