module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver.FillVintagePewter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.View
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Plain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# The calibration channel on a private disk

First the geometry of a smearing correction and the kinds of
probe tests we use there. Then the portfolios (`Sheet`)
we'll work with — layer selection, pricing and recovery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay ZoomCalc.ZMove ZoomCalc.ZMove.Side KArith

/-!
## Smearing setup

Use radial smearing (`D.Campaign.Smear`) to pre-compensate
after adding the annular occupants in a private disk's first year.
We need to keep the high accuracy from the interior (the side of
larger depth, where the new occupants don't reach) as well as solving
to the appropriate tier prices all the way out to a shallow lip region.
See ADS `dann`, “Precompensation”.

Here is the low geometry for that step. The effective-field responses
don't just operate on the smearing channel: its edits have to be valid
on a larger collar, on which we can play the full annular activation
and measure its effective field. The crossover back to the interior
also uses special structures there that survived the wall taper.
This is why we have both

* the level window and its moving widths for short radial evolution,
* the shore probes (including the deep overlap).

The channel occupies the shallow part of the shore. We deliberately
leave several buffers even with respect to standard-part inequalities.
-/

section

open ZoomCalc Glide D D.Campaign
open D.Campaign.Smear (Bed Window Sweep)

variable [Request] [Design] [Forecast] [Block] [Zoom]

open Disk
open Disk.Silver (brass brass_pos pewter Z zVal)

structure Channel extends Silver where
  weight : toSilver.Weight

namespace Channel

variable (r : Channel)

/-- Run the short evolution between a lip scale and twice the H
diameter. `mx` and `my` agree on this range with the widths used
by shore probes. -/
def pool : Window where
  b := r.ann
  l := 2e6 * r.dial.a
  u := 2 * r.dial.Hdiam
  dl := 10 * r.y.x
  du := r.fee
  fee := brass
  width := 20 * r.y.x
  mv := 0
  mt d := 0.55 * d
  my d := 0.55 * d
  mx d := 1.04 * d

def trip : Sweep r.pool where
  shifts _ _ := True
  l' := 3e6 * r.dial.a
  t := 1.85 * r.dial.Hdiam
  t' := 1.90 * r.dial.Hdiam
  p := r.y.f * r.y.menu.v 234.4
  q := 56.35 * r.y.p 3

/-! ### Price budgets -/

theorem entry_fee : r.pool.du < r.pool.dl := r.weight.fee_a
theorem fee_x : 1e9 * brass < r.y.x := by
  karith [r.weight.brass_fee, r.weight.fee_a]

theorem range_spacing {d : ℝ} (hd : d ∈ r.pool.range) :
    1e10 * brass ≤ d ∧ d ≤ 10 * r.y.x :=
  ⟨r.weight.brass_fee.trans hd.1, hd.2⟩

theorem width_lower : r.pool.width ≤ r.toSilver.width := by
  change 20 * _ ≤ r.y.x * _
  xpay r.y.pos []

theorem price_l : ExactPrice r.pool.dl r.pool.l := by
  change ExactPrice (10 * _) (2e6 * _)
  zprice [r.weight.a_exact]

theorem price_u : ExactPrice r.pool.du r.pool.u := by
  change ExactPrice r.fee (2 * _)
  zprice [r.weight.fee_exact]

theorem ten_l : (0 : K) < r.pool.l ∧ 10 * r.pool.l < r.dial.Hdiam := by
  refine ⟨mul_pos (by norm_num) r.weight.a_pos, ?_⟩
  have q : Price r.pool.dl (10 * r.pool.l) := by zprice [r.price_l]
  exact lt_of_le_of_lt (le_abs_self _) <| by
    simpa only [abs_of_pos r.weight.fee_pos] using
      (q.high r.entry_fee).abs_lt r.weight.fee_exact.low

theorem good : r.pool.Good where
  fee_pos := brass_pos
  regular := r.weight.regular.mono (by change pewter ≤ brass / 10000; price [])
  pos := r.ten_l.1
  order := by
    change r.pool.l ≤ 2 * r.dial.Hdiam
    karith [r.ten_l.1, r.ten_l.2]
  price_l := r.price_l
  price_u := r.price_u
  mv := mul_nonneg (by norm_num) r.y.pos.le
  mono_t := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by norm_num)
  mono_x := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by norm_num)
  mono_y := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h (by norm_num)
  chain d hd := by
    obtain ⟨a, b⟩ := r.range_spacing hd
    dsimp only [pool]
    exact ⟨by karith [a, brass_pos], le_rfl, by karith [a, brass_pos],
      by karith [a, brass_pos], by karith [a, b, brass_pos]⟩

omit [Request] [Design] [Forecast] [Block] in
theorem enlarge {x y : K} (h : Fuzzy x y) (hy : 0 ≤ y) : x ≤ 1.001 * y := by
  have e : K.real 1.001 = 1.001 := by norm_num [map_ofNat]
  rw [← e]
  exact h.coeff hy (by norm_num)

theorem trip_order :
    ¬Fuzzy r.trip.l' r.pool.l ∧ ¬Fuzzy r.trip.t r.trip.l' ∧
      ¬Fuzzy r.trip.t' r.trip.t ∧ ¬Fuzzy r.pool.u r.trip.t' := by
  have ha := r.weight.a_pos
  have hd := r.weight.fee_pos
  have gap : 10 * (2e6 * r.dial.a) < r.dial.Hdiam := r.ten_l.2
  dsimp only [trip, pool]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals karith [enlarge h (by positivity), gap, ha]

theorem trip_budget : 4 * r.pool.width ≤ r.trip.p := by
  change 4 * (20 * r.y.x) ≤ r.y.f * _
  xpay r.y.pos []

/-! ### Shore and pocket comparisons -/

theorem small : 1000 * r.dial.Hdiam < Z := by
  have : Price r.fee (1000 * r.dial.Hdiam) := by zprice [r.weight.fee_exact]
  have q : zVal < 1e10 * brass := by price []
  exact lt_of_le_of_lt (le_abs_self _) <| by
    simpa only [abs_of_pos (mon_pos _)] using
      (this.high (q.trans_le r.weight.brass_fee)).abs_lt (ExactPrice.mon zVal).low

variable {X : K4}

theorem shore (h : X ∈ r.pool.zone) : r.toSilver.shore (r.ann.level X) := by
  obtain ⟨h₁, h₂⟩ := h
  have ha := r.weight.a_pos
  constructor
  · intro t ht
    apply le_of_lt
    have e : K.real 2e6 = 2e6 := by norm_num [map_ofNat]
    have h₁ : Fuzzy (K.real 2e6 * r.dial.a) (r.ann.level X) := e.symm ▸ h₁
    exact h₁.coeff_lt ha (ht.trans (by norm_num))
  · intro t ht
    have hz := mon_pos zVal
    have ht' : (3 : K) ≤ K.real t := by
      simpa only [map_ofNat] using K.real_strictMono.monotone ht.le
    have h₂ : r.ann.level X ≤ 2 * (2 * r.dial.Hdiam) :=
      h₂.two_mul (by exact mul_nonneg (by norm_num) r.weight.fee_pos.le)
    karith [r.small, mul_le_mul_of_nonneg_right ht' hz.le, h₂, hz]

theorem deep (h : Silver.deep (r.ann.level X)) : X ∉ r.pool.zone := by
  obtain ⟨a, ha, g⟩ := h
  intro hz
  have e : K.real 0.3 = 0.3 := by norm_num [map_ofNat]
  have ha' : (0.3 : K) < K.real a := e ▸ K.real_strictMono ha
  have h₂ : r.ann.level X ≤ 2 * (2 * r.dial.Hdiam) :=
    hz.2.two_mul (mul_nonneg (by norm_num) r.weight.fee_pos.le)
  karith [mul_lt_mul_of_pos_right ha' (mon_pos zVal), g, h₂, r.small, mon_pos zVal]

theorem shape_outside {u : K → K4} (hu : r.toSilver.Shape u)
    (h : r.ann.pocketChart (u 0) ∉ r.pool.zone) {t : K} (ht : t ∈ delta) :
    r.ann.pocketChart (u t) ∉ r.pool.zone := by
  have c := (hu.rx ht).mono (r.weight.price_xWidth hu.shore).le
  have e := (r.weight.exact hu.shore).low
  have g₁ : Fuzzy (u t 2) (u 0 2) := (Fuzzy.refl _).perturb e c
  have g₂ : Fuzzy (u 0 2) (u t 2) := (Fuzzy.refl _).perturb_right e c
  intro hp
  rw [← r.weight.level_at hu ht, ← r.weight.level_at hu zero_mem_delta] at g₁ g₂
  exact h ⟨hp.1.trans g₁, g₂.trans hp.2⟩

variable {p : K4} {d : ℝ}

theorem range (h : X ∈ r.pool.zone) (hd : ExactPrice d (r.ann.level X)) :
    d ∈ r.pool.range :=
  ⟨(h.2.price (h.1.pos r.ten_l.1).le r.price_u.price).le hd.low,
    hd.price.le (h.1.low r.ten_l.1.le r.price_l.low)⟩

theorem widths (h : X ∈ r.pool.zone) (hd : ExactPrice d (r.ann.level X)) :
    r.xWidth (r.ann.level X) = r.pool.mx d ∧
    r.yWidth (r.ann.level X) = r.pool.my d := by
  have e := r.weight.exact (r.shore h)
  have q : r.fee ≤ d := (r.range h hd).1
  unfold Silver.xWidth Silver.yWidth Silver.d
  rw [e.uniq hd, max_eq_left (by karith [q, r.weight.fee_val_pos]), max_eq_right q]
  exact ⟨rfl, rfl⟩

/-! ### Pocket lengths

Convert the cylinder probes and moving width tests in both directions.
Time in the cylinder probes is free and longitude is measured at absolute
scale; when going from smearing window to probe we use axial symmetry.
-/

theorem box_shape {u : K → K4} (hu : Arc u)
    (hp : p ∈ r.ann.pocketBand) (hz : r.ann.pocketChart p ∈ r.pool.zone)
    (hd : ExactPrice d (p 2))
    (he : ∀ t ∈ delta, u t ∈ box (r.pool.widths d) p) :
    r.toSilver.Shape u := by
  have l := Door.level_chart r.weight.regular hp
  have d' := l.symm ▸ hd
  have budgets := r.good.chain _ (r.range hz d')
  obtain ⟨mx, my⟩ := r.widths hz d'
  rw [l] at mx my
  refine r.weight.shape (l ▸ r.shore hz) hu
    (fun t ht => mx.symm ▸ he t ht 2) (fun t ht => my.symm ▸ he t ht 3) ?_
  intro t ht
  rw [Spine.pocketUnit, div_eq_mul_inv]
  apply ((r.weight.regular.len.val.mul r.weight.regular.a.inv).mul_high (he t ht 1)).mono
  have g : 10 * brass ≤ r.pool.widths d 1 := budgets.1
  karith [g, show pewter ≤ brass by price [], brass_pos]

def Rolls (f : K4 → KMat 4 4) : Prop :=
  ∀ u : K → K4, r.toSilver.Shape u → Arc fun t => f (r.ann.pocketChart (u t))

theorem wx {f : K4 → KMat 4 4} (h : r.Rolls f) :
    r.pool.HasWx (fun _ => f) := by
  intro v p hp hz d hd a ha g
  apply h
  exact r.box_shape ha.snd hp hz hd fun _ ht => (g ht).2

theorem root [AxK.Theory] {h : Bed} (f : r.trip.Fix h) (v : K) : h v = h 0 := by
  ext x : 1
  have e := f.deck.period 0 x (Set.mem_univ x) v 0 trivial
  rwa [zero_add, AxK.shiftT_zero] at e

theorem support {h : Bed} (f : r.trip.Fix h) (v : K)
    (hz : X ∉ r.pool.zone) : h v X = 0 := by
  by_contra hn
  obtain ⟨hl, hu⟩ := f.support _ _ hn
  have ht : r.trip.t' ≤ r.pool.u := le_of_not_ge (r.trip_order.2.2.2 ∘ Fuzzy.of_le)
  exact hz ⟨Fuzzy.of_le (le_of_not_ge (hl ∘ Fuzzy.of_le)),
    Fuzzy.of_le ((le_of_not_ge (hu ∘ Fuzzy.of_le)).trans ht)⟩

open scoped Matrix

/-- Pull a smear edit around in clock and longitude, keeping depth
and meridian angle fixed. -/
theorem reset {h : Bed} (f : r.trip.Fix h) {p q : K4} (hq : q ∈ r.ann.pocketBand)
    (hx : p 2 = q 2) (hy : p 3 = q 3) :
    let B := AxK.rotM ((r.ann.pocketUnit * (p 1 - q 1)) / 3)
    h 0 (r.ann.pocketChart p) = B * h 0 (r.ann.pocketChart q) * Bᵀ := by
  let t := (p 0 - q 0) * r.ann.pocketUnit * r.ann.red
  let z := (r.ann.pocketUnit * (p 1 - q 1)) / 3
  have e : r.ann.pocket p = slide t z (r.ann.pocket q) := by
    ext i
    fin_cases i <;> simp [Ann.pocket, slide, t, z, hx, hy] <;> ring
  change r.ann.pocket q ∈ r.ann.band at hq
  simp only [Ann.pocketChart, Function.comp_apply, e, r.weight.regular.chart_slide hq]
  refine Eq.trans ?_ (f.deck.axial 0 _ (Set.mem_univ _) _)
  simpa only [zero_add] using f.deck.period 0 _ (Set.mem_univ (AxK.rot z _)) 0 t trivial

/-- Cylinder probes test only widths in depth, angle and absolute
longitude. The chart can move arbitrarily far in clock. -/
theorem rolls_fix [AxK.Theory] {h : Bed} (f : r.trip.Fix h) : r.Rolls (h 0) := by
  intro u hu
  by_cases hz : r.ann.pocketChart (u 0) ∈ r.pool.zone
  swap
  · exact (Arc.const 0).congr fun _ ht => (r.support f 0 (r.shape_outside hu hz ht)).symm
  let d := Silver.price (u 0 2)
  have hd : ExactPrice d (u 0 2) := r.weight.exact hu.shore
  have hb := r.weight.band_at hu zero_mem_delta
  have l := Door.level_chart r.weight.regular hb
  obtain ⟨mx, my⟩ := r.widths hz (l.symm ▸ hd)
  rw [l] at mx my
  let v (t) : K4 := ![u 0 0, u 0 1, u t 2, u t 3]
  have hv : Arc v := by
    unfold v
    zmove [hu.arc]
  have hbox (t) (ht : t ∈ delta) : v t ∈ box (r.pool.widths d) (u 0) := by
    intro i
    fin_cases i
    · change High _ (u 0 0 - u 0 0); rw [sub_self]; exact High.zero
    · change High _ (u 0 1 - u 0 1); rw [sub_self]; exact High.zero
    · exact (hu.rx ht).mono mx.ge
    · exact (hu.ry ht).mono my.ge
  have hold : Arc (fun t => h 0 (r.ann.pocketChart (v t))) :=
    f.wx _ _ hb hz _ hd (g := fun t => (0, v t)) (by zmove [hv])
      (fun t ht => ⟨mem_disc_self, hbox t ht⟩)
  let b t := AxK.rotM (r.ann.pocketUnit * (u t 1 - u 0 1) / 3)
  have hb : Arc b := by
    apply AxK.hol_rotM 0
    · zmove [hu.arc]
    intro t ht
    change High 0 (_ / 3 - 0)
    rw [sub_zero, div_eq_mul_inv]
    rw [← add_zero (0 : ℝ)]
    exact (hu.z ht).mul_price (by zprice [])
  have ht : Arc fun t => (b t)ᵀ := by zmove [hb]
  refine ((hb.mul hold).mul ht).congr fun t ht => Eq.symm ?_
  have hv : v t ∈ r.ann.pocketBand := r.weight.band_at hu ht
  exact r.reset f (p := u t) (q := v t) hv rfl rfl

open Silo.Tabs

theorem cue_fix [AxK.Theory] {h : Bed} (f : r.trip.Fix h)
    (P : Weather (Fin 3)) (hP : P.Valid) (i j : Fin 4) :
    Cue (r.toSilver.PShore P) (fun x => (h 0 x.2 i j : KC)) where
  lifts := by zmove [f.width.lifts]; zside
  passes := by
    simp only [Scale.blue, KC.ofK_re, KC.ofK_im]
    rintro a (⟨ha, deep⟩ | ⟨u, a, hu, rfl⟩)
    · constructor
      · exact (hP _ ha).congr ((hP _ ha).const 0) fun t ht => by
          rw [r.support f _ (r.deep (deep t ht))]; rfl
      exact (hP _ ha).const 0
    · refine ⟨?_, Arc.const (0 : K)⟩
      change Arc fun t => h 0 (r.ann.pocketChart (u t)) i j
      zmove [r.rolls_fix f u hu]

/-! ### Short sweep

The effective field has the Einstein premium for pricing *edits*,
not necessarily for evaluating the residual at the starting metric.
Instead, we check start price by comparing with a less populated
portfolio (still without annular activation).

For recovery of the full field nothing has to be planned in advance
about price levels on different depth sectors; we only need a top-of-
window receipt.
-/

abbrev Fabric := K4 → KMat 4 4

def edit (g : Fabric) (h : Bed) : Fabric := g + h 0

def cash (Λ : K) (g : Fabric) : Fabric := EE.Spot.density Λ (EE.Spot.vol g) g

theorem edited [AxK.Theory] {g : Fabric} {h : Bed}
    (hf : r.trip.Fix h) : (fun _ : K => g) + h = fun _ => edit g h := by
  funext v
  change g + h v = _
  rw [r.root hf]
  rfl

theorem fix_zero : r.trip.Fix 0 where
  wx _ _ _ _ _ _ _ _ _ := Arc.const _
  symm _ _ := Matrix.isSymm_zero
  deck := ⟨fun _ _ _ _ _ _ => rfl, by intro v x _ z; simp⟩
  width := ⟨LiftsOn.const _, fun _ _ _ _ => Arc.const _⟩
  price _ _ := Price.zero
  support _ _ h := (h rfl).elim

structure Flag (f : Fabric) : Prop where
  rolls : r.Rolls f
  lifts : Lifts f
  symm (x) : (f x).IsSymm

structure Dressed (f : Fabric) : Prop extends r.Flag f where
  deck : Smear.Deck r.trip.shifts r.pool.zone (fun _ => f)

/-- Passage through the upper taper on the way to full population.
Above `a` nothing has changed. -/
def Clear (h : Bed) (a : K) : Prop :=
  ¬Fuzzy a r.trip.t ∧ Fuzzy a r.trip.t' ∧
    ∀ x, Fuzzy a (r.ann.level x) → h 0 x = 0

theorem clear {h : Bed} (hf : r.trip.Fix h) : r.Clear h r.trip.t' :=
  ⟨r.trip_order.2.2.1, .refl _, fun _ hx => by
    by_contra hn
    exact (hf.support _ _ hn).2 hx⟩

structure Launch (Λ : K) (g : Fabric) (R : Bed → Fabric) : Prop where
  lam : Price (-r.pool.fee) Λ
  dressed : r.Dressed g
  close {x} : x ∈ r.pool.zone → Price (4 * r.pool.width) (g x - r.ann.gCart x)
  output {h} : r.trip.Fix h → r.Dressed (R h)
  premium {h k} : r.trip.Fix h → r.trip.Fix k → ∀ p, r.trip.p ≤ p →
    (∀ x, Price p (h 0 x - k 0 x)) → ∀ x, x ∈ r.pool.zone →
    Price (min r.trip.q p)
      ((R h x - cash Λ (edit g h) x) - (R k x - cash Λ (edit g k) x))
  start {x} : x ∈ r.pool.zone → Price (r.trip.p + r.pool.fee) (R 0 x)
  fresh {h a} : r.trip.Fix h → r.Clear h a →
    ∀ x, Fuzzy a (r.ann.level x) → Price r.trip.q (R h x)

/-- Slice for flux recovery. -/
def slice (a : K) : Set K4 :=
  {x | Fuzzy a (r.ann.level x)} ∩ {x | Fuzzy (r.ann.level x) r.pool.u}

def Gain (g R : Fabric) (U : Set K4) (q : ℝ) : Prop :=
  ∀ p, p ≤ q → (∀ x ∈ U, Price p (R x)) →
    ∀ x ∈ U, Price (p - r.pool.fee) (EE.Spot.divDen g R x)

/-- If divergence recovery is possible on the slice up to the top
level then we hit the target there. -/
def Arrived (g : Fabric) (R : Bed → Fabric) (h : Bed) : Prop :=
  r.trip.Fix h ∧ ∀ q, q ≤ r.trip.q - r.pool.fee →
    ∀ x, r.trip.l' ≤ r.ann.level x → r.ann.level x ≤ r.pool.u →
      r.Gain (edit g h) (R h) (r.slice (r.ann.level x)) q →
      Price (q - 100000 * r.pool.fee) (R h x)

theorem sector {a : K} (ha : r.pool.l ≤ a) (hu : a ≤ r.pool.u) :
    r.pool.Sector a r.pool.u (r.slice a) where
  order := ⟨ha, hu, le_rfl⟩
  subset _ hx := ⟨hx.1.trans_left ha, hx.2⟩
  aperture := by
    refine ⟨Set.univ, fun _ _ _ _ => Set.subset_univ _, ?_⟩
    intro p hp
    change r.ann.pocketChart p ∈ _ ↔ _
    simp only [slice, Set.mem_inter_iff, Set.mem_ofPred,
      Door.level_chart r.weight.regular hp, Set.mem_univ, and_true]

/-- Width sufficient for economical differentiations and receipts. -/
theorem lower_wide {a : K} (ha : r.pool.l ≤ a)
    {x y : K4} (hx : Fuzzy a (r.ann.level x)) (hy : y ∈ disc r.pool.width x) :
    Fuzzy a (r.ann.level y) := by
  have l := (Fuzzy.of_le ha).low r.ten_l.1.le r.price_l.low
  apply hx.perturb_right l (Door.high_level r.weight.regular ?_)
  apply (mem_disc.mp hy).mono
  change 10 * _ + _ ≤ 20 * _
  karith [r.fee_x, show pewter ≤ 1e9 * brass by price [], r.y.pos]

variable {r} {Λ : K} {g : Fabric} {R : Bed → Fabric} {h : Bed}

theorem slice_wide [SmearTheory] {a : K} (ha : r.pool.l ≤ a)
    {x} (hx : x ∈ r.slice a) : disc r.pool.width x ⊆ r.slice a := by
  have h := SmearTheory.wide r.good (x := x) ⟨hx.1.trans_left ha, hx.2⟩
  exact fun y hy => ⟨r.lower_wide ha hx.1 hy, (h hy).2⟩

theorem Flag.reg (hf : r.Flag g) : r.pool.Reg (fun _ => g) where
  wx := r.wx hf.rolls
  symm _ x _ := hf.symm x
  lifts := by zmove [hf.lifts]; zside

theorem Launch.sound (m : r.Launch Λ g R) : r.pool.Sound (fun _ => g) where
  toReg := m.dressed.toFlag.reg
  close _ _ hx := m.close hx

theorem Flag.edited [AxK.Theory] (hf : r.Flag g) (f : r.trip.Fix h) :
    r.Flag (edit g h) where
  rolls u hu := (hf.rolls u hu).add (r.rolls_fix f u hu)
  symm x := (hf.symm x).add (f.symm _ _)
  lifts := by unfold edit; zmove [hf.lifts, f.width.lifts]; zside

section
variable [AxK.Theory]

theorem Launch.edited (m : r.Launch Λ g R) (f : r.trip.Fix h) :
    r.pool.Sound (fun _ => edit g h) where
  toReg := (m.dressed.toFlag.edited f).reg
  close _ x hx := by
    change Price _ (g x + h 0 x - _)
    rw [add_sub_right_comm]
    exact (m.close hx).add ((f.price _ x).mono r.trip_budget)

theorem Launch.spec (m : r.Launch Λ g R) :
    r.trip.Spec Λ (fun _ => g) (fun h _ => R h) where
  lam := m.lam
  order := r.trip_order
  room := r.trip_budget
  sound := m.sound
  deck := m.dressed.deck
  regular _ f := (m.output f).toFlag.reg
  deck_out _ f := (m.output f).deck
  start _ _ hx := m.start hx
  lip _ _ f f' p hp h _ x hx := by
    rw [r.edited f, r.edited f']
    exact m.premium f f' p hp (h 0) x hx
  untouched _ f a ha hb hu _ x _ hx :=
    m.fresh f (a := a)
      ⟨ha, .of_le (le_of_not_ge (hb ∘ Fuzzy.of_le)), hu 0⟩ x
      (.of_le (le_of_not_ge (hx ∘ Fuzzy.of_le)))

variable [SmearTheory]

theorem Launch.bounded (m : r.Launch Λ g R) (f : r.trip.Fix h) :
    ∃ p, ∀ x ∈ r.pool.zone, Price p (R h x) := by
  -- Add up baseline, premium difference, bare difference.
  let p := min (r.trip.p + r.pool.fee) (min (min r.trip.q r.trip.p)
    (r.trip.p - 10000 * r.pool.width))
  refine ⟨p, fun x hx => ?_⟩
  have c (y) : Price r.trip.p (h 0 y - 0) := by simpa only [sub_zero] using f.price 0 y
  have d : Price p (cash Λ (edit g h) x - cash Λ (edit g 0) x) := by
    refine Price.mono ?_ ((min_le_right _ _).trans (min_le_right _ _))
    refine (SmearTheory.lip_bare (v := 0) r.good (m.edited f) (m.edited r.fix_zero)
      m.lam hx ?_).1
    intro y _
    change Price _ (g y + h 0 y - (g y + 0))
    rw [add_sub_add_left_eq_sub]
    exact c y
  have e := (m.premium f r.fix_zero _ le_rfl c x hx).mono
    (show p ≤ _ from (min_le_right _ _).trans (min_le_left _ _))
  have he : Price p (R h x - R 0 x) := by
    rw [sub_sub_sub_comm] at e
    simpa only [sub_add_cancel] using e.add d
  simpa only [sub_add_cancel] using he.add ((m.start hx).mono (min_le_left _ _))

theorem Launch.arrive (m : r.Launch Λ g R) : ∃ h, r.Arrived g R h := by
  obtain ⟨h, f, tangent⟩ := SmearTheory.smear r.good m.spec
  refine ⟨h, f, fun q hq x hax hu gain => ?_⟩
  obtain ⟨p, hp⟩ := m.bounded f
  have hl : r.pool.l ≤ r.trip.l' := le_of_not_ge (r.trip_order.1 ∘ Fuzzy.of_le)
  have s := r.sector (hl.trans hax) hu
  refine SmearTheory.collect r.good (m.edited f) (m.output f).toFlag.reg s
    (p := p) (fun _ y hy => hp y (s.subset hy)) ?_ ?_ ?_ 0 x ⟨.refl _, .of_le hu⟩
  · exact fun v y hy => (tangent v y (s.subset hy) (hy.1.trans_left hax)).mono hq
  · intro _ y _ hy
    have l : r.trip.t' ≤ r.ann.level y := hy.symm ▸
      le_of_not_ge (r.trip_order.2.2.2 ∘ Fuzzy.of_le)
    exact (m.fresh f (r.clear f) y (.of_le l)).mono
      (hq.trans (sub_le_self _ r.good.fee_pos.le))
  · exact fun t ht hp v => gain t ht.2 (hp v)

end
end Channel

end

/-!
## Portfolio sheets in a calibration channel

At an annular slate (`Channel`) we will have several
successive portfolios. The `Sheet` abstraction sits on top of
`D.Studio`. It records the common features of a *single* such portfolio,
so we can already prove:
* selection of real fields, with divergence-recovery and premium
  estimates;
* qualification of a probe class, and exact lattice symmetries;
* turning these into axial symmetry when we have the shore probes;
* redoing the portfolios when we allow edits from smearing.

### Rolling to exact axisymmetry

Use the lattice periods to collapse fields on the private
calibration corridor to *exact* time independence and axial
symmetry (ADS `tprivate`). The sharp probes allow arbitrary holomorphic
variation of the clock, azimuth variation at absolute width 0.
On a tensor use this after pulling back by rigid motions; on a
Hamiltonian readout we use the phase-space motion as well.
-/

section
open ZoomCalc Ward Rotate Rotate.Iso
open scoped Matrix

variable [Request] [Design] [Block]

def Crowded (m : K) := m ≠ 0 ∧ High 0 m⁻¹

variable {m : K}

theorem Crowded.constant [IntegrationTheory] [FourierTheory]
    {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (h : Crowded m) (f : K → K → A)
    (lifts : Lifts (Function.uncurry f))
    (arc : ∀ ⦃t z : K → K⦄, Arc t → Arc z → (∀ i ∈ delta, High 0 (z i - z 0)) →
      Arc fun i => f (t i) (z i))
    (periods : ∀ t z dt dz, Wraps m dt dz → f (t + dt) (z + dz) = f t z)
    (t z : K) : f t z = f 0 0 := by
  have high := twist_high h.2
  have ne := twist_ne h.1
  have yaw : f t z = f t 0 := by
    refine Lamp.tiny_period high ne ?_ ?_ ?_ _
    · exact lifts.comp ((LiftsOn.const t).pair LiftsOn.id) (fun _ _ => trivial)
    · intro x u hu hb
      exact arc (Arc.const t) hu fun i hi =>
        (mem_disc.mp (hb hi)).sub_trans (mem_disc.mp (hb zero_mem_delta)).sub_symm
    · intro x
      simpa only [add_zero] using periods t x _ _ (wraps_twist h.1)
  let g x := f (x * m) 0
  suffices e : g (t / m) = g 0 from yaw.trans
    (by simpa only [g, zero_mul, div_mul_cancel₀ _ h.1] using e)
  refine Lamp.tiny_period high ne ?_ ?_ ?_ _
  · exact lifts.comp ((LiftsOn.id.mul (.const m)).pair (.const 0)) fun _ _ => trivial
  · intro _ u hu _
    exact arc (hu.mul (.const m)) (.const 0) <| fun _ _ => by rw [sub_self]; exact High.zero
  · intro x
    simp only [g, twist, add_mul, div_mul_cancel₀ _ h.1]
    have hm : Wraps m (2 * K.pi) 0 := by
      apply Wraps.time
      rw [div_self (mul_ne_zero (by norm_num) K.pi_pos.ne')]
      exact .one
    simpa only [add_zero] using periods (x * m) 0 _ _ hm

variable [AxK.Theory]

private theorem lifts_m : Lifts fun b : K × K => (az b.1 b.2).m := by
  simp only [m_az, azMat_eq_rotM]
  zmove [AxK.model_rotM.lifts]; zside

theorem lifts_az (x : K4) : Lifts fun b : K × K => (az b.1 b.2).pos x := by
  simp only [pos, a_az]
  zmove [lifts_m]

variable [Forecast] [IntegrationTheory] [FourierTheory]

namespace Channel

variable {r : Channel} {f : Fabric}

theorem Flag.turn (h : r.Flag f) (hm : Crowded m) (p : Runs m f)
    {x : K4} (hx : r.toSilver.shore (r.ann.level x)) (t z : K) :
    f ((az t z).pos x) = (az t z).m * f x * (az t z).mᵀ := by
  let g t z := (az t z).mᵀ * f ((az t z).pos x) * (az t z).m
  suffices g t z = g 0 0 by
    have e : g 0 0 = f x := by simp [g]
    rw [← e, ← this]
    dsimp only [g]
    rw [← mul_assoc, ← mul_assoc, orth', one_mul, mul_assoc, orth', mul_one]
  refine hm.constant g ?_ ?_ ?_ t z
  · unfold Function.uncurry g
    zmove [lifts_m, lifts_az x, h.lifts]; zside
  · intro t z ht hz hz'
    have a : Arc fun i => (az (t i) (z i)).m := by
      simp only [m_az, azMat_eq_rotM]
      exact (AxK.hol_rotM (z 0)) hz fun _ hi => hz' _ hi
    obtain ⟨u, hu, e⟩ := r.weight.shape_rotate hx ht hz hz'
    simp only [g, pos_az_eq, ← e]
    zmove [a, h.rolls u hu]
  · intro t z dt dz hw
    unfold g
    rw [az_add, m_trans, pos_trans, p _ hw.lattice]
    have e (X : RM) : X * (az dt dz).mᵀ * (az dt dz).m = X := by rw [mul_assoc, orth, mul_one]
    simp only [Matrix.transpose_mul, ← mul_assoc, e]

theorem Flag.dressed (h : r.Flag f) (hm : Crowded m) (p : Runs m f) :
    r.Dressed f where
  toFlag := h
  deck := by
    constructor
    · intro _ x hx _ t _
      simpa [pos_az_shift] using h.turn hm p (r.shore hx) t 0
    · intro _ x hx z
      simpa [pos_az_rot, azMat_eq_rotM] using h.turn hm p (r.shore hx) 0 z

omit [AxK.Theory] [IntegrationTheory] [FourierTheory] in
theorem runs {h} (hf : r.trip.Fix h) : Runs m (h 0) := by
  apply Runs.mk
  · intro t _ x
    simpa only [zero_add] using hf.deck.period 0 x trivial 0 t trivial
  · exact fun z _ x => hf.deck.axial 0 x trivial z

end Channel

omit [Forecast] in
/-- Exact symmetry on the unit band from angular ribbon probes
and the discrete symmetries there. -/
theorem Crowded.rigid (hm : Crowded m) (H : K4 × K4 → K)
    (lifts : LiftsOn H {u | ExactPrice 0 u.2})
    (periods : ∀ i : Iso, Lattice m i → ∀ x p, ExactPrice 0 p →
      H (i.pos x, i.m *ᵥ p) = H (x, p))
    (x p : K4) (rotates : ∀ z, ExactPrice 0 (azMat z *ᵥ p))
    (arc : ∀ ⦃t z : K → K⦄, Arc t → Arc z → (∀ i ∈ delta, High 0 (z i - z 0)) →
      Arc fun i => H ((az (t i) (z i)).pos x, azMat (z i) *ᵥ p))
    (t z : K) : H ((az t z).pos x, azMat z *ᵥ p) = H (x, p) := by
  let f t z := H ((az t z).pos x, (az t z).m *ᵥ p)
  have e : f 0 0 = H (x, p) := by simp [f]
  refine (hm.constant f ?_ arc ?_ t z).trans e
  · unfold f Function.uncurry
    exact lifts.comp ((lifts_az x).pair (lifts_m.mulVec (.const p))) fun _ _ => rotates _
  · intro t z dt dz hw
    unfold f
    rw [az_add, pos_trans, m_trans, ← Matrix.mulVec_mulVec]
    exact periods _ hw.lattice _ _ (rotates _)

end

open ZoomCalc Ward D D.Studio Patch Channel
open Silo.Tabs Disk
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Block]

structure Credit extends Channel where
  Λ : K
  m : K
  crowded : Crowded m
  money : Price 0 Λ

structure Sheet (r : Credit) where
  b : Studio
  v : b.View
  drive : Set b.Stamp
  rich : Set b.Stamp
  j : Year.Rank
  f : Sky → b.Program

namespace Sheet
variable {r : Credit} (s : Sheet r)
variable (g : Mass)

abbrev take (a : Sky) := Site.take s.b g s.f a
abbrev scene := Site.scene s.b g s.f

def R : Mass := Site.real fun a => (s.take g a).F1

def H (a : Sky) (u : K4 × K4) : K := (s.v.H1 (s.take g a) u).re

structure Lit : Prop where
  halo : s.v.Halo r.y s.j s.drive
  flashy : s.v.Flashy r.y 3 s.drive s.rich
  lam : s.b.Λ = r.Λ
  sync (a i) : Lattice r.m i → s.b.Sync a a i ∧ s.v.Sync r.y a a i
  symm (a x) : (g a x).IsSymm
  width : UniformZ r.pool.width (Function.uncurry g)
  runs (a) : Runs r.m (g a)
  paired (a) : s.b.PairedProgram (s.f a) (s.f a)
  fields (n) : UniformZ r.pool.width (fun x : Sky × K4 => s.f x.1 n x.2)
  repeats (a n i) : Lattice r.m i → ∀ x, s.f a n (i.pos x) = s.f a n x
  bid (a) : s.b.Bid r.y 3 s.drive a (complex g a) (s.f a)

def tint (P : Weather (Fin 3)) (f : Strip Unit (Fin 3)) : Prop :=
  Cue P (f ())

structure Marks (P : Weather (Fin 3)) : Prop extends s.Lit g where
  valid : P.Valid
  deck : s.b.Deck (σ := Unit) Prod.snd (fun _ => tint P)
  body (i j) : Cue P (fun x => complex g x.1 x.2 i j)
  holds (n) : Cue P (fun x => s.f x.1 n x.2)

variable {s g}

omit [Forecast] in
theorem runs_iff {m : K} {a} :
    Runs m (g a) ↔ ∀ i, Lattice m i → complex g a = i.pull (complex g a) := by
  apply forall_congr'; intro i
  refine imp_congr_right fun _ => ?_
  rw [Site.pull_iff]
  apply forall_congr'
  intro x
  rw [← (Matrix.map_injective KC.ofK_injective).eq_iff]
  let f := algebraMap K KC
  change _ = (i.m * _ * i.mᵀ).map f ↔ _
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

namespace Lit
variable (h : s.Lit g)
include h

theorem room : r.pool.width ≤ s.b.room := by
  rw [h.halo.room]
  change 20 * _ ≤ _
  xpay r.y.pos []

theorem warm (a) : (s.take g a).Warm r.y := (h.bid a).warm

theorem g0 (a) : (s.take g a).g0 = complex g a := s.b.single_g0 _ _ _ h.halo.cap_pos

theorem tsymm (a) : s.b.Symm (s.take g a).g := h.halo.symm_single fun x => (h.symm _ x).map _

variable [RawTheory]

theorem wide : UniformZ s.b.room (Function.uncurry (complex g)) :=
  (h.width.mono h.room).linear (Algebra.linearMap K KC).mapMatrix

theorem fine (a) : (s.take g a).Fine :=
  h.halo.fine_bid (h.bid a) (h.wide.freeze a) fun i => ((h.fields i).mono h.room).freeze a

theorem response_real (a) :
    complex (s.R g) a = (s.take g a).F1 := by
  have pf : (s.take g a).Pair (s.take g a) := h.halo.pair_single
    (fun _ _ _ => KC.conj_ofK _) (h.paired a)
  have ps := h.halo.pair (h.fine a) (h.fine a) pf
  funext x
  refine Matrix.ext fun i j => KC.ext (KC.ofK_re _) ?_
  refine (KC.ofK_im _).trans ?_
  have e : conj ((s.take g a).F1 x i j) = (s.take g a).F1 x i j :=
    (ps.bare.add (ps.bill h.halo.toSpecs)).eval h.halo.toSpecs _ _ _
  have w := congrArg KC.im e
  rw [KC.conj_im] at w
  karith [w]

theorem response_symm (a x) : (s.R g a x).IsSymm :=
  have p := h.halo.symm (h.fine a) (h.tsymm a)
  ((p.bare.add p.bill).eval x).map _

theorem response_runs (a) : Runs r.m (s.R g a) := by
  rw [runs_iff]
  intro i hi
  rw [h.response_real]
  exact ((h.sync a i hi).1.single (h.fine a) (h.fine a)
    (runs_iff.mp (h.runs a) i hi)
    (fun n x => (h.repeats a n i hi x).symm)).F1

theorem period (a i) (hi : Lattice r.m i) {z} (hz : z ∈ rim r.y) :
    s.H g a z = s.H g a (i.pos z.1, i.m *ᵥ z.2) :=
  have k := h.sync a i hi
  congrArg KC.re ((k.2.single k.1 (h.fine a) (h.fine a) (runs_iff.mp (h.runs a) i hi)
    (fun n x => (h.repeats a n i hi x).symm)).H1 hz)

theorem patch (a x) : Raw.Patch s.b.w (complex g a) x :=
  h.g0 a ▸ h.halo.patch (h.fine a) (h.warm a) (h.tsymm a) x

theorem hol (a x) : HolAt (g a) x :=
  ⟨_, (h.width.freeze a).hol x⟩

theorem det_neg (a x) : (g a x).det < 0 := by
  have e := (h.patch a x).pos
  change 0 < (-((algebraMap K KC).mapMatrix (g a x)).det).re at e
  rw [← RingHom.map_det] at e
  simpa using e

section Surrogates
variable [Logic.Theory]

theorem full (a) : UniformZ s.b.w (s.take g a).F :=
  UniformZ.sum fun _ hd => (h.halo.upright (h.fine a)).eff (MI.mem_cap.mp hd)

theorem surrogate (a) : UniformZ s.b.w (s.take g a).F1 := by
  classical
  rw [h.halo.single_F1 (h.fine a)]
  refine UniformZ.sum fun d hd => ?_
  split
  · exact (h.halo.upright (h.fine a)).eff (MI.mem_cap.mp hd)
  · exact UniformZ.zero

theorem response (a) : UniformZ s.b.w (s.R g a) :=
  (h.surrogate a).linear KC.reₗ.mapMatrix

theorem clip (a) : Price (60 * r.y.p 3) ((s.take g a).F - complex (s.R g) a) := by
  rw [h.response_real]
  exact h.halo.price_drop h.flashy.toFancy (h.fine a) (h.bid a)

end Surrogates

theorem cut (a) {z} (hz : z ∈ rim r.y) :
    Price (60 * r.y.p 3) ((s.v.H (s.take g a) z).re - s.H g a z) := by
  rw [H, ← KC.sub_re]
  exact (h.halo.drop_H h.flashy (h.fine a) (h.bid a) z hz).re

variable [Cal.ZoomTheory] [ArcTheory]
section
omit [ArcTheory] in
private theorem E (a x) :
    Raw.E (KC.ofK r.Λ) (complex g a) x = (cash r.Λ (g a) x).map KC.ofK :=
  Raw.Plain.E_map _ (h.hol _ _) (h.det_neg _ _)

variable [BonusTheory]

theorem credit (a) :
    Price (0.999 * r.y.cheap s.j) (s.R g a - cash r.Λ (g a)) := by
  have p := h.halo.F1_price (h.fine a) (h.warm a)
  rw [h.g0, h.lam] at p
  intro x i j
  have q := (p x i j).re
  simp only [Pi.sub_apply, Matrix.sub_apply, h.E, Matrix.map_apply, KC.sub_re, KC.ofK_re] at q
  exact q

theorem premium {g' : Mass} (h' : s.Lit g') (a) {p}
    (high : Price p (g a - g' a)) :
    Price (min r.y.cap (p + 0.999 * r.y.cheap s.j))
      ((s.R g a - cash r.Λ (g a)) - (s.R g' a - cash r.Λ (g' a))) := by
  have complexly : Price p (complex g a - complex g' a) := by
    rw [← Pi.sub_apply, ← complex_sub]
    exact fun _ => price_complex_at.mpr (high _)
  have w := h.halo.F1_diff (h.fine a) (h.warm a) (h'.fine a) (h'.warm a)
    (step_single complexly fun _ => by rw [sub_self]; exact Price.zero)
  rw [h.g0, h'.g0, h.lam] at w
  intro x i j
  have q := (w x i j).re
  simp only [Pi.sub_apply, Matrix.sub_apply, h.E, h'.E, Matrix.map_apply, KC.sub_re, KC.ofK_re] at q
  exact q
end

variable [Logic.Theory]

theorem recovery {a} {U : Set K4} {q} (window : s.b.Window r.y s.j a (s.f a) U q)
    (budget : q ≤ 60 * r.y.p 3 - 10001 * s.b.w) :
    r.Gain (g a) (s.R g a) U q := by
  intro p hp paid x hx
  have full : Raw.PriceOn U p (s.take g a).F := by
    intro y hy
    have le := hp.trans (budget.trans (sub_le_self _ (mul_nonneg (by norm_num) h.halo.w_pos.le)))
    have e := ((h.clip a y).mono le).add (price_complex_at.mpr (paid y hy))
    simpa only [Pi.sub_apply, sub_add_cancel] using e
  have w := window.recover (s.take g a) rfl rfl (h.fine _) (h.tsymm _) (h.warm _)
  have gpay := (w p full).1 x hx
  have gain : p ≤ p + gain r.y s.j :=
    le_add_of_nonneg_right <| mul_nonneg (by norm_num)
      ((mul_pos (by norm_num) (hot_pos _)).le.trans (hot_cheap _ _))
  rw [h.g0] at gpay
  have pfull := gpay.mono (le_min hp gain)
  have diff := Patch.div_error (h.patch a x) ((h.full a).hol x)
    (h.response_real a ▸ (h.surrogate a).hol x)
    (fun y _ => h.clip a y)
  have ice := (pfull.sub ((diff.mono budget).mono hp)).mono (sub_le_self _ r.good.fee_pos.le)
  rw [sub_sub_cancel] at ice
  intro i
  have e : Raw.div (complex g a) (complex (s.R g) a) x i = KC.ofK _ :=
    (EE.Spot.scalarMap_algebraMap K KC).divDen_map (Cal.niceM_zoom.mpr (h.hol _ _))
      (Cal.niceM_zoom.mpr ⟨_, (h.response a).hol x⟩) i
  exact price_ofK_iff.mp (e ▸ ice i)

end Lit

namespace Marks

variable {P : Weather (Fin 3)}
variable (h : s.Marks g P)
include h

theorem stable : Hull.Stable (tint P) :=
  h.deck.sound.stable s.b.down_domain.zero

variable [RawTheory]

theorem meter (d) : UniformZ s.b.room (fun x : Sky × K4 => (s.take g x.1).g d x.2) ∧
    ∀ i j, tint P (fun _ x => (s.take g x.1).g d x.2 i j) := by
  have venue := h.halo.venue_joint h.deck.mild ()
  have signal (i j) : tint P (fun _ x => s.b.venue x.1 x.2 i j) :=
    h.deck.sound.signal (h.halo.venue_cue _ _)
  unfold take Site.take
  by_cases zd : d = 0
  · simp only [zd, single_head]
    exact ⟨venue, signal⟩
  by_cases bd : d = MI.basis (.inl ())
  · simp only [bd, single_entry]
    exact ⟨h.wide.sub venue, fun i j => h.stable.sub (h.body i j) (signal _ _)⟩
  simp only [single_other _ _ _ _ zd bd]
  exact ⟨UniformZ.zero, fun _ _ => h.stable.zero⟩

theorem script : (s.scene g).Script Prod.snd (fun _ => tint P) where
  fine := {
    head := fun _ => s.b.single_head ..
    g_uniform := fun {d} _ _ => (h.meter d).1
    f_uniform := fun n _ => (h.fields n).mono h.room
    g_bounded := by
      intro d hd
      by_cases z : d = 0
      · subst d
        refine ⟨-s.b.w, fun i => ?_⟩
        show Price _ ((s.b.single _ _ _).g _)
        rw [single_head]
        exact h.halo.venue_price _
      exact ⟨_, fun i => (h.warm i.2).g hd z⟩
    f_bounded := fun n => ⟨_, fun i => (h.bid i.2).f n⟩
  }
  sky _ := rfl
  g {d} _ := (h.meter d).2
  f n := h.holds n

theorem color :
    s.v.Color r.y Prod.snd (tint P) (fun i => s.v.H1 (s.take g i.2)) :=
  h.halo.color_H1 (r := s.scene g) h.deck h.script (fun _ _ _ => id)

theorem cue_response [Logic.Theory] (i j) :
    Cue P (fun x => complex (s.R g) x.1 x.2 i j) := by
  classical
  let f d : Strip Unit (Fin 3) := if s.b.Keep d then
    (fun _ x => (s.take g x.1).eff d x.2 i j) else 0
  have eq : (fun _ : Unit => fun x : Sky × K4 => complex (s.R g) x.1 x.2 i j) =
      ∑ d ∈ MI.cap s.b.cap, f d := by
    funext _ x
    rw [h.response_real, h.halo.single_F1 (h.fine x.1),
      Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    unfold f
    split <;> rfl
  change tint P (fun _ x => complex (s.R g) x.1 x.2 i j)
  rw [eq]
  apply h.stable.sum
  intro d hd
  unfold f
  split
  next k =>
    exact h.halo.toRecordable.eff h.deck h.script (d:=d) ⟨MI.mem_cap.mp hd, k⟩ i j
  exact h.stable.zero

end Marks

/-! ### A shore portfolio -/

variable {P : Weather (Fin 3)}

private theorem rolls (cue : ∀ i j, Cue (r.toSilver.PShore P) (fun x => complex g x.1 x.2 i j))
    (a) : r.Rolls (g a) := by
  intro u hu i j
  have e := (Silver.cue_PShore.mp (cue i j)).2 hu (fun _ => a)
  simp only [complex, Matrix.map_apply] at e
  simpa only [KC.ofK_re] using e.re

theorem Marks.input [RawTheory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
    (h : s.Marks g (r.toSilver.PShore P)) (a) :
    r.Dressed (g a) :=
  (show r.Flag (g a) from ⟨rolls h.body a, (h.width.freeze a).lifts, h.symm a⟩).dressed
    r.crowded (h.runs a)

theorem Marks.output [RawTheory] [Logic.Theory] [IntegrationTheory] [FourierTheory] [AxK.Theory]
    (h : s.Marks g (r.toSilver.PShore P)) (a) :
    r.Dressed (s.R g a) :=
  (show r.Flag (s.R g a) from
    ⟨rolls h.cue_response a, (h.toLit.response a).lifts, h.response_symm a⟩).dressed
      r.crowded (h.response_runs a)

open D.Campaign.Smear (Bed)

/-- Desk edited by a smear. Constant extension over the spectator. -/
def amend (g : Mass) (f : Bed) : Mass := fun a => edit (g a) f

omit [Forecast] in
theorem amend_zero (g : Mass) : amend g 0 = g := by
  funext a
  exact add_zero (g a)

theorem Lit.amended [RawTheory] (h : s.Lit g) {f} (hf : r.trip.Fix f) :
    s.Lit (amend g f) := { h with
  symm a x := (h.symm a x).add (hf.symm _ _)
  width := by
    have base := hf.width.freeze 0
    apply h.width.add
    refine ⟨base.lifts.comp (.snd .id) (fun _ _ => trivial), fun x => ?_⟩
    exact (base.hol x.2).comp (.snd .id) fun _ h => h.snd
  runs a := (h.runs a).add (Channel.runs hf)
  bid a := {
    h.bid a with
    g := by
      apply Price.sub_trans _ (h.bid a).g
      rw [← Pi.sub_apply, ← complex_sub]
      intro x
      apply price_complex_at.mpr
      change Price _ (g a x + f 0 x - g a x)
      rw [add_sub_cancel_left]
      apply (hf.price 0 x).mono
      change _ ≤ r.y.f * _
      xpay r.y.pos []
  }
}

theorem Marks.amended [RawTheory] [AxK.Theory]
    (h : s.Marks g (r.toSilver.PShore P)) (hP : P.Valid) {f} (hf : r.trip.Fix f) :
    s.Marks (amend g f) (r.toSilver.PShore P) where
  toLit := h.toLit.amended hf
  valid := h.valid
  deck := h.deck
  holds := h.holds
  body i j := by
    change Cue _ (fun x => ((g x.1 x.2 i j + f 0 x.2 i j : K) : KC))
    simp only [KC.ofK_add]
    exact h.valid.add (h.body i j) (r.cue_fix hf _ hP i j)

/-! ### Launching a sleeve sheet after rescue payment -/

/-- Certified through the upper overlap when higher on the channel the
smear edit hasn't changed the inputs. This will be shown by crossover
through another portfolio, not by charging against the bare field. -/
def Fresh (s : Sheet r) (g : Mass) : Prop :=
  ∀ {f a}, r.trip.Fix f → r.Clear f a →
    ∀ x, Fuzzy a (r.ann.level x) → Price r.trip.q (s.R (amend g f) 0 x)

/-- Price needed for the launch baseline. -/
theorem start_price (r : Credit) (j : Year.Rank) :
    r.trip.p + r.pool.fee ≤ 0.999 * r.y.cheap j := by
  change r.y.f * _ + Silver.brass ≤ _
  have x : Silver.brass ≤ r.y.x := by karith [r.fee_x, Silver.brass_pos]
  apply (add_le_add le_rfl x).trans
  unfold Year.cheap Year.p
  have e : 1 ≤ ((10 : ℝ) ^ 32)^j.val := one_le_pow₀ (one_le_pow₀ (by norm_num))
  calc
    _ ≤ 0.999 * (r.y.f * r.y.menu.v 234.5 * 1 / 10^14) := by xpay r.y.pos []
    _ ≤ _ := by gcongr; xpay r.y.pos []

theorem start_to_target (r : Credit) : r.trip.p + r.pool.fee ≤ r.trip.q := by
  apply (start_price r 3).trans
  change 0.999 * (r.y.p 3 / 10^14) ≤ 56.35 * _
  have t := ((mul_pos (by norm_num) (hot_pos _)).le.trans (hot_cheap r.y 3)).trans (cheap_p _ _)
  karith [t]

theorem cap (r : Credit) : r.trip.q ≤ r.y.cap := by
  change 56.35 * (_ * (_ ^ 32)^3) ≤ _
  xpay r.y.pos []

abbrev receiver (s : Sheet r) (g : Mass) (f : Bed) : Fabric :=
  s.R (amend g f) 0

variable [ArcTheory] [Cal.ZoomTheory] [RawTheory] [Logic.Theory]

theorem Marks.launch [IntegrationTheory] [FourierTheory] [AxK.Theory] [BonusTheory]
    (h : s.Marks g (r.toSilver.PShore P)) (hP : P.Valid)
    (close : ∀ x ∈ r.pool.zone, Price (4 * r.pool.width) (g 0 x - r.ann.gCart x))
    {a : Sheet r} (ha : a.Lit g)
    (paid : ∀ x ∈ r.pool.zone, Price r.trip.q (a.R g 0 x))
    (fresh : s.Fresh g) :
    r.Launch r.Λ (g 0) (s.receiver g) where
  lam := r.money.mono (neg_nonpos.mpr r.good.fee_pos.le)
  dressed := h.input 0
  close := close _
  output f := (h.amended hP f).output 0
  premium {f k} hf hk p _ high x _ := by
    have w : Price p (amend g f 0 - amend g k 0) := by
      unfold amend edit
      rw [add_sub_add_left_eq_sub]
      exact high
    have cheap := (mul_pos (by norm_num) (hot_pos _)).le.trans (hot_cheap r.y s.j)
    exact ((h.toLit.amended hf).premium (h.toLit.amended hk) 0 w x).mono
      (min_le_min (cap _) (le_add_of_nonneg_right (mul_nonneg (by norm_num) cheap)))
  start {x} hx := by
    rw [receiver, amend_zero]
    have gap : Price (r.trip.p + r.pool.fee) (s.R g 0 x - a.R g 0 x) :=
      ((h.credit 0 x).mono (start_price _ _)).sub_trans
        ((ha.credit 0 x).mono (start_price _ _)).sub_symm
    simpa only [sub_add_cancel] using gap.add ((paid x hx).mono (start_to_target _))
  fresh := fresh

/-- The net price available after channel calibration, at any tier
that can obtain a Ward window at or below the channel top.

No window needed beyond that top. -/
theorem Lit.earn (h : s.Lit g) {f : Bed} (fresh : s.Fresh g)
    (arrived : r.Arrived (g 0) (s.receiver g) f)
    {x} (hx : r.trip.l' ≤ r.ann.level x) (j : Year.Rank) (hj : j ≤ 3)
    (request : r.ann.level x ≤ r.pool.u →
      s.b.Window r.y s.j 0 (s.f 0) (r.slice (r.ann.level x)) (56 * r.y.p j)) :
    55.8 * r.y.p j ≤ r.trip.q ∧ Price (55.8 * r.y.p j) ((s.take (amend g f) 0).F x) := by
  have lo : 1e6 * r.pool.fee ≤ r.y.p j := by
    change 1e6 * Silver.brass ≤ _
    apply le_trans _ ((hot_cheap r.y j).trans (cheap_p _ _))
    exact (show _ ≤ r.y.x by karith [r.fee_x, Silver.brass_pos]).trans (by xpay r.y.pos [])
  have hi : r.y.p j ≤ r.y.p 3 := by
    have k : 0 ≤ r.y.f * r.y.menu.v 234.5 := by xpay r.y.pos []
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hj) k
  have room : 10001 * s.b.w ≤ r.y.p j := by
    rw [h.halo.w]
    apply le_trans _ ((hot_cheap r.y j).trans (cheap_p _ _))
    xpay r.y.pos []
  have amended := h.amended arrived.1
  have fee := r.good.fee_pos
  have q : 56 * r.y.p j ≤ r.trip.q - r.pool.fee := by
    change _ ≤ 56.35 * r.y.p 3 - _
    karith [hi, lo, fee]
  refine ⟨by karith [q, lo, fee], ?_⟩
  have paid : Price (55.8 * r.y.p j) (s.receiver g f x) := by
    rcases le_total (r.ann.level x) r.pool.u with hw | hw
    · exact (arrived.2 _ q x hx hw (amended.recovery (request hw)
        (by karith [lo, hi, room, fee]))).mono (by karith [lo, fee])
    have inside : r.trip.t' ≤ r.pool.u := le_of_not_ge (r.trip_order.2.2.2 ∘ Fuzzy.of_le)
    exact (fresh arrived.1 (r.clear arrived.1) x (.of_le (inside.trans hw))).mono
      (by karith [q, lo, fee])
  have clip := (amended.clip 0 x).mono
    (show 55.8 * r.y.p j ≤ _ by karith [hi, lo, fee])
  simpa only [Pi.sub_apply, sub_add_cancel] using clip.add (price_complex_at.mpr paid)

end Sheet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
