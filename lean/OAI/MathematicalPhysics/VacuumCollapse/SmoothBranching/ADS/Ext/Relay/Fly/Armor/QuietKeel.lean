module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.QuietPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Sweeping glider gaps

Criterion for glider propagation on a window (cf. ADS dann).
Gap variable = change of Y. Riding range and cutters will be
read in one lift of the leg. In describing the active kernel we
may use any axial translate to evaluate the signature: this lets
us test angular and depth variations without keeping the other
coordinates in some small pose interval.

This file sets up the slide, including its width argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc T.Glide D.Geo.Echo Passage
open DSL (Launch Coord Chart Warp)
open ChirpPair (Side)
open Set

variable [Zoom]

/-- Parameters for the angular change of variables. -/
structure Sweep where
  ref : Wing K
  lo : K
  hi : K
  orient : Side
  pick : K4 → Launch K
  time : K4 → K → K
  tick : K4 → K

namespace Sweep
variable (s : Sweep)

def zone := Icc s.lo s.hi

def pin (q : K4) (h : K) : Coord K := (s.pick q, s.time q h)

def light (q : K4) (h : K) : K := s.ref.chart.light (s.pin q h)

def brake (s : Sweep) (e : Side) (q : K4) (h : K) : K :=
  s.ref.warp.limit e (s.ref.warp.bend (s.pin q h))

def sig (q : K4) (h : K) : K × K :=
  let w := s.ref.warp
  let c := s.pin q h
  (w.slope c, w.g (w.bend c))

/-- Match a particular shot to the pinned sweep, only requiring
reference data at the pin. -/
structure Dock (b : Ann K) (w : Wing K) (q : K4) (l : Launch K) : Prop where
  pos {h} : h ∈ s.zone →
    w.chart.pos (l, s.time q h) = b.pocketChart (move b q h)
  slope {h} : h ∈ s.zone → w.warp.slope (l, s.time q h) = (s.sig q h).1
  g {h} : h ∈ s.zone → w.warp.g (w.warp.bend (l, s.time q h)) = (s.sig q h).2
  guard {h} : h ∈ s.zone → ∀ e,
    w.warp.limit e (w.warp.bend (l, s.time q h)) = s.brake e q h
  light {h} : h ∈ s.zone → w.chart.light (l, s.time q h) = s.light q h
  back {t} : 0 < w.chart.light (l, t) → ∃ h ∈ s.zone, s.time q h = t
  same {c} : w.chart.pos c = w.chart.pos (l, s.time q 0) → 0 < w.chart.light c →
    w.chart.light c = w.chart.light (l, s.time q 0)

def Cleared (q : K4) (h : K) : Prop :=
  (s.time q h ≤ s.time q 0 ∧ 0 < s.brake .minus q h) ∨
  (s.time q 0 ≤ s.time q h ∧ 0 < s.brake .plus q h)

/-- Basic regularity at a single warp, available from warp quality. -/
structure Smooth (p : Warp K) : Prop where
  lifts : Lifts p.slope
  slope (c) : HolAt p.slope c
  g (c) : HolAt p.g c
  sec (l y z) : Price 0 ((p.g (l, y) - p.g (l, z)) / (y - z))

/-- Criteria on a posed sweep. -/
structure Read (p : Stool) (c L ζ : ℝ) : Prop where
  zero : 0 ∈ s.zone
  made : Made (rulingOf s.ref)
  smooth : Smooth s.ref.warp
  axial {q q' : K4} : q 2 = q' 2 → q 3 = q' 3 → s.pin q = s.pin q'
  affine (q h) : s.time q h = s.time q 0 + h * s.tick q
  lifts : LiftsOn (Function.uncurry s.pin) (Slide.room p c ×ˢ univ)
  orient {q} : q ∈ Slide.room p c → 0 < s.orient.sign * s.tick q
  charge {q h} : q ∈ Slide.room p c → h ∈ s.zone →
    let rate := difZ s.ref.warp.slope (s.pin q h) (0, 1)
    0 < rate ∧ ExactPrice (-L) (s.tick q * rate)
  trace {h} : h ∈ s.zone → ∀ {z : K → K4 × K}, Arc z →
    (∀ t ∈ delta, z t ∈ Slide.room p c ×ˢ disc (L + ζ) h) →
    Arc (fun t => s.sig (z t).1 (z t).2) ∧
    Arc (fun t => s.light (z t).1 (z t).2) ∧
    ∀ e, Arc (fun t => s.brake e (z t).1 (z t).2)

variable {B : Type}

section
variable [Request] [Design] [Block]

structure Aboard (j : Hall K) (d : D.Dial K) (w : B → Wing K)
    (p : Stool) (c L ζ f : ℝ) : Prop extends s.Read p c L ζ where
  width : 100 * f ≤ ζ
  radial : 100 * f ≤ p.r
  angular : 100 * f ≤ p.s
  gap : 100 * f ≤ L + ζ
  price {h} : h ∈ s.zone → Price L h
  size {h} : h ∈ s.zone → |h| ≤ 20 * j.ann.a
  strip : p.rows ⊆ Passage.strip j.ann
  dock {q} : q ∈ p.rows → ∀ i, ∃ l, s.Dock j.ann (w i) q l
  interior {q h} : q ∈ p.rows → h ∈ s.zone → 0 < s.light q h →
    disc (L + ζ) h ⊆ s.zone
  bounds {q} : q ∈ p.rows → 0 < s.light q 0 →
    0.9 * d.a ≤ q 2 ∧ q 2 ≤ 1.5 * tip j
  short {q} : q ∈ p.rows → 0 < s.light q 0 →
    q 2 ≤ 0.2 * d.Hdiam → ¬d.Ap j.ann 450 (q 3)
  turns {q h} : q ∈ p.rows → h ∈ s.zone → 0 < s.light q 0 → 0 < s.light q h →
    s.Cleared q h → ∀ i, -1000 ≤ i → i ≤ 1000 →
      ¬d.Ap j.ann i (q 3) → ¬d.Ap j.ann i (q 3 + h)

end

/-! ## Along a ruled interval -/

private def slide (b : Ann K) (e : Side) : Slide :=
  ⟨move b, s.lo, s.hi, s.orient, s.sig, s.light, s.brake e⟩

theorem visible {c : Chart K} (h : c.Legal) {x} (hx : 0 < c.pad x) :
    ∃ a, c.pos a = x ∧ c.light a = c.pad x := by
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((h.sum_share hx).symm ▸ one_ne_zero :
      ∑ k, c.share k x ≠ 0)
  have hk := (h.share k x).1.lt_of_ne hk.symm
  exact ⟨_, h.pos_back hx hk, h.light_back hx hk⟩

theorem light_eq_pad {c : Chart K} (h : c.Legal) (a)
    (hs : ∀ b, c.pos b = c.pos a → 0 < c.light b → c.light b = c.light a) :
    c.light a = c.pad (c.pos a) := by
  rcases (h.pad (c.pos a)).1.lt_or_eq with hp | hp
  · obtain ⟨b, hb, hl⟩ := visible h hp
    exact (hs b hb (hl.symm ▸ hp)).symm.trans hl
  rcases (h.light a).1.lt_or_eq with hl | hl
  · exact (h.pad_at hl).symm
  · exact hl.symm.trans hp

variable {s} {b : Ann K} {f : ℝ} {p : Stool} {c L ζ : ℝ} {q : K4} {h : K} {e : Side}

section Dock
variable {w : Wing K} {l : Launch K}

private theorem pad (r : b.Regular f) (hq : q ∈ strip b)
    (d : s.Dock b w q l) (hz : 0 ∈ s.zone) (m : Made (rulingOf w)) :
    w.chart.pad (b.pocketChart q) = s.light q 0 := by
  rw [← d.light hz, light_eq_pad m.chart _ (fun _ => d.same), d.pos hz, move_zero r hq]

private theorem span (a : s.Read p c L ζ) (hh : h ∈ s.zone)
    {F : K → K} (hf : Monotone F) :
    F (s.time q h) ∈ uIcc (F (s.time q s.lo)) (F (s.time q s.hi)) := by
  rw [a.affine q h, a.affine q s.lo, a.affine q s.hi, mem_uIcc]
  rcases le_total 0 (s.tick q) with ht | ht
  · exact .inl ⟨hf (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh.1 ht)),
      hf (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh.2 ht))⟩
  · exact .inr ⟨hf (add_le_add le_rfl (mul_le_mul_of_nonpos_right hh.2 ht)),
      hf (add_le_add le_rfl (mul_le_mul_of_nonpos_right hh.1 ht))⟩

private theorem outside (d : s.Dock b w q l) (a : s.Read p c L ζ)
    (m : Made (rulingOf w)) {y} (hy : 0 < w.chart.light (w.warp.unbend (l, y))) :
    y ∈ uIcc (s.sig q s.lo).1 (s.sig q s.hi).1 := by
  obtain ⟨h, hh, et⟩ := d.back hy
  have hl := hh.1.trans hh.2
  have mid : w.warp.slope (l, s.time q h) = y :=
    et.symm ▸ m.warp.slope_aff l y
  rw [← mid, ← d.slope (left_mem_Icc.mpr hl), ← d.slope (right_mem_Icc.mpr hl)]
  exact span a hh (m.warp.strictMono_slope l).monotone

private theorem anchor (r : b.Regular f) (hq : q ∈ strip b)
    (a : s.Read p c L ζ) (d : s.Dock b w q l) (m : Made (rulingOf w)) :
    (s.slide b e).Anchor b.pocketChart e (rulingOf w) q l := by
  have bent {h} (hh : h ∈ (s.slide b e).zone) :
      (l, (s.slide b e).slope q h) = w.warp.bend (l, s.time q h) :=
    Prod.ext rfl (d.slope hh).symm
  have arc {h} (hh : h ∈ (s.slide b e).zone) :
      (rulingOf w).warp.unbend (l, (s.slide b e).slope q h) = (l, s.time q h) := by
    rw [bent hh]
    exact Prod.ext rfl (m.warp.aff_slope ..)
  exact {
    obs := by
      rw [arc a.zero]
      exact (d.pos a.zero).trans (congrArg _ (move_zero r hq))
    light := fun hh => by rw [arc hh]; exact d.light hh
    outside := fun hy => outside d a m hy
    pos := fun hh _ => by rw [arc hh]; exact d.pos hh
    g := fun hh _ => by rw [bent hh]; exact d.g hh
    guard := fun hh _ => by rw [bent hh]; exact d.guard hh _
  }

private theorem swoop (r : b.Regular f) (hq : q ∈ strip b)
    (d : s.Dock b w q l) (hz : 0 ∈ s.zone)
    (hh : h ∈ s.zone) (hr : 0 < s.light q 0) (hf : 0 < s.light q h)
    (hg : s.Cleared q h) :
    D.Geo.Swoop w (b.pocketChart (move b q h)) (b.pocketChart q) := by
  refine ⟨l, _, _, (d.light hh).symm ▸ hf, (d.light hz).symm ▸ hr, d.pos hh,
    (d.pos hz).trans (congrArg _ (move_zero r hq)), ?_⟩
  rcases hg with ⟨ht, hg⟩ | ⟨ht, hg⟩
  · exact .inl ⟨ht, hg.trans_eq (d.guard hh .minus).symm⟩
  · exact .inr ⟨ht, hg.trans_eq (d.guard hh .plus).symm⟩

end Dock

private theorem cleared (a : s.Read p c L ζ) (hq : q ∈ Slide.room p c)
    (ac : (s.slide b e).Active e q h) : s.Cleared q h := by
  have sg : 0 < e.sign * (h * s.tick q) := by
    suffices ∀ (σ : Side) (x t : K), 0 < e.sign * σ.sign * x →
        0 < σ.sign * t → 0 < e.sign * (x * t) from
      this s.orient h (s.tick q) ac.sign (a.orient hq)
    intro σ x t hx ht
    have := mul_pos hx ht
    cases σ <;> simpa [Side.sign, mul_assoc] using this
  cases e with
  | plus =>
    rw [Side.sign, one_mul] at sg
    exact .inr ⟨(le_add_of_nonneg_right sg.le).trans_eq (a.affine q h).symm, ac.guard⟩
  | minus =>
    rw [Side.sign, neg_one_mul, neg_pos] at sg
    exact .inl ⟨(a.affine q h).trans_le (add_le_of_nonpos_right sg.le), ac.guard⟩

/-! ## The signature -/

section

private theorem time_deriv (a : s.Read p c L ζ) :
    HasDifZ (s.time q) h 1 (s.tick q) := by
  let A := s.time q 0
  have ef : s.time q = fun h => A + h * s.tick q := funext (a.affine q)
  rw [ef]
  simpa only [mul_zero, one_mul, add_zero, zero_add] using
    (HasDifZ.const A).add ((HasDifZ.id (x := h) (v := 1)).mul (.const (s.tick q)))

variable [ArcTheory]

private theorem pin_chain {l : Launch K} {t : K → K} {d : K}
    (ht : HasDifZ t h 1 d) {f : Coord K → K} (hf : HolAt f (l, t h)) :
    HasDifZ (fun h => f (l, t h)) h 1 (d * difZ f (l, t h) (0, 1)) := by
  have e : difZ f (l, t h) (0, d) = d * difZ f (l, t h) (0, 1) := by
    simpa using! hf.difZLinear.map_smul d (0, 1)
  rw [← e]
  exact ((HasDifZ.const l).pair ht).comp hf

private theorem g_price {w : Warp K} (hw : Smooth w) (c : Coord K) :
    Price 0 (difZ w.g c (0, 1)) := by
  rcases c with ⟨l, y⟩
  obtain ⟨r, h⟩ := (hw.g (l, y)).hasDifZ (0, 1) 0
  have hp := hw.sec l (y + mon r) y
  have hk := h (mon r) (.mon r) (mon_pos _).ne'
  rw [show (l, y) + mon r • (0, 1) = (l, y + mon r) by ext <;> simp,
    smul_eq_mul, mul_comm, ← div_eq_mul_inv] at hk
  rw [add_sub_cancel_left] at hp
  simpa only [sub_sub_cancel] using hp.sub hk

private theorem rate (a : s.Read p c L ζ)
    (hq : q ∈ Slide.room p c) (hh : h ∈ s.zone) :
    Price (-L) (difZ (s.sig q) h 1) ∧
    ExactPrice (-L) ((s.slide b e).jac q h) ∧
    0 < s.orient.sign * (s.slide b e).jac q h := by
  let w := s.ref.warp
  let r := difZ w.slope (s.pin q h) (0, 1)
  let d := s.tick q * r
  let g := difZ w.g (w.bend (s.pin q h)) (0, 1)
  have hr : HasDifZ (fun t => w.slope (s.pin q t)) h 1 d :=
    pin_chain (l := s.pick q) (time_deriv a) (a.smooth.slope _)
  have hg : HasDifZ (fun t => w.g (w.bend (s.pin q t))) h 1 (d * g) :=
    pin_chain (l := s.pick q) hr (a.smooth.g _)
  have hj : (s.slide b e).jac q h = d := hr.difZ
  have hk : difZ (s.sig q) h 1 = (d, d * g) := (hr.pair hg).difZ
  obtain ⟨hpos, hd⟩ : 0 < r ∧ ExactPrice (-L) d := a.charge hq hh
  rw [hj, hk]
  refine ⟨hd.price.pair ?_, hd, ?_⟩
  · exact (hd.price.mul (g_price a.smooth _)).mono (by simp)
  · exact mul_assoc s.orient.sign (s.tick q) r ▸ mul_pos (a.orient hq) hpos

end

private theorem rows (hc : 0 ≤ c) : p.rows ⊆ Slide.room p c :=
  Stool.subset_dress (sub_le_self _ hc) (sub_le_self _ hc)

private theorem slope_lifts (a : s.Read p c L ζ) :
    LiftsOn (fun x => s.ref.warp.slope (Function.uncurry s.pin x))
      (Slide.room p c ×ˢ univ) :=
  a.smooth.lifts.comp a.lifts (mapsTo_univ ..)

private theorem bend_lifts (a : s.Read p c L ζ) :
    LiftsOn (fun x => s.ref.warp.bend (Function.uncurry s.pin x))
      (Slide.room p c ×ˢ univ) :=
  a.lifts.fst.pair (slope_lifts a)

private theorem g_lifts (a : s.Read p c L ζ) :
    LiftsOn (fun x => s.ref.warp.g (s.ref.warp.bend (Function.uncurry s.pin x)))
      (Slide.room p c ×ˢ univ) :=
  a.made.g.comp (bend_lifts a) (mapsTo_univ ..)

private theorem hol (a : s.Read p c L ζ) (hh : h ∈ s.zone) :
    Hol (Function.uncurry s.sig) (Slide.room p c ×ˢ disc (L + ζ) h) :=
  fun _ ha ha' => (a.trace hh ha (fun _ ht => ha' ht)).1

private theorem sig_axial (a : s.Read p c L ζ) {q' : K4}
    (hx : q 2 = q' 2) (hy : q 3 = q' 3) : s.sig q = s.sig q' := by
  funext h
  unfold sig
  rw [a.axial hx hy]

section
variable [TransferTheory] [FilterTheory]

private theorem jac_lifts (a : s.Read p c L ζ) (hc : 0 ≤ c) :
    LiftsOn (Function.uncurry (s.slide b e).jac) (p.rows ×ˢ s.zone) := by
  unfold Slide.jac Function.uncurry
  refine LiftsOn.difZ_family (f := fun x : K4 × K => (s.slide b e).slope x.1)
    (a := Prod.snd) (v := fun _ => 1) (r := L + ζ) ?_ ?_ LiftsOn.id.snd (.const _)
  · have hl : LiftsOn (Function.uncurry (s.slide b e).slope) (Slide.room p c ×ˢ univ) :=
      slope_lifts a
    refine hl.comp (f := fun x : (K4 × K) × K => (x.1.1, x.2))
      (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) ?_
    exact fun _ hx => ⟨rows hc hx.1.1, trivial⟩
  · intro x hx
    exact (hol a hx.2).fst.comp (f := fun h => (x.1, h)) ((Hol.const _).pair Hol.id)
      fun _ hh => ⟨rows hc hx.1, hh⟩

variable [ArcTheory]

private theorem ruled (a : s.Read p c L ζ) (hc : 0 ≤ c) :
    (s.slide b e).Ruled p c L ζ where
  zero := a.zero
  lifts := ((slope_lifts a).pair (g_lifts a)).mono (prod_mono_right (subset_univ _))
  jac_lifts := jac_lifts a hc
  hol := hol a
  rate hq hh := (rate (b := b) (e := e) a hq hh).1
  exact hq hh := (rate a (rows hc hq) hh).2.1
  positive hq hh := (rate a (rows hc hq) hh).2.2
  axial _ := sig_axial a

end

/-! ## A pose window -/

private theorem light_lifts (a : s.Read p c L ζ) (hc : 0 ≤ c) :
    LiftsOn (Function.uncurry s.light) (p.rows ×ˢ s.zone) := by
  unfold light Function.uncurry
  exact a.made.light.comp (f := Function.uncurry s.pin)
    (a.lifts.mono (prod_mono (rows hc) (subset_univ _))) (mapsTo_univ ..)

private theorem brake_lifts (a : s.Read p c L ζ) (hc : 0 ≤ c) :
    LiftsOn (Function.uncurry (s.brake e)) (p.rows ×ˢ s.zone) := by
  unfold brake Function.uncurry
  exact (a.made.guard _).comp
    ((bend_lifts a).mono (prod_mono (rows hc) (subset_univ _))) (mapsTo_univ ..)

private theorem brake_bound (a : s.Read p c L ζ) :
    s.brake e q h ∈ Icc 0 1 := by
  cases e
  · exact a.made.warp.plus _
  · exact a.made.warp.minus _

private theorem root_hol (a : s.Read p c L ζ) (hc : 0 ≤ c) :
    Hol (fun q => s.light q 0) p.rows := by
  intro z hz hr
  exact (a.trace a.zero (hz.pair (.const 0))
    fun t ht => ⟨rows hc (hr ht), mem_disc_self⟩).2.1

private theorem track {f : ℝ} {b : Ann K} {p : Stool} [ArcTheory]
    (r : b.Regular f) (hp : p.rows ⊆ strip b)
    (hr : 100 * f ≤ p.r) (hs : 100 * f ≤ p.s)
    {h : K} (hh : Price 0 h) :
    Hol (Function.uncurry (move b)) (p.rows ×ˢ disc (100 * f) h) ∧
    ∀ {u v} {s : ℝ}, u ∈ p.rows → v ∈ p.rows →
      High s (v 2 - u 2) → High s (v 3 - u 3) →
      High (s - 100 * f) ((move b v h - v) - (move b u h - u)) := by
  -- To vary the move, first freeze both axial coordinates. Then use the ordinary
  -- joint width estimate, with no charge for the original T,Z.
  have hw := r.width
  have d := ((Passage.rate r).mono (show 30 * f ≤ 100 * f by linarith)).sub
    ((ShiftRate.id (by positivity : 0 ≤ 100 * f)).fst)
  let cut (q : K4) : K4 := ![0, 0, q 2, q 3]
  have cd {v u : K4} {s} (x : High s (v 2 - u 2)) (y : High s (v 3 - u 3)) :
      High s (cut v - cut u) := by
    refine high_pi_iff.mpr fun i => ?_
    fin_cases i
    exacts [mem_disc_self, mem_disc_self, x, y]
  have wd {v u} (hv : v ∈ p.rows) (hu : u ∈ p.rows) :=
    cd ((Stool.high_x hv hu).mono hr) ((Stool.high_y hv hu).mono hs)
  have inc {q} (hq : q ∈ p.rows) :=
    increment r (hp hq) (u := cut q) rfl rfl
  constructor
  · let U := p.rows ×ˢ disc (100 * f) h
    have c : Hol (fun z => cut z.1) U := by
      refine hol_pi_iff.mpr fun i => ?_
      fin_cases i
      exacts [.const _, .const _, Hol.id.fst.apply 2, Hol.id.fst.apply 3]
    have dc := (d.hol (cut p.center, h) ⟨hp Stool.center_mem, hh⟩).comp (c.pair Hol.id.snd)
      fun _ hz => (wd hz.1 Stool.center_mem).pair hz.2
    refine (dc.add Hol.id.fst).congr fun z hz => ?_
    exact sub_eq_iff_eq_add.mp (inc hz.1 _) |>.symm
  · intro u v s hu hv x y
    rw [inc hu, inc hv]
    have t {k} (hk : 100 * f ≤ k) (hd : High k (cut v - cut u)) :=
      d.high_diff (x := (cut u, h)) (y := (cut v, h)) ⟨hp (show cut u ∈ p.rows from hu), hh⟩
        (hd.pair mem_disc_self) hk
    rcases le_total (100 * f) s with h | h
    · exact t h (cd x y)
    · exact (t le_rfl (wd hv hu)).mono (sub_le_sub h le_rfl)

variable [Request] [Design] [Block] {j : Hall K} {d : D.Dial K} {w : B → Wing K}
variable (a : s.Aboard j d w p c L ζ f) (r : j.ann.Regular f)

include a r

private theorem price_zero (hh : h ∈ s.zone) : Price 0 h :=
  (Price.ofNat 20).of_abs_le ((a.size hh).trans (by
    rw [abs_of_pos (by norm_num : (0 : K) < 20)]
    exact mul_le_of_le_one_right (by norm_num) r.a_le))

private theorem close (hc : 0 ≤ c) (hq : q ∈ p.rows)
    (ac : (s.slide j.ann e).Active e q h) :
    Close j d w q (move j.ann q h) where
  swoop i :=
    let ⟨_, dock⟩ := a.dock hq i
    swoop r (a.strip hq) dock a.zero ac.zone ac.root ac.endpt
      (cleared a.toRead (rows hc hq) ac)
  pocket := band r (move_mem r (a.strip hq) _)
  level := move_x r (a.strip hq) _
  bounds := a.bounds hq ac.root
  turns i := by
    rw [move_y r (a.strip hq)]
    exact a.turns hq ac.zone ac.root ac.endpt
      (cleared a.toRead (rows hc hq) ac) i
  shortened := a.short hq ac.root

variable [ArcTheory]

private theorem width (hc : 0 ≤ c) (hq : q ∈ p.rows) (hh : h ∈ s.zone)
    (hl : 0 < s.light q h) {H} (hp : ExactPrice H h) :
    disc (H + ζ) h ⊆ s.zone ∧
    Hol (Function.uncurry s.light) (p.rows ×ˢ disc (H + ζ) h) ∧
    Hol (Function.uncurry (s.brake e)) (p.rows ×ˢ disc (H + ζ) h) ∧
    Hol (Function.uncurry (move j.ann)) (p.rows ×ˢ disc (H + ζ) h) := by
  have sub : disc (H + ζ) h ⊆ disc (L + ζ) h :=
    disc_anti (by gcongr; exact (a.price hh).le hp.low)
  have range := prod_mono (rows (p := p) hc) sub
  refine ⟨sub.trans (a.interior hq hh hl), ?_, ?_, ?_⟩
  · exact fun _ hz hr => (a.trace hh hz (fun _ ht => range (hr ht))).2.1
  · exact fun _ hz hr => (a.trace hh hz (fun _ ht => range (hr ht))).2.2 _
  · exact (track r a.strip a.radial a.angular (price_zero a r hh)).1.mono
      (prod_mono_right (sub.trans (disc_anti a.gap)))

variable [TransferTheory] [FilterTheory]

private theorem good (hc : 0 ≤ c) (hm : ∀ i, Made (rulingOf (w i))) :
    (s.slide j.ann e).Good j.ann.pocketChart (rulingOf ∘ w) p e c L ζ
      (Close j d w) where
  ruled := ruled a.toRead hc
  light_lifts := light_lifts a.toRead hc
  guard_lifts := brake_lifts a.toRead hc
  kid_lifts := (lifts r).mono (prod_mono_left a.strip)
  pos_lifts := (pos_lifts r).mono (prod_mono_left a.strip)
  markers_eq := by
    intro u v h _ hx hy _
    change s.light _ _ = s.light _ _ ∧ s.brake e _ _ = s.brake e _ _
    unfold light brake
    rw [a.axial hx hy]
    exact ⟨rfl, rfl⟩
  kid_eq hu := increment r (a.strip hu)
  light _ _ := a.made.chart.light _
  guard _ _ := brake_bound a.toRead
  pad i _ hq :=
    let ⟨_, dock⟩ := a.dock hq i
    pad r (a.strip hq) dock a.zero (hm i)
  anchor i _ hq _ :=
    let ⟨_, dock⟩ := a.dock hq i
    ⟨_, anchor r (a.strip hq) a.toRead dock (hm i)⟩
  price _ ac := a.price ac.zone
  legal hq ac := close a r hc hq ac
  root_hol := root_hol a.toRead hc
  hol hq ac := width a r hc hq ac.zone ac.endpt

variable [SlideTheory]

/-- Change variables and inherit the slide weight widths. -/
theorem long (hc : 0 ≤ c) (hζ : c ≤ ζ) (hm : ∀ i, Made (rulingOf (w i)))
    {m : DSL.Move} (hmv : m.Legal c) :
    Long j.ann.pocketChart p ζ (gapCost L m) (Close j d w)
      (Drifts j.ann) (rideOp (rulingOf ∘ w) m) := by
  obtain ⟨g, y⟩ := SlideTheory.yield (good a r hc hm) hm hmv hc hζ
  have hz {h : K} (n : g.Near p ζ (gapCost L m) h) : h ∈ s.zone := by
    obtain ⟨q, hq, k, hk, hits⟩ := n
    have e := y.active hq hits
    exact a.interior hq e.zone e.endpt
      (disc_anti (show L + ζ ≤ gapCost L m + ζ by gcongr; exact le_gapCost ..)
        (by rw [disc_eq hk]; exact mem_disc_self))
  have kid : g.child = move j.ann := y.child
  refine ⟨g, y.spec, ?_, ?_, ?_, ?_⟩
  · intro q h hq _
    rw [kid, move_x r (a.strip hq)]
  · intro q h hq _
    rw [kid, move_y r (a.strip hq)]
  · intro q h _ n
    rw [kid]
    exact ⟨a.size (hz n), r.pocket_unpocket _⟩
  · intro u v h t hu hv n hx hy
    rw [kid]
    exact ((track r a.strip a.radial a.angular (price_zero a r (hz n))).2
      hu hv hx hy).mono (by gcongr; exact a.width)

omit a
variable [Forecast] {y : Slip} {g : B → K4 → KMat 4 4}

/-- It suffices to draw up a sweep where there's light. -/
theorem echoes (hn : 0 ≤ y.dialPrices.Δ) (L : ℝ)
    (hs : (∀ i, Made (rulingOf (w i))) →
      ∀ {c ζ}, 0 ≤ c → c + 1000 * y.dialPrices.Δ ≤ ζ →
      ∀ {p}, Window j.ann y.dial g ζ p →
      ∀ {q}, q ∈ p.rows → ∀ {i v}, 0 < (w i).chart.light v →
      (w i).chart.pos v = j.ann.pocketChart q →
      ∃ s : Sweep, s.Aboard j y.dial w p c L ζ f) :
    Echoes j y g w := by
  intro made c ζ hc hz m legal
  refine ⟨gapCost L m, ?_⟩
  intro p hp
  by_cases bd : ∃ q ∈ p.rows, ∃ i, 0 < (w i).chart.pad (j.ann.pocketChart q)
  · obtain ⟨q, hq, i, hi⟩ := bd
    obtain ⟨v, hv, hj⟩ := visible (made i).chart hi
    obtain ⟨s, a⟩ := hs made hc hz hp hq (hj.symm ▸ hi) hv
    exact long a r hc (by linarith only [hz, hn]) made legal
  · exact Long.of_zero fun i phi _ q hq =>
      SlideTheory.dark _ m (not_lt.mp fun hi => bd ⟨q, hq, i, hi⟩) phi

end Sweep

theorem Sweep.Smooth.of_quality {ρ : Type} {w cost : ℝ}
    {c : (ρ → K) → Chart K} {p : (ρ → K) → Warp K}
    (h : Warp.Quality w cost c p) (v : ρ → K) :
    Smooth (p v) where
  lifts := h.slope.lifts.comp (f := fun a => (v, a))
    ((LiftsOn.const v).pair LiftsOn.id) (mapsTo_univ ..)
  slope a := by
    refine ⟨w, (h.slope.hol (v, a)).comp (f := fun z => (v, z))
      ((Hol.const v).pair Hol.id) ?_⟩
    exact fun _ hz => High.pair mem_disc_self hz
  g a := by
    refine ⟨w, (h.g.hol (v, a)).comp (f := fun z => (v, z))
      ((Hol.const v).pair Hol.id) ?_⟩
    exact fun _ hz => High.pair mem_disc_self hz
  sec := h.sec_g v

end

/-!
# Recentring the lift at a quiet peak

Suppose there's a visible label at a point in quiet water. We have
a corresponding view in exactly these coordinates, by reading it
ashore (`Reef`). Fix a turn number so the pocket angle reads the
angle of the view. This is a single choice; we can work with it on an
entire island.

Here we also record compatibilities for shortening: light extends
only to an angular margin; and on a sweep we don't have to cross back
over a mouth toward a hinge.
-/

section
open ZoomCalc T.Glide DSL Silo Silo.Passport Stage Rotate

variable [Request] [Design] [Forecast] [Block] [Zoom]

open Passage

/-- Y in a shifted pocket lift. -/
def lifted (a : Take) (n : K) (q : K4) : K := q 3 + n * a.b.hall.ann.a

/-- View of the shifted lift. -/
def seat (a : Take) (e : Bool) (n : K) (q : K4) : View :=
  ⟨leg a e, q + shift a.b.hall.ann 0 0 n⟩

omit [Block] in
theorem seat_x {a : Take} {e : Bool} {n : K} {q} : (seat a e n q).x = q 2 :=
  shift_x ..

variable [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]
variable (a : Take)

local notation "j" => a.b.hall
local notation "b" => a.b.hall.ann
local notation "w" => a.b.slip.dial
local notation "d" => due a

namespace Reef
variable {a} {P : Paint} {dw : ℝ} (h : Reef a P dw)
variable {e : Bool} {n : K} {q : K4}
include h

theorem chart_level (hq : q ∈ (b).pocketBand) :
    (j).level ((b).pocketChart q) = q 2 :=
  D.Door.level_chart h.reg hq

theorem seat_cart (e) (hq : q ∈ (b).pocketBand) (kn : Turn n) :
    (seat a e n q).cart b = (b).pocketChart q := by
  rw [View.cart, seat]
  dsimp only
  rw [chart_shift h.reg hq _ _ kn, ← Iso.pos_az_eq, Iso.az_zero, Iso.pos_ident]

/-- Lift adjustment. -/
theorem recentre (hq : q ∈ (b).pocketBand)
    {v : View} (s : v.Span j) (c : v.cart b = (b).pocketChart q) :
    ∃ n, Turn n ∧ v.Y = lifted a n q := by
  have k := (h.reg.chart_eq (h.spray.band s.1) hq).mp c
  let n := v.Y / (b).a - q 3 / (b).a
  refine ⟨n, k.2.2.2, ?_⟩
  unfold lifted n
  rw [← sub_div, div_mul_cancel₀ _ h.axis.ne', add_sub_cancel]

variable {z : Coord K}

/-- Use any visible observation at a pocket row in quiet water
to set up a peak and a choice of lift there. -/
theorem anchor [Lens.Theory] (hq : q ∈ (b).pocketBand)
    (u : StillThrough a (2 * |q 2|))
    (v : Vis a P z) {s} (c : atSea a e s z = (b).pocketChart q) :
    ∃ n X, Turn n ∧ Peak a e X (q 2) (lifted a n q) ∧
      Foot a e (q 2) (lifted a n q) z := by
  have t : StillThrough a (1.1 * |(j).level ((b).pocketChart q)|) := by
    rw [h.chart_level hq]
    exact fun _ _ k => u _ _ (k.trans (by karith [abs_nonneg (q 2)]))
  obtain ⟨z, rfl⟩ := rig_onto s e z
  obtain ⟨vis, l, cp⟩ := h.ashore (t _) v c
  rw [h.chart_level hq] at l
  obtain ⟨n, kn, y⟩ := h.recentre hq (h.span vis e) cp
  obtain ⟨X, p⟩ := exists_exact (h.high_pos vis).ne'
  rw [← l, abs_of_pos (h.high_pos vis)] at u
  refine ⟨n, X, kn, ?_⟩
  rw [← y, ← l]
  exact ⟨h.peak vis e u p, (h.foot e z).rig s⟩

/-! ## Shortening -/

theorem shortened {i} (kn : Turn n) (p : Foot a e (q 2) (lifted a n q) z)
    (l : 0 < (a.half e i).light z) (hq : q 2 ≤ 0.2 * (w).Hdiam) :
    ¬ (w).Ap b 450 (q 3) := by
  have sx : (frame a e z).x ≤ 0.25 * (w).Hdiam :=
    p.x_eq.trans_le (hq.trans (by karith [h.diam_pos]))
  have sp := h.span (h.lit l) e
  have Sh : -3 ≤ (frame a e z).clear j w := (h.seen.lights e i).short l
  have no := h.spray.not_ap sp.2.le sx ((by norm_num : (-9 : K) ≤ -3).trans Sh)
    (by norm_num : (445 : K) ≤ 450)
  rw [h.y_eq p, lifted, mul_comm n] at no
  exact fun k => no (k.turn kn)

/-- Clock speed in Y. -/
theorem speed_angle (e) (x) : ∃ A, |A| ≤ 2 * (b).a ∧
    ∀ Y, (b).a * (leg a e).hinge + A * time a e x Y = Y := by
  refine ⟨(b).a * (Wing.sign e * (drum a).gain x), ?_, fun Y => ?_⟩
  · rw [abs_mul, abs_mul, abs_sign_quiet e, one_mul, abs_of_pos h.axis, h.gain, mul_comm 2]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) h.axis.le
    obtain ⟨l, r⟩ := h.cut.range x
    exact ⟨by karith [l], by karith [r]⟩
  · have eq : angle a e x (time a e x Y) = Y := Drum.angle_time h.axis.ne' (h.nz _) Y
    unfold angle Drum.angle at eq
    refine Eq.trans ?_ eq
    unfold leg; ring

theorem radius {Y : K} (i : Y ∈ arc a e 4) {g} (i' : Y + g ∈ arc a e 4) :
    |g| ≤ 20 * (b).a := by
  have c {Y} (i : Y ∈ arc a e 4) := h.hinge (arc_mono i (by norm_num))
  obtain ⟨l, r⟩ := abs_le.mp (c i)
  obtain ⟨l', r'⟩ := abs_le.mp (c i')
  exact abs_le.mpr ⟨by karith [l', r, h.axis], by karith [l, r', h.axis]⟩

omit [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll]
  [Request] [Design] [Forecast] [Block] [Show] h in
private theorem aft_angle {A Y y H gD Δ t t' : K}
    (ha : |A| ≤ 2) (dd : 0 < Δ) (gg : 2 * Δ ≤ gD)
    (eq : H + A * t = Y) (eq' : H + A * t' = y)
    (ret : (-Δ ≤ t' ∧ t' ≤ t) ∨ (t ≤ t' ∧ t' ≤ Δ)) :
    y ∈ Set.Icc (min Y (H - gD)) (max Y (H + gD)) := by
  rw [← eq, ← eq']
  exact sweep ha dd.le gg (ret.imp_left And.symm) _

theorem turns (kn : Turn n) (sp : (seat a e n q).Span j)
    {g : K} (ret :
      let t := time a e (q 2) (lifted a n q)
      let t' := time a e (q 2) (lifted a n q + g)
      (-(w).Δ ≤ t' ∧ t' ≤ t) ∨ (t ≤ t' ∧ t' ≤ (w).Δ))
    {k} (lo : -1000 ≤ k) (_hi : k ≤ 1000)
    (no : ¬ (w).Ap b k (q 3)) : ¬ (w).Ap b k (q 3 + g) := by
  obtain ⟨_, A, eq⟩ := h.speed_angle e (q 2)
  have dd : 0 < (w).Δ := mon_pos d
  have aft : lifted a n q + g ∈ (seat a e n q).aft j :=
    aft_angle (A.trans (by karith [h.reg.a_le])) dd
      ((by karith [dd] : _ ≤ 10 * (w).Δ).trans (le_of_lt h.room)) (eq _) (eq _) ret
  have obs : ¬ (w).Ap b k (lifted a n q) := by
    intro y
    have kn' : Turn (-n) := by rw [Turn, neg_div]; exact kn.neg
    exact no (by simpa [lifted, mul_comm n] using y.turn kn')
  intro ap
  apply h.spray.ap_aft sp aft lo obs
  rw [lifted, add_right_comm, mul_comm n]
  exact ap.turn kn

end Reef
end

/-!
# Set-up of a glider sweep on a window

The Echoes assertion on a quiet window from the sweep argument and
the glider rules. We center at any visible pose; use light to get the
better angular margin; then read the kernel on the whole tube off
the calm slice. The same sweep works for arbitrary changes of observer.
-/

open scoped RealArith
open ZoomCalc T.Glide DSL Silo Silo.Passport Stage Rotate

variable [Request] [Design] [Forecast] [Block] [Zoom]

open Passage D.Geo.Echo
open ChirpPair (Side)
variable [Spindle] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [PiecerAll] [Show]
variable (a : Take)

local notation "j" => a.b.hall
local notation "b" => a.b.hall.ann
local notation "w" => a.b.slip.dial
local notation "d" => due a

structure License (P : Paint) (dw : ℝ) : Prop extends Reef a P dw where
  smooth (e) : Sweep.Smooth (wing a e 0).warp
  trace {e X v} : Scan a e X v →
    (∀ t ∈ delta, Vis a P (addr a e (v t))) →
    Arc (fun t => signature (wing a e 0) (addr a e (v t)))

def orientation : Bool → Side
  | false => .plus
  | true => .minus

def keel (e : Bool) (n Y : K) : Sweep where
  ref := wing a e 0
  lo := lo a e Y
  hi := hi a e Y
  orient := orientation e
  pick q := ![0, 0, -(b).atDepth (q 2)]
  time q g := time a e (q 2) (lifted a n q + g)
  tick q := (drum a).tick j e (q 2)

/-- Price to use on a window: axis price minus warp rate price.
These dimensions can be chosen independently of the window. -/
structure Tollage (P : Paint) (e : Bool) (A r : ℝ) : Prop where
  ax : ExactPrice A (b).a
  pos : 0 ≤ r
  cap : r ≤ d
  rate {z} : Vis a P z →
    let y := difZ (wing a e 0).warp.slope z (0, 1)
    0 < y ∧ ExactPrice r y

/-- Running situation on the window. -/
structure Ship (P : Paint) (dw : ℝ) (e : Bool) (n x Y : K) (X A r c ζ : ℝ)
    (p : Stool) : Prop extends License a P dw where
  toll : Tollage a P e A r
  kn : Turn n
  peak : Peak a e X x Y
  arc : Y ∈ arc a e 3
  marker : 1 ≤ P.rad x
  cost : 0 ≤ c
  fee : c + 1000 * d ≤ ζ
  rad : X + ζ ≤ p.r
  angular : ζ ≤ p.s
  depth {q} : q ∈ Slide.room p c → High (X + 100 * d) (q 2 - x)
  angle {q} : q ∈ Slide.room p c → High (100 * d) (lifted a n q - Y)
  made : Made (rulingOf (wing a e 0))

variable {a} {P : Paint} {dw : ℝ} {e : Bool} {n x Y : K}
variable {X A r c ζ : ℝ} {p : Stool}
local notation "S" => keel a e n Y
local notation "R" => Slide.room p c

namespace Ship
variable (h : Ship a P dw e n x Y X A r c ζ p)
variable {q : K4} {g : K}
include h

private theorem backwater : p.rows ⊆ R :=
  Stool.subset_dress (sub_le_self _ h.cost) (sub_le_self _ h.cost)

private theorem zero : 0 ∈ (S).zone := zone.zero h.arc

private theorem foot (q g) :
    Foot a e (q 2) (lifted a n q + g) ((S).pin q g) := by
  apply Foot.line
  change (b).x (- -(b).atDepth (q 2)) = _
  rw [neg_neg, (b).x_atDepth h.axis.ne']

private theorem radial_pos : 0 ≤ X :=
  (Price.one.of_abs_le (by
    rw [abs_of_pos h.peak.pos, abs_one]
    exact h.peak.small.trans h.short_tip)).le h.peak.price.low

private theorem width_ok : 100 * d ≤ ζ := by rarith [h.nonneg, h.fee, h.cost]

private theorem gap : 100 * d ≤ A - r + ζ := by
  have hA : 0 ≤ A :=
    (Price.one.of_abs_le (by rw [abs_of_pos h.axis, abs_one]; exact h.reg.a_le)).le h.toll.ax.low
  rarith [h.nonneg, h.fee, h.cost, h.toll.cap, hA]

private theorem gap' : d ≤ A - r + ζ := by rarith [h.gap, h.nonneg]

private theorem water (hq : q ∈ R) : Water a X (q 2) :=
  h.peak.stays h.toGauge (h.depth hq)

private theorem strip (hq : q ∈ R) : q ∈ Passage.strip b :=
  h.spray.near (by rw [abs_of_pos (h.water hq).pos]; exact (h.water hq).small)

private theorem dy (hq : q ∈ R) : High d (lifted a n q - Y) :=
  (h.angle hq).mono (by rarith [h.nonneg])

private theorem span (hq : q ∈ R) : (seat a e n q).Span j :=
  span_of (h.water hq) h.room rfl seat_x (arc_move h.arc (h.dy hq) (by norm_num))

variable [ArcTheory]

private theorem marker_pos (hq : q ∈ R) : 0 < P.rad (q 2) :=
  h.keeps_mark h.peak h.marker (h.depth hq)

private theorem launch (hq : q ∈ R) (hg : g ∈ (S).zone) :
    Vis a P ((S).pin q g) :=
  h.in_arc (h.foot q g) (h.marker_pos hq) (zone.inside (h.dy hq) hg)

variable [Lens.Theory]

/-- Scan with the axial coordinates set to zero: read pinned
signatures this way instead of needing a single label motion for
all the different axial lifts through the poses. -/
private theorem scan [GenericTheory] (hg : g ∈ (S).zone) {z : K → K4 × K} (hz : Arc z)
    (rgn : ∀ t ∈ delta, z t ∈ R ×ˢ disc (A - r + ζ) g) :
    Arc (fun t => (S).sig (z t).1 (z t).2) ∧
    Arc (fun t => (S).light (z t).1 (z t).2) ∧
    ∀ s, Arc (fun t => (S).brake s (z t).1 (z t).2) := by
  let v (t) : View :=
    ⟨leg a e, ![0, 0, (z t).1 2, lifted a n (z t).1 + (z t).2]⟩
  have dx t ht : High (X + 100 * d) ((v t).x - x) := h.depth (q := (z t).1) (rgn t ht).1
  have dy t (ht : t ∈ delta) : High (100 * d) ((v t).Y - (Y + g)) := by
    change High _ ((lifted a n (z t).1 + (z t).2) - _)
    rw [add_sub_add_comm]
    exact (h.angle (rgn t ht).1).add (disc_anti h.gap (rgn t ht).2)
  have vy t ht : (v t).Y ∈ Armor.arc a e 4 :=
    zone.probe (h.dy (rgn t ht).1) hg (disc_anti h.gap' (rgn t ht).2)
  have sc : Scan a e X v := by
    refine h.peak.scan h.toGauge (fun _ _ => rfl)
      (fun _ ht => arc_mono (vy _ ht) (by norm_num)) dx ⟨?_, ?_⟩
    · apply arc_pi_iff.mpr
      intro i
      fin_cases i
      · exact Arc.const 0
      · exact Arc.const 0
      · exact hz.fst.apply 2
      · exact ((hz.fst.apply 3).add (.const _)).add hz.snd
    · intro t ht
      apply high_pi_iff.mpr
      intro i
      fin_cases i
      · change High _ ((0 : K) - 0)
        rw [sub_self]; exact .zero
      · change High _ ((0 : K) - 0)
        rw [sub_self]; exact .zero
      · exact ((dx t ht).sub_trans (dx _ zero_mem_delta).sub_symm).mono
          (by rarith [h.radial_pos])
      · exact (dy t ht).sub_trans (dy _ zero_mem_delta).sub_symm
  have ad t (ht : t ∈ delta) := h.at_addr (sc.span ht) (sc.leg ht)
  have pin t : Foot a e (v t).x (v t).Y ((S).pin (z t).1 (z t).2) :=
    h.foot (z t).1 (z t).2
  have vis t ht : Vis a P (addr a e (v t)) :=
    h.in_arc (ad t ht) (h.marker_pos (q := (z t).1) (rgn t ht).1) (vy t ht)
  refine ⟨(h.trace sc vis).congr ?_, (sc.paint h.toGauge .light).congr ?_,
    fun s => (sc.paint h.toGauge (stopColor s)).congr ?_⟩
  · exact fun t ht => h.same (ad t ht) (pin t) (sc.quiet ht) (vis t ht) 0 0
  · intro t ht
    dsimp only
    rw [show _ = _ from ad t ht]
    exact (h.light_eq (pin t) 0).symm
  · intro t ht
    dsimp only
    rw [show _ = _ from ad t ht]
    exact (h.stop_eq (pin t) ((vis t ht).copy ((ad t ht).pair_eq (pin t))) 0 s).symm

section
omit [Lens.Theory] [ArcTheory]

private theorem pin_lifts : Lifts (Function.uncurry (S).pin) := by
  have x₀ : Lifts (fun z : K4 × K => z.1 2) := LiftsOn.id.fst.apply 2
  have y₀ : Lifts (fun z : K4 × K => lifted a n z.1 + z.2) :=
    ((LiftsOn.id.fst.apply 3).add (.const _)).add LiftsOn.id.snd
  apply LiftsOn.pair
  · refine LiftsOn.pi ?_
    intro i; fin_cases i
    · exact LiftsOn.const 0
    · exact LiftsOn.const 0
    · exact ((LiftsOn.const _).add (x₀.div (.const _) (fun _ _ => h.axis.ne'))).neg
  · exact (y₀.sub (.const _)).mul ((LiftsOn.const _).div
      ((LiftsOn.const _).mul (h.lifts.comp x₀ (Set.mapsTo_univ ..)))
      (fun _ _ => mul_ne_zero h.axis.ne' (h.nz _)))

private theorem orientation_pos (q) :
    0 < (S).orient.sign * (S).tick q := by
  have g : 0 < (drum a).gain (q 2) := by
    rw [h.gain]
    exact lt_of_lt_of_le (by norm_num) (h.cut.range _).1
  change 0 < (orientation e).sign * (Wing.sign e / _)
  rw [← mul_div_assoc]
  refine div_pos ?_ (mul_pos h.axis g)
  cases e
  · exact mul_pos one_pos one_pos
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos one_pos) (neg_neg_of_pos one_pos)

private theorem tick (q) : ExactPrice (-A) ((S).tick q) := by
  have k := (sign_exact e).mul (h.toll.ax.mul (h.vol (q 2))).inv
  rw [zero_add, add_zero, ← div_eq_mul_inv] at k
  exact k
end

private theorem read [GenericTheory] : (S).Read p c (A - r) ζ where
  zero := h.zero
  made := h.made
  smooth := h.smooth e
  axial k y := by funext g; dsimp [Sweep.pin, keel, lifted]; rw [k, y]
  affine q g := by
    dsimp only [keel]
    rw [add_zero]
    exact Drum.time_add ..
  lifts := h.pin_lifts.mono (Set.subset_univ _)
  orient _ := h.orientation_pos _
  charge hq hg := by
    obtain ⟨k, s⟩ := h.toll.rate (h.launch hq hg)
    exact ⟨k, by rw [show -(A - r) = -A + r from by ring]; exact (h.tick _).mul s⟩
  trace := h.scan

/-! ## Docking -/

omit [Lens.Theory] [ArcTheory] in
private theorem route (hq : q ∈ R) :
    ∃ l, level b l = q 2 ∧
      ∀ g, (frame a e (l, (S).time q g)).cart b = (b).pocketChart (move b q g) := by
  let v := seat a e n q
  let z := addr a e v
  have f : frame a e z = v := h.frame_addr (h.span hq) rfl
  have l : level b z.1 = q 2 := (congrArg View.x f).trans seat_x
  refine ⟨z.1, l, fun g => ?_⟩
  have bend₀ : frame a e (z.1, (S).time q g) =
      (frame a e z).bend b (frame a e (z.1, (S).time q g)).Y :=
    (h.circuit e).frame_bend (show (frame a e z).Span j by rw [f]; exact h.span hq) _
  have foot : Foot a e (q 2) (v.Y + g) (z.1, (S).time q g) := Foot.line l _
  have L := h.strip hq
  rw [bend₀, f, h.y_eq foot, bend h.reg (show v.q ∈ _ from shift_mem L 0 0 n),
    add_sub_cancel_left]
  dsimp only [v, seat]
  rw [move_shift h.reg L _ _ h.kn]
  exact h.seat_cart e (band h.reg (move_mem h.reg L g)) h.kn

/- Return into the sweep from light at any label. -/

omit [Lens.Theory] [ArcTheory] in
private theorem return_to (hq : q ∈ R) {i : K} {z : Coord K}
    (xq : height a z = q 2) (hl : 0 < (a.half e i).light z) :
    ∃ g ∈ (S).zone, (S).time q g = z.2 := by
  let g := (frame a e z).Y - lifted a n q
  have p₀ : Foot a e (q 2) (lifted a n q + g) z := by
    rw [show _ + g = (frame a e z).Y from add_sub_cancel ..]
    rw [← xq]
    exact h.toReef.foot e z
  exact ⟨g, zone.back (h.dy hq) (h.short p₀ hl) (by rw [sub_self]; exact .zero), p₀.t_eq.symm⟩

private theorem dock (hq : q ∈ R) (s : Sky) :
    ∃ l, (S).Dock b ((stave a.stave s).wing e) q l := by
  obtain ⟨l, x₀, run⟩ := h.route hq
  let z (g) := (l, (S).time q g)
  have f₀ g : Foot a e (q 2) (lifted a n q + g) (z g) := Foot.line x₀ _
  have v₀ g hg := (h.launch hq hg).copy ((h.foot q g).pair_eq (f₀ g))
  let z' g := rig s e (z g)
  have f g : Foot a e (q 2) (lifted a n q + g) (z' g) := (f₀ g).rig s
  have v g hg := (h.launch hq hg).copy ((h.foot q g).pair_eq (f g))
  have wt := h.water hq
  have sg g hg := h.same (f g) (h.foot q g) wt.quiet (v g hg) (s 2) 0
  refine ⟨(z' 0).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact (h.aboard s e (v₀ g hg) (wt.still (f₀ g).x_eq _)).trans (run g)
  · exact fun hg => congrArg Prod.fst (sg _ hg)
  · exact fun hg => congrArg Prod.snd (sg _ hg)
  · intro g hg t
    exact (h.stop_eq (f g) (v g hg) _ t).trans
      (h.stop_eq (h.foot q g) (h.launch hq hg) 0 t).symm
  · intro g _
    exact (h.light_eq (f g) (s 2)).trans (h.light_eq (h.foot q g) 0).symm
  · intro t hl
    exact h.return_to (z := ((z' 0).1, t)) (i := s 2) hq (f 0).x_eq hl
  · intro c hc hl
    change atSea a e s c = atSea a e s (z' 0) at hc
    have cp := congrArg (wind s).pos hc
    simp only [atSea, Iso.pos_pos_symm] at cp
    have vc := h.lit (e := e) (i := s 2) hl
    have ec := (h.groom e (s 2)).echo
      (.inl (h.vis_iff.mp vc)) (.inl (h.vis_iff.mp (v 0 h.zero))) cp
    change (a.half e (s 2)).light c = (a.half e (s 2)).light (z' 0)
    refine (ec.light c.2).trans ?_
    rw [ec.snd]

omit [Lens.Theory] [ArcTheory] in
private theorem radius' (hg : g ∈ (S).zone) : |g| ≤ 20 * (b).a :=
  h.radius (arc_mono h.arc (by norm_num)) (arc_mono (zone.iff_arc.mp hg) (by norm_num))

private theorem board [GenericTheory] {B : Type} (skies : B → Sky) :
    (S).Aboard j w (fun i => (stave a.stave (skies i)).wing e) p c (A - r) ζ d where
  toRead := h.read
  width := h.width_ok
  radial := by rarith [h.width_ok, h.radial_pos, h.rad]
  angular := h.width_ok.trans h.angular
  gap := h.gap
  price hg :=
    (((Price.ofNat 20).mul h.toll.ax.price).mono (by rarith [h.toll.pos])).of_abs_le
      ((h.radius' hg).trans (le_abs_self _))
  size := h.radius'
  strip := fun _ hq => h.strip (h.backwater hq)
  dock hq _ := h.dock (h.backwater hq) _
  interior := fun {q g} hq _ hl _ dh =>
    zone.back (h.dy (h.backwater hq)) (h.short (h.foot q g) (i := 0) hl) (disc_anti h.gap' dh)
  bounds := by
    intro q hq _
    obtain ⟨l, r⟩ := h.bounds (h.launch (h.backwater hq) h.zero)
    rw [(h.foot q 0).x_eq] at l r
    exact ⟨l, by karith [l, r, h.depthBase]⟩
  short := by
    intro q _ hl
    have f := h.foot q 0
    rw [add_zero] at f
    exact h.shortened (i := 0) h.kn f hl
  turns := by
    intro q g hq hg _ _ clr k
    have rgn := h.backwater hq
    have v := h.launch rgn hg
    refine h.turns h.kn (h.span rgn) ?_
    have t : (S).time q 0 = time a e (q 2) (lifted a n q) :=
      congrArg (time a e (q 2)) (add_zero _)
    rcases clr with ⟨le, l⟩ | ⟨le, l⟩
    · exact .inl ⟨h.brake_minus (e := e) (i := 0) v l, le.trans_eq t⟩
    · exact .inr ⟨t.symm.trans_le le, h.brake_plus (e := e) (i := 0) v l⟩
end Ship

/-! ## Quiet criteria for windows -/

namespace License
variable [Lens.Theory] [ArcTheory] [GenericTheory] [TransferTheory] [FilterTheory] [SlideTheory]
variable (h : License a P dw)
include h

private theorem family {B : Type} (skies : B → Sky) (full : ∀ v, ∃ i, skies i = calm v) (e) :
    Echoes j a.b.slip (fun i => base a.b.nom (skies i))
      (fun i => (stave a.stave (skies i)).wing e) := by
  obtain ⟨A, ax⟩ := exists_exact h.axis.ne'
  obtain ⟨r, ⟨lo, hi⟩, rate⟩ := h.engine
  apply Sweep.echoes h.reg h.nonneg (A - r)
  intro made c ζ hc fee p window q hq i z lit pos
  have u : StillThrough a (2 * |q 2|) := by
    intro v y hy
    obtain ⟨k, eq⟩ := full v
    simpa only [eq, base_calm] using window.quiet hq y hy k
  change 0 < (a.half e (skies i 2)).light z at lit
  change atSea a e (skies i) z = _ at pos
  have v := h.lit lit
  obtain ⟨n, X, kn, pk, f⟩ := h.anchor (window.pocket hq) u v pos
  have floor := (h.bounds v).1.trans_eq f.x_eq
  have low := window.depth hq floor (h.shortened kn f lit)
  have rx : X + ζ ≤ p.r := by rarith [pk.price.price.le low]
  suffices hs : Ship a P dw e n (q 2) (lifted a n q) X A r c ζ p from ⟨_, hs.board skies⟩
  have nn := h.nonneg
  change c + 1000 * d ≤ ζ at fee
  exact {
    toLicense := h
    toll := ⟨ax, lo, hi, rate e 0⟩
    kn := kn
    peak := pk
    arc := h.short f lit
    marker := by rw [← f.x_eq]; exact h.mark lit
    cost := hc
    fee := fee
    rad := rx
    angular := window.angle
    depth ht :=
      High.sub_trans (disc_anti (by change _ ≤ p.r - c; rarith [fee, nn, rx]) ht.1)
        (High.sub_symm (disc_anti (by rarith [fee, nn, rx, hc]) hq.1))
    angle ht := by
      rw [lifted, lifted, add_sub_add_right_eq_sub]
      exact High.sub_trans (disc_anti (by change _ ≤ p.s - c; rarith [fee, nn, window.angle]) ht.2)
        (High.sub_symm (disc_anti (by rarith [fee, nn, window.angle, hc]) hq.2))
    made := by
      obtain ⟨k, eq⟩ := full 0
      simpa only [eq, stave_calm] using made k
  }

theorem echoes (e) : Echoes j a.b.slip (base a.b.nom)
    (fun s => (stave a.stave s).wing e) :=
  h.family id (fun _ => ⟨_, rfl⟩) e

theorem bare_walk (e) : Echoes j a.b.slip a.b.nom (wing a e) := by
  simpa only [base_calm, stave_calm] using h.family calm (fun _ => ⟨_, rfl⟩) e

end License

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
