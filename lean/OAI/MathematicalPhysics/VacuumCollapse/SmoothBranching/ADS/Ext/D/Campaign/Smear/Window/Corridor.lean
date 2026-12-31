module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesStaff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Level geometry for short radial evolution

Here we build the corridor toolkit:

* `hood` and `patch` for testing widths (in pocket and Cartesian
  coordinates respectively).
* `primitive`, with its regularity preservation theorem
  `Good.reg_primitive` and width and price estimates.
* Taper weights and extension by zero; in particular
  `Good.extend_uniform`.
* `Good.short`: level coordinates fit the geometry, including the
  budget for paths and the tangential width tests.
* `Sound.sector`: noncharacteristic level sets for the evolution,
  from a cheap pocket metric comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear.Window

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RealArith

open ZoomCalc T.Glide EE.Spot
open scoped Matrix

/-!
## Boxes and regularity for radial evolution

We move back and forth between width tests in pocket coordinates
and Cartesian arcs.
-/

section

variable [Zoom] {w : Window} (h : w.Good)

def levels (w : Window) : Set K :=
  {s | Fuzzy w.l s ∧ Fuzzy s w.u}

def room (w : Window) : Set K4 :=
  {p | p 2 ∈ w.levels}

def rate (s : K) := Classical.epsilon (ExactPrice · s)

def cost (w : Window) (p : K4) := w.widths (rate (p 2))

def hood (w : Window) (p : K4) := box (w.cost p) p

def patch (w : Window) (p : K4) := w.b.pocketChart '' w.hood p

def cloud (w : Window) (v : K) (p : K4) := disc w.mv v ×ˢ w.patch p

variable {x p q : K4} {s s' : K} {d : ℝ}

theorem pos_low (g : Pos d s) : Low d s := by
  simpa only [inv_inv, neg_neg] using g.inv.inv (inv_ne_zero g.pos.ne')

namespace Good

/-! ### On levels -/

include h

theorem positive (hs : s ∈ w.levels) : 0 < s := hs.1.pos h.pos

theorem exact (hs : s ∈ w.levels) : ExactPrice (rate s) s :=
  Classical.epsilon_spec (exists_exact (h.positive hs).ne')

theorem anti (hs : s ∈ w.levels) (hs' : s' ∈ w.levels) (a : Fuzzy s s') : rate s' ≤ rate s :=
  (h.exact hs').price.le (a.low (h.positive hs).le (h.exact hs).low)

theorem mem (hs : s ∈ w.levels) : rate s ∈ w.range :=
  ⟨h.price_u.price.le (hs.2.low (h.positive hs).le (h.exact hs).low),
    (h.exact hs).price.le (hs.1.low h.pos.le h.price_l.low)⟩

theorem u_mem : w.u ∈ w.levels := ⟨.of_le h.order, .refl _⟩

theorem l_mem : w.l ∈ w.levels := ⟨.refl _, .of_le h.order⟩

theorem lower (hd : d ∈ w.range) : 1000000 * w.fee ≤ d := by
  obtain ⟨a, b, c, _⟩ := h.chain d hd
  rarith [a, b, c, h.fee_pos]

theorem upper (hd : d ∈ w.range) : d + w.fee ≤ w.width := by
  have c := h.chain d hd
  rarith [c.2.2.2.1, c.2.2.2.2]

theorem cash : 1000000 * w.fee ≤ w.width := by
  have m := h.mem h.u_mem
  rarith [h.lower m, h.upper m, h.fee_pos]

theorem tiny (hs : s ∈ w.levels) : High (100 * w.fee) s :=
  (h.exact hs).price.high (by rarith [h.lower (h.mem hs), h.fee_pos])

theorem small {s : K} (t : High (w.fee / 100) s) : |s| ≤ w.b.a * w.b.quiet / 2 := by
  rw [le_div_iff₀ (by norm_num : (0 : K) < 2), mul_two]
  have r := ((t.abs.add t.abs).mono (by rarith [h.fee_pos])).abs_lt
      ((pos_low h.regular.a).mul (pos_low h.regular.quiet))
  rw [abs_of_pos (mul_pos h.regular.a.pos h.regular.quiet.pos)] at r
  exact (le_abs_self _).trans r.le

theorem tube (hx : x ∈ w.zone) : x ∈ w.b.tube :=
  Door.tube h.regular (h.small ((h.tiny hx).mono (by rarith [h.fee_pos])))

theorem band (hp : p ∈ w.room) : p ∈ w.b.pocketBand :=
  Door.band h.regular (h.small ((h.tiny hp).mono (by rarith [h.fee_pos])))

theorem chart_level (hp : p ∈ w.room) : w.b.level (w.b.pocketChart p) = p 2 :=
  Door.level_chart h.regular (h.band hp)

theorem zone_of (hp : p ∈ w.room) : w.b.pocketChart p ∈ w.zone := by
  show w.b.level _ ∈ w.levels
  rw [h.chart_level hp]; exact hp

theorem of_zone (hp : p ∈ w.b.pocketBand) (hz : w.b.pocketChart p ∈ w.zone) : p ∈ w.room := by
  show p 2 ∈ w.levels
  rw [← Door.level_chart h.regular hp]
  exact hz

theorem pocket (hx : x ∈ w.zone) : ∃ p ∈ w.room, w.b.pocketChart p = x := by
  obtain ⟨p, hp, rfl⟩ := Door.exists_pocket h.regular (h.tube hx)
  exact ⟨p, h.of_zone hp hx, rfl⟩

theorem adjust (hs : s ∈ w.levels) (l : Low d s) (f : High d (s' - s)) :
    Fuzzy s s' ∧ Fuzzy s' s ∧ s' ∈ w.levels ∧ rate s' = rate s := by
  have a := (Fuzzy.refl s).perturb_right l f
  have b := (Fuzzy.refl s).perturb l f
  have c : s' ∈ w.levels := ⟨hs.1.trans a, b.trans hs.2⟩
  exact ⟨a, b, c, (h.anti hs c a).antisymm (h.anti c hs b)⟩

theorem wide_fuzzy {y} (hx : x ∈ w.zone) (hy : y ∈ disc w.width x) :
    Fuzzy (w.b.level x) (w.b.level y) ∧
      Fuzzy (w.b.level y) (w.b.level x) ∧ y ∈ w.zone :=
  let ⟨a, b, c, _⟩ := h.adjust hx (h.exact hx).low
    (Door.high_level h.regular ((mem_disc.mp hy).mono
      (by rarith [h.upper (h.mem hx), h.fee_pos])))
  ⟨a, b, c⟩

theorem wide (hx : x ∈ w.zone) : disc w.width x ⊆ w.zone :=
  fun _ hy => (h.wide_fuzzy hx hy).2.2

/-! ### Widths -/

theorem charge (hp : p ∈ w.room) (i) :
    10 * w.fee ≤ w.cost p i ∧ w.cost p i ≤ w.width - w.fee := by
  obtain ⟨a, b, c, d, e⟩ := h.chain _ (h.mem hp)
  have y : w.my (rate (p 2)) ≤ w.mx (rate (p 2)) := by rarith [h.fee_pos, c, d]
  fin_cases i
  · exact ⟨a, b.trans (y.trans e)⟩
  · exact ⟨a, b.trans (y.trans e)⟩
  · exact ⟨(a.trans b).trans y, e⟩
  · exact ⟨a.trans b, y.trans e⟩

theorem around (hp : p ∈ w.room) (hq : q ∈ w.hood p) :
    Fuzzy (p 2) (q 2) ∧ Fuzzy (q 2) (p 2) ∧ q ∈ w.room ∧ rate (q 2) = rate (p 2) :=
  h.adjust hp (h.exact hp).low
    ((mem_box.mp hq 2).mono (h.chain _ (h.mem hp)).2.2.2.1)

theorem inside (hp : p ∈ w.room) : w.hood p ⊆ w.room :=
  fun _ hq => (h.around hp hq).2.2.1

theorem hood_eq (hp : p ∈ w.room) (hq : q ∈ w.hood p) : w.hood q = w.hood p := by
  rw [hood, cost, (h.around hp hq).2.2.2]
  exact box_eq hq

theorem patch_eq (hp : p ∈ w.room) (hq : q ∈ w.hood p) : w.patch q = w.patch p := by
  rw [patch, h.hood_eq hp hq]; rfl

theorem patch_sub (hp : p ∈ w.room) : w.patch p ⊆ w.zone := by
  rintro _ ⟨q, hq, rfl⟩
  exact h.zone_of (h.inside hp hq)

theorem box_inside (hp : p ∈ w.b.pocketBand) (hz : w.b.pocketChart p ∈ w.zone)
    (e : ExactPrice d (p 2)) :
    ∀ q ∈ box (w.widths d) p, q ∈ w.b.pocketBand ∧ w.b.pocketChart q ∈ w.zone := by
  have u := h.of_zone hp hz
  rw [e.uniq (h.exact u)]
  intro q hq
  exact ⟨h.band (h.inside u hq), h.zone_of (h.inside u hq)⟩

theorem box_outside {r : Fin 4 → ℝ} (_hp : p ∈ w.b.pocketBand) (hz : w.b.pocketChart p ∉ w.zone)
    (l : Low (r 2) (p 2) ∨ w.dl ≤ r 2) :
    ∀ q ∈ box r p, q ∈ w.b.pocketBand → w.b.pocketChart q ∉ w.zone := by
  intro q hq qb qz
  have g := h.of_zone qb qz
  have a := mem_box.mp hq 2
  have b : Low (r 2) (q 2) :=
    l.elim (fun t => by simpa using t.add a) (fun t =>
      (h.exact g).low.mono ((h.mem g).2.trans t))
  exact hz (h.zone_of (h.adjust g b a.sub_symm).2.2.1)

theorem hood_sub (hp : p ∈ w.room) : w.hood p ⊆ disc (10 * w.fee) p :=
  fun _ hq => high_pi_iff.mpr (fun i => (mem_box.mp hq i).mono (h.charge hp i).1)

theorem room_wide (hp : p ∈ w.room) : disc (w.width - w.fee) p ⊆ w.room :=
  (disc_subset_box (fun i => (h.charge hp i).2)).trans (h.inside hp)

end Good

theorem center (p : K4) : w.b.pocketChart p ∈ w.patch p := ⟨p, mem_box_self, rfl⟩

/-- The Cartesian inverse on a single branch near a chamber point. -/
structure Branch (w : Window) (p : K4) (i : K4 → K4) : Prop where
  hol : Hol i (disc (w.fee / 25) (w.b.pocketChart p))
  near : Set.MapsTo i (disc (w.fee / 25) (w.b.pocketChart p)) (disc (w.fee / 100) p)
  left : Set.LeftInvOn i w.b.pocketChart (disc (w.fee / 25) p)
  right : Set.RightInvOn i w.b.pocketChart (disc (w.fee / 25) (w.b.pocketChart p))

variable [ArcTheory]

namespace Good

include h

theorem chart : ShiftRate (w.fee / 100) w.b.pocketBand w.b.pocketChart :=
  (Geo.Spring.chart h.regular).mono (by rarith [h.fee_pos])

theorem branch (hp : p ∈ w.room) : ∃ i, Branch w p i := by
  have d : High (10 * (w.fee / 10000)) (p 2) := (h.tiny hp).mono (by rarith [h.fee_pos])
  have j := Geo.Spring.branch h.regular d
  rw [show 400 * (w.fee / 10000) = w.fee / 25 by rarith,
    show 100 * (w.fee / 10000) = w.fee / 100 by rarith] at j
  obtain ⟨i, m, n, l, r⟩ := j
  exact ⟨i, m, n, l, r⟩

theorem unpocket : LiftsOn w.b.unpocket Set.univ :=
  (Geo.Spring.unpocket h.regular).lifts

theorem hol_chart (hp : p ∈ w.room) : Hol w.b.pocketChart (w.hood p) :=
  (h.chart.hol _ (h.band hp)).mono ((h.hood_sub hp).trans (disc_anti (by rarith [h.fee_pos])))

end Good

theorem shrink {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {c : X} {r t : ℝ} {f : X → X}
    (g : Hol f (disc r c)) (k : ∀ y ∈ disc r c, Price 0 (f y - f c)) (l : r ≤ d) (m : t ≤ d - r) :
    Set.MapsTo f (disc d c) (disc t (f c)) := by
  intro y hy
  have a := (g.sub (Hol.const (f c))).high_sub_disc k (disc_anti l hy) mem_disc_self hy
  rw [sub_self, sub_zero, zero_add] at a
  exact a.mono m

namespace Good

include h

theorem patch_near (hp : p ∈ w.room) : w.patch p ⊆ disc (9 * w.fee) (w.b.pocketChart p) := by
  rintro _ ⟨q, hq, rfl⟩
  have b := h.band hp
  exact shrink (h.chart.hol _ b) (fun y hy => (h.chart.diff _ b y hy).price)
    (by rarith [h.fee_pos]) (by rarith [h.fee_pos]) (h.hood_sub hp hq)

theorem disc_patch (hp : p ∈ w.room) : disc w.width (w.b.pocketChart p) ⊆ w.patch p := by
  obtain ⟨i, g⟩ := h.branch hp
  intro x hx
  have a : w.fee / 25 ≤ w.width := by rarith [h.cash, h.fee_pos]

  refine ⟨i x, disc_subset_box (fun j => (h.charge hp j).2) ?_, g.right (disc_anti a hx)⟩
  have c := g.left mem_disc_self
  have b := shrink (t := w.width - w.fee) g.hol (fun y hy => by
      rw [c]
      exact (mem_disc.mp (g.near hy)).price.mono (by rarith [h.fee_pos]))
    a (by rarith [h.fee_pos]) hx
  rwa [c] at b

theorem patch_wide (hp : p ∈ w.room) (hx : x ∈ w.patch p) : disc w.width x ⊆ w.patch p := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [← h.patch_eq hp hq]
  exact h.disc_patch (h.inside hp hq)

theorem cloud_wide (hp : p ∈ w.room) {v z} (hz : z ∈ w.cloud v p) :
    disc w.width z ⊆ w.cloud v p := by
  rw [disc_prod]
  exact Set.prod_mono ((disc_anti h.mv).trans (disc_subset hz.1)) (h.patch_wide hp hz.2)

variable {g : Bed}

omit [ArcTheory] in
theorem hood_wx : w.HasWx g ↔
    ∀ p ∈ w.room, ∀ v,
      Hol (fun z : K × K4 => g z.1 (w.b.pocketChart z.2)) (disc w.mv v ×ˢ w.hood p) := by
  refine ⟨fun f p hp v => f v p (h.band hp) (h.zone_of hp) _ (h.exact hp), ?_⟩
  intro f v p hp hz d e
  have u := h.of_zone hp hz
  rw [e.uniq (h.exact u)]
  exact f p u v

theorem wx : w.HasWx g ↔
    ∀ p ∈ w.room, ∀ v, Hol (Function.uncurry g) (w.cloud v p) := by
  rw [h.hood_wx]
  constructor
  · intro f p hp v
    obtain ⟨i, t⟩ := h.branch hp
    have r : w.fee / 25 ≤ 9 * w.fee := by rarith [h.fee_pos]
    have k := (h.patch_near hp).trans (disc_anti r)
    have j : Hol (fun z : K × K4 => i z.2) (w.cloud v p) :=
      t.hol.comp Hol.id.snd (fun _ hz => k hz.2)
    refine ((f p hp v).comp (Hol.id.fst.pair j) ?_).congr (fun z hz =>
      congrArg (g z.1) (t.right (k hz.2)))
    rintro ⟨a, b⟩ ⟨ha, q, hq, hb⟩
    change w.b.pocketChart q = b at hb
    subst b
    refine ⟨ha, ?_⟩
    change i (w.b.pocketChart q) ∈ _
    rwa [t.left (disc_anti (by rarith [h.fee_pos]) (h.hood_sub hp hq))]
  · intro f p hp v
    exact (f p hp v).comp (Hol.id.fst.pair ((h.hol_chart hp).comp Hol.id.snd (fun _ hz => hz.2)))
      (fun _ hz => ⟨hz.1, _, hz.2, rfl⟩)

theorem hol (f : w.HasWx g) (hx : x ∈ w.zone) (v) :
    Hol (Function.uncurry g) (disc w.width (v, x)) := by
  obtain ⟨p, hp, rfl⟩ := h.pocket hx
  exact (h.wx.mp f p hp v).mono (h.cloud_wide hp ⟨mem_disc_self, center p⟩)

theorem hol_patch (f : w.HasWx g) (hp : p ∈ w.room) (v) : Hol (g v) (w.patch p) :=
  (h.wx.mp f p hp v).comp ((Hol.const v).pair Hol.id) (fun _ hz => ⟨mem_disc_self, hz⟩)

theorem hol_disc (f : w.HasWx g) (hx : x ∈ w.zone) (v) : Hol (g v) (disc w.width x) := by
  obtain ⟨p, hp, rfl⟩ := h.pocket hx
  exact (h.hol_patch f hp v).mono (h.disc_patch hp)

theorem hol_at (f : w.HasWx g) (hx : x ∈ w.zone) (v) : HolAt (g v) x :=
  ⟨_, h.hol_disc f hx v⟩

theorem cart : w.Sound (fun _ => w.b.gCart) where
  wx := h.wx.mpr fun p hp _ =>
    (h.regular.cart_reg.hol _ (h.tube (h.zone_of hp))).comp Hol.id.snd (fun _ hz =>
      disc_anti (by rarith [h.fee_pos]) (h.patch_near hp hz.2))
  symm _ _ hx := h.regular.cart_symm (h.tube hx)
  lifts := h.regular.cart_reg.lifts.comp LiftsOn.id.snd (fun _ hz => h.tube hz.2)
  close _ _ _ := by rw [sub_self]; exact Price.zero

open Ultra

theorem reader [Geo.Locate] :
    ∃ r : Hy ((Fin 4 → ℝ) → (Fin 4 → ℝ)), ∀ x ∈ w.zone,
      ∀ {a : Hy (Fin 4 → ℝ)}, Reads x a → ∃ p ∈ w.room, w.b.pocketChart p = x ∧ Reads p (r a) := by
  obtain ⟨f, hf⟩ := h.regular.toRegular.exists_reader
  obtain ⟨u, hu⟩ := h.unpocket
  refine ⟨u ∘ f, ?_⟩
  intro x hx a ha
  obtain ⟨q, hq, rfl, y⟩ := hf x (h.tube hx) ha
  have c := h.regular.pocket_unpocket q
  have m : w.b.pocketChart (w.b.unpocket q) = w.b.chart q := congrArg w.b.chart c
  have b : w.b.pocket (w.b.unpocket q) ∈ w.b.band := by rwa [c]
  exact ⟨_, h.of_zone b (m.symm ▸ hx), m, hu (Set.mem_univ _) y⟩

end Good

end

/-!
## Integration down a radial coordinate line

The primitive used in the sweep, with width propagation: on the way
up for integration, the allowed widths are nonincreasing in price,
i.e. the boxes only get bigger, in each coordinate.
-/

section

variable [Zoom] {w : Window} (h : w.Good)

/-- Move in pocket coordinates to level s. -/
def row (p : K4) (s : K) : K4 := fun i => if i = 2 then s else p i

variable {p x : K4} {s : K}

theorem row_self (p : K4) : row p (p 2) = p := by
  ext i; unfold row; split <;> simp_all

theorem row_row (p : K4) (t s : K) : row (row p t) s = row p s := by
  ext i; unfold row; split <;> rfl

theorem row_room (p : K4) (hs : s ∈ w.levels) : row p s ∈ w.room := hs

section
variable (w)

def seat (x : K4) :=
  Classical.epsilon fun p => p ∈ w.b.pocketBand ∧ w.b.pocketChart p = x

/-- Move to another level on the coordinate line. -/
def warp (x : K4) (s : K) := w.b.pocketChart (row (w.seat x) s)

def primitive (f : Bed) : Bed :=
  fun v x => ∫ᶻ s in w.u..w.b.level x, f v (w.warp x s)

end

namespace Good

include h

theorem sits (hx : x ∈ w.zone) : w.seat x ∈ w.room ∧ w.b.pocketChart (w.seat x) = x := by
  have a := Classical.epsilon_spec (Door.exists_pocket h.regular (h.tube hx))
  exact ⟨h.of_zone a.1 (a.2.symm ▸ hx), a.2⟩
theorem sits_two (hx : x ∈ w.zone) : w.seat x 2 = w.b.level x := by
  rw [← h.chart_level (h.sits hx).1, (h.sits hx).2]

theorem warp_self (hx : x ∈ w.zone) : w.warp x (w.b.level x) = x := by
  rw [warp, ← h.sits_two hx, row_self]
  exact (h.sits hx).2

theorem warp_zone (hs : s ∈ w.levels) : w.warp x s ∈ w.zone :=
  h.zone_of (row_room _ hs)

theorem warp_level (hs : s ∈ w.levels) : w.b.level (w.warp x s) = s :=
  h.chart_level (row_room (w.seat x) hs)

theorem warp_chart (hp : p ∈ w.room) (hs : s ∈ w.levels) :
    w.warp (w.b.pocketChart p) s = w.b.pocketChart (row p s) := by
  obtain ⟨hq, e⟩ := h.sits (h.zone_of hp)
  have b {p} (hp : p ∈ w.room) : w.b.pocket p ∈ w.b.band := h.band hp
  have d := (h.regular.chart_eq (b hq) (b hp)).mp e
  refine (h.regular.chart_eq (b (row_room _ hs)) (b (row_room _ hs))).mpr
    ⟨d.1, d.2.1, sub_self _, d.2.2.2⟩

theorem warp_warp {t} (ht : t ∈ w.levels) (hs : s ∈ w.levels) :
    w.warp (w.warp x t) s = w.warp x s := by
  exact (h.warp_chart (row_room _ ht) hs).trans (congrArg _ (row_row _ _ _))

end Good

/-! ### Commutation with shifts -/

open Rotate

def Move (shifts : K → K → Prop) (i : Iso) (s : K) :=
  (s = 0 ∧ ∃ z, i = Iso.az 0 z) ∨ ∃ t, i = Iso.az t 0 ∧ shifts s t

variable {shifts : K → K → Prop} {i : Iso} {f : Bed}

theorem Move.az (m : Move shifts i s) : ∃ t z, i = Iso.az t z := by
  rcases m with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ <;> exact ⟨_, _, rfl⟩

theorem by_move {U} :
    Deck shifts U f ↔ ∀ {i s}, Move shifts i s → ∀ v x, x ∈ U →
      f (v + s) (i.pos x) = i.m * f v x * i.mᵀ := by
  constructor
  · intro d i s m v x hx
    rcases m with ⟨rfl, z, rfl⟩ | ⟨t, rfl, m⟩
    · rw [Iso.m_az, Iso.azMat_eq_rotM, Iso.pos_az_rot, add_zero, d.axial v x hx]
    · rw [Iso.m_az, Iso.azMat_zero, Iso.pos_az_shift, d.period v x hx s t m,
        Matrix.transpose_one, one_mul, mul_one]
  · intro d
    constructor
    · intro v x hx s t m
      rw [← Iso.pos_az_shift, d (Or.inr ⟨t, rfl, m⟩) v x hx, Iso.m_az, Iso.azMat_zero,
        Matrix.transpose_one, one_mul, mul_one]
    · intro v x hx z
      simpa only [add_zero, Iso.pos_az_rot, Iso.m_az, Iso.azMat_eq_rotM] using
        d (Or.inl ⟨rfl, z, rfl⟩) v x hx

namespace Good

include h

theorem move_level (m : Move shifts i s) : w.b.level (i.pos x) = w.b.level x := by
  obtain ⟨t, z, rfl⟩ := m.az
  rw [Ann.level, Iso.pos_az_eq, h.regular.pitch_time, h.regular.pitch_rot]; rfl

theorem move_zone (m : Move shifts i s) : i.pos x ∈ w.zone ↔ x ∈ w.zone := by
  show w.b.level (i.pos x) ∈ w.levels ↔ _
  rw [h.move_level m]; rfl

omit h in
private theorem pocket_row_slide {t z : K} {q}
    (a : w.b.pocket q = slide t z (w.b.pocket p)) :
    w.b.pocket (row q s) = slide t z (w.b.pocket (row p s)) := by
  ext j; fin_cases j
  · exact congrFun a 0
  · exact congrFun a 1
  · exact (add_zero _).symm
  · exact congrFun a 3

theorem move_warp {k} (m : Move shifts i k) (hx : x ∈ w.zone) (hs : s ∈ w.levels) :
    w.warp (i.pos x) s = i.pos (w.warp x s) := by
  obtain ⟨p, hp, rfl⟩ := h.pocket hx
  obtain ⟨t, z, rfl⟩ := m.az
  let q := w.b.unpocket (slide t z (w.b.pocket p))
  have a : w.b.pocket q = _ := h.regular.pocket_unpocket _
  have e : w.b.pocketChart q = (Iso.az t z).pos (w.b.pocketChart p) := by
    rw [Ann.pocketChart, Function.comp_apply, a, Iso.pos_az_eq]
    exact h.regular.chart_slide (h.band hp) t z
  have eq : q 2 = p 2 := by
    change w.b.x (w.b.atDepth (p 2) + 0) = p 2
    rw [add_zero, w.b.x_atDepth h.regular.a.pos.ne']
  have hq : q ∈ w.room := by
    show q 2 ∈ w.levels
    rw [eq]; exact hp
  rw [← e, h.warp_chart hp hs, h.warp_chart hq hs, Iso.pos_az_eq,
    Ann.pocketChart, Function.comp_apply, pocket_row_slide a]
  exact h.regular.chart_slide (h.band (row_room p hs)) t z

theorem near_level (hs : s ∈ w.levels) : NearZ s w.levels :=
  ⟨rate s, fun _ hy => (h.adjust hs (h.exact hs).low hy).2.2.1⟩

end Good

theorem row_dif : HasDifZ (row p) s 1 (Pi.single 2 1) := by
  rw [hasDifZ_pi_iff]
  intro i
  simp only [row, Pi.single_apply]
  split
  · exact HasDifZ.id
  · exact HasDifZ.const _

theorem row_lifts : LiftsOn (Function.uncurry row) Set.univ := by
  apply LiftsOn.pi
  intro i
  simp only [Function.uncurry, row]
  split
  · exact LiftsOn.id.snd
  · exact LiftsOn.id.fst.apply _

section
variable [ArcTheory]

namespace Good

include h

theorem chart_at (hp : p ∈ w.room) : HolAt w.b.pocketChart p :=
  ⟨_, h.chart.hol _ (h.band hp)⟩

theorem warp_dif (hx : x ∈ w.zone) :
    HasDifZ (w.warp x) (w.b.level x) 1 (w.n x) := by
  have a := row_room (w.seat x) hx
  refine (row_dif.comp (h.chart_at a)).congr_value ?_
  rw [← h.sits_two hx, row_self]; rfl

theorem move_n (m : Move shifts i s) (hx : x ∈ w.zone) :
    w.n (i.pos x) = i.m *ᵥ w.n x := by
  have a := h.warp_dif ((h.move_zone m).mpr hx)
  rw [h.move_level m] at a
  refine (a.congr (Filter.eventually_of_mem (mem_nhdsZ.mpr (h.near_level hx))
      (fun _ hs => h.move_warp m hx hs))).uniq ?_
  have b := ((HasDifZ.const i.m).mulVecZ (h.warp_dif hx)).add (HasDifZ.const i.a)
  rw [Matrix.zero_mulVec, zero_add, add_zero] at b
  exact b

omit [ArcTheory] in
theorem level_lifts : LiftsOn w.b.level Set.univ :=
  (LiftsOn.const w.b.a).mul (h.regular.pitch_lifts.sub (LiftsOn.const _))

open Ultra

variable [Geo.Locate]

theorem warp_lifts : LiftsOn (Function.uncurry w.warp) (w.zone ×ˢ w.levels) := by
  obtain ⟨r, hr⟩ := h.reader
  obtain ⟨u, hu⟩ := h.chart.lifts
  obtain ⟨q, hq⟩ := row_lifts
  refine ⟨fun z => u (q (r z.1, z.2)), ?_⟩
  rintro ⟨x, s⟩ ⟨hx, hs⟩ a ha
  obtain ⟨p, hp, rfl, v⟩ := hr x hx ha.fst
  rw [Function.uncurry, h.warp_chart hp hs]
  exact hu (h.band (row_room _ hs)) (hq (Set.mem_univ _) (v.pair ha.snd))

theorem integrand_lifts (g : w.Reg f) :
    LiftsOn (fun z : (K × K4) × K => f z.1.1 (w.warp z.1.2 z.2))
      ((Set.univ ×ˢ w.zone) ×ˢ w.levels) :=
  g.lifts.comp (LiftsOn.id.fst.fst.pair
    (h.warp_lifts.comp (LiftsOn.id.fst.snd.pair LiftsOn.id.snd)
      (fun _ hz => ⟨hz.1.2, hz.2⟩)))
    (fun _ hz => ⟨Set.mem_univ _, h.warp_zone hz.2⟩)

theorem local_lifts (g : w.Reg f) (v : K) (hx : x ∈ w.zone) :
    LiftsOn (fun s => f v (w.warp x s)) w.levels :=
  (h.integrand_lifts g).comp ((LiftsOn.const (v, x)).pair .id)
    (fun _ hs => ⟨⟨Set.mem_univ _, hx⟩, hs⟩)

end Good
end

/-! ### Primitive properties -/

variable {t : K}

theorem above (hs : s ∈ w.levels) (ht : t ∈ Set.uIcc w.u s) :
    Fuzzy s t ∧ t ∈ w.levels := by
  rcases Set.mem_uIcc.mp ht with ⟨a, b⟩ | ⟨a, b⟩
  · have r := hs.2.trans_right a
    exact ⟨r, hs.1.trans r, hs.2.trans_left b⟩
  · exact ⟨.of_le a, hs.1.trans_right a, .of_le b⟩

theorem across (hs : s ∈ w.levels) : (boxZ w.u s).set ⊆ w.levels := by
  rw [boxZ_set_k]; exact fun _ t => (above hs t).2

namespace Good

include h

theorem symm_primitive (g : w.Reg f) (v) (hx : x ∈ w.zone) : (w.primitive f v x).IsSymm := by
  let e := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K).toLinearMap
  change e (w.primitive f v x) = w.primitive f v x
  rw [primitive]
  rw [map_integralZ]
  exact integralZ_congr' (fun _ hs => g.symm v _ (h.warp_zone (across hx hs)))

theorem deck_primitive (d : Deck shifts w.zone f) : Deck shifts w.zone (w.primitive f) := by
  rw [by_move]
  intro i s m v x hx
  rw [primitive, primitive, h.move_level m]
  let e : KMat 4 4 →ₗ[K] KMat 4 4 :=
    { toFun := fun a => i.m * a * i.mᵀ
      map_add' := by intros; rw [mul_add, add_mul]
      map_smul' := fun c a => by rw [mul_smul_comm, smul_mul_assoc]; rfl }
  change _ = e _
  rw [map_integralZ]
  refine integralZ_congr' (fun t ht => ?_)
  have ht' := across hx ht
  rw [h.move_warp m hx ht']
  exact by_move.mp d m _ _ (h.warp_zone ht')

theorem zero_primitive (v) (hx : x ∈ w.zone)
    (e : ∀ y ∈ w.zone, Fuzzy (w.b.level x) (w.b.level y) → f v y = 0) :
    w.primitive f v x = 0 := by
  rw [primitive]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  rw [boxZ_set_k]
  intro s hs
  obtain ⟨a, b⟩ := above hx hs
  exact e _ (h.warp_zone b) (by rwa [h.warp_level b])

omit h in
theorem boxMap_k (a b t : K) : Cart.boxMap a b t = a + (b - a) * t := rfl

/-- Width propagation: for each fixed interpolation parameter, the box in
which we evaluate the integrand fits within the corresponding pocket box. -/
theorem hood_row (hp : p ∈ w.room) (ht : t ∈ unitZ.set) :
    let j : K4 → K4 := fun q => row q (Cart.boxMap w.u (q 2) t)
    j p ∈ w.room ∧ Set.MapsTo j (w.hood p) (w.hood (j p)) := by
  intro j
  have t0 : Price 0 t := by
    rw [unitZ_set_k] at ht
    exact Price.one.of_abs_le (by rw [abs_of_nonneg ht.1, abs_one]; exact ht.2)
  have e := Cart.mapsTo_boxMap w.u (p 2) ht
  rw [boxZ_set_k] at e
  obtain ⟨a, b⟩ := above hp e
  have r := h.anti hp b a
  have m (i) : w.cost (j p) i ≤ w.cost p i := by
    fin_cases i
    · exact h.mono_t (h.mem b) (h.mem hp) r
    · exact h.mono_t (h.mem b) (h.mem hp) r
    · exact h.mono_x (h.mem b) (h.mem hp) r
    · exact h.mono_y (h.mem b) (h.mem hp) r
  refine ⟨b, fun q hq => mem_box.mpr (fun i => (High.mono ?_ (m i)))⟩
  unfold j row
  split
  · subst i
    rw [boxMap_k, boxMap_k, add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right]
    simpa only [add_zero] using (mem_box.mp hq 2).mul_price t0
  · exact mem_box.mp hq i

omit h in
theorem row_arc {q : K → K4} (a : Arc q) (u t : K) :
    Arc (fun z => row (q z) (Cart.boxMap u (q z 2) t)) := by
  intro i
  simp only [row]
  split
  · exact (Arc.const u).add (((a.apply 2).sub (Arc.const u)).mul (Arc.const t))
  · exact a.apply i

variable [ArcTheory] [Geo.Locate] [IntegrationTheory]

theorem wx_primitive (g : w.Reg f) : w.HasWx (w.primitive f) := by
  rw [h.hood_wx]
  intro p hp v a ha hm
  let r z := w.b.pocketChart (a z).2
  have u z (hz : z ∈ delta) := h.inside hp (hm hz).2
  let F z s := f (a z).1 (w.warp (r z) s)
  refine (arc_boxZ (f := F) (Arc.const w.u) (ha.snd.apply 2) ?_ ?_).congr ?_
  · intro z hz
    exact (h.local_lifts g _ (h.zone_of (u z hz))).mono (across (u z hz))
  · intro t ht
    obtain ⟨e, m⟩ := h.hood_row hp ht
    refine ((h.hood_wx.mp g.wx _ e v).arc (ha.fst.pair (row_arc ha.snd w.u t))
      (fun _ hz => ⟨(hm hz).1, m (hm hz).2⟩)).congr ?_
    intro z hz
    exact congrArg (f (a z).1) (h.warp_chart (u z hz) (across (u z hz)
      (Cart.mapsTo_boxMap w.u ((a z).2 2) ht))).symm
  · intro z hz
    change _ = w.primitive f _ _
    rw [primitive, h.chart_level (u z hz)]

theorem reg_primitive (g : w.Reg f) : w.Reg (w.primitive f) where
  wx := h.wx_primitive g
  symm v _ hx := h.symm_primitive g v hx
  lifts := by
    unfold primitive Function.uncurry
    exact liftsOn_boxZ (f := fun (z : K × K4) s => f z.1 (w.warp z.2 s))
      (LiftsOn.const w.u) (h.level_lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _))
      ((h.integrand_lifts g).mono (fun _ hz => ⟨hz.1, across hz.1.2 hz.2⟩))

theorem pay_primitive [GenericAPI.BoundTheory] (g : w.Reg f) (v) (hx : x ∈ w.zone) (d)
    (e : ∀ y ∈ w.zone, Fuzzy (w.b.level x) (w.b.level y) → Price d (f v y)) :
    Price (w.du + d) (w.primitive f v x) := by
  have a := (h.local_lifts g v hx).mono (across hx)
  refine price_integralZ_finite ?_ a ?_
  · rw [boxZ_mass_k]
    exact ((h.exact hx).price.mono (h.mem hx).1).sub h.price_u.price
  · rw [boxZ_set_k]
    intro t ht
    obtain ⟨j, k⟩ := above hx ht
    exact e _ (h.warp_zone k) (by rwa [h.warp_level k])

theorem dif_primitive (g : w.Reg f) (v) (hx : x ∈ w.zone) :
    difZ (w.primitive f v) x (w.n x) = f v x := by
  have ho := h.hol_at (h.wx_primitive g) hx v
  have a : HasDifZ (fun s => w.primitive f v (w.warp x s)) (w.b.level x) 1
      (difZ (w.primitive f v) x (w.n x)) :=
    ((h.warp_dif hx).comp (by rwa [h.warp_self hx])).congr_value (by rw [h.warp_self hx])
  have b := hasDifZ_primitive (a := w.u) (h.local_lifts g v hx)
    (fun _ ht => (above hx ht).2) (h.near_level hx)
  rw [h.warp_self hx] at b
  refine (a.congr ?_).uniq b
  filter_upwards [mem_nhdsZ.mpr (h.near_level hx)] with t ht
  rw [primitive, h.warp_level ht]
  exact integralZ_congr' (fun _ hs => congrArg (f v) (h.warp_warp ht (across ht hs)))

end Good

end

/-!
## Taper and extension in level

Cutoffs respect widths since the depth test is always at least as
fine as the depth itself.
-/

section

variable [Zoom] {w : Window} (h : w.Good)

/-- A gap in the relative halo order. -/
def Gap (a b : K) := ¬Fuzzy b a

variable {a b c : K} {x p : K4} {shifts : K → K → Prop} {f g : Bed}

namespace Gap

theorem lt (m : Gap a b) : a < b := lt_of_not_ge (fun i => m (.of_le i))

theorem pos (m : Gap a b) (g : 0 < a) : 0 < b := g.trans m.lt

theorem fuzzy (m : Gap a b) : Fuzzy a b := .of_le m.lt.le

theorem early (m : Gap b c) (i : Fuzzy a b) : Gap a c := fun j => m (j.trans i)

theorem late (m : Gap a b) (i : Fuzzy b c) : Gap a c := fun j => m (i.trans j)

theorem trans (m : Gap a b) (n : Gap b c) : Gap a c := m.late n.fuzzy

theorem multiple (m : Gap a b) (p : 0 < a) :
    ∃ k : ℝ, 1 < k ∧ Gap (K.real k * a) b := by
  have n : ¬Fuzzy b (K.real 1 * a) := by rwa [map_one, one_mul]
  rw [Fuzzy.upper p.le one_ne_zero] at n
  push Not at n
  obtain ⟨e, he, j⟩ := n
  obtain ⟨k, i, u⟩ := exists_between (lt_add_of_pos_right 1 he)
  exact ⟨k, i, fun t => j.not_ge (t.lt_coeff p u).le⟩

theorem unit {k : ℝ} (p : 0 < a) (i : 1 < k) : Gap a (K.real k * a) := by
  intro t
  have e := t.coeff_lt p i
  rw [map_one, one_mul] at e
  exact (lt_irrefl _) e

theorem between (m : Gap a b) (p : 0 < a) : ∃ t, Gap a t ∧ Gap t b :=
  let ⟨_, i, n⟩ := m.multiple p; ⟨_, unit p i, n⟩

end Gap

/-- Weight on the level variable which can be used within width tests. -/
structure Weight (r : K → K) : Prop where
  price : ∀ s, Price 0 (r s)
  lifts : LiftsOn r Set.univ
  hol {s d} : 0 < s → Low d s → Hol r (disc d s)

namespace Weight

variable {r : K → K}

theorem sub (k : Weight r) : Weight (fun s => 1 - r s) where
  price s := Price.one.sub (k.price s)
  lifts := (LiftsOn.const 1).sub k.lifts
  hol p l := (Hol.const 1).sub (k.hol p l)

private theorem high_end {j k : ℝ} (p : 0 < a) (m : j < k) (r : K.real k * a ≤ b) :
    K.smoothTransition ((b * a⁻¹ - K.real j) * (K.real (k - j))⁻¹) = 1 := by
  apply K.smoothTransition.one_of_one_le
  rw [map_sub, ← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr (K.real_strictMono m)),
    one_mul, sub_le_sub_iff_right, ← div_eq_mul_inv, le_div_iff₀ p]
  exact r

private theorem smooth [ElemTheory] {j k : ℝ} (p : 0 < a) (m : j < k) :
    Weight (fun s =>
      K.smoothTransition ((s * a⁻¹ - K.real j) * (K.real (k - j))⁻¹)) := by
  refine ⟨fun _ => .smoothTransition _, ?_, ?_⟩
  · exact (((LiftsOn.id.mul (LiftsOn.const _)).sub (LiftsOn.const _)).mul
      (LiftsOn.const _)).smoothTransition
  intro s d q l
  by_cases g : Low d a
  · refine (hol_smoothTransition ((s * a⁻¹ - K.real j) * (K.real (k - j))⁻¹)).comp
      (((Hol.id.mul (Hol.const _)).sub (Hol.const _)).mul (Hol.const _)) ?_
    intro y hy
    rw [mem_disc, ← sub_mul, sub_sub_sub_cancel_right, ← sub_mul]
    exact (((mem_disc.mp hy).mul_price g.inv).mul_price
      (ExactPrice.real (sub_pos.mpr m).ne').low.inv).mono (by rarith)
  · refine (Hol.const 1).congr (fun y hy => (high_end p m ?_).symm)
    have f : High d (K.real k * a) := by
      simpa only [zero_add] using (Price.real k).mul_high (not_not.mp g)
    have t := (f.sub (mem_disc.mp hy)).abs_lt l
    rw [abs_of_pos q] at t
    have u := sub_lt_iff_lt_add.mp ((le_abs_self _).trans_lt t)
    rw [add_sub_cancel] at u
    exact u.le

theorem up [ElemTheory] (p : 0 < a) (g : Gap a b) :
    ∃ r : K → K, Weight r ∧ (∀ s, Fuzzy s a → r s = 0) ∧ (∀ s, Fuzzy b s → r s = 1) := by
  obtain ⟨k, t, u⟩ := g.multiple p
  obtain ⟨j, i, m⟩ := exists_between t
  refine ⟨_, smooth p m, fun s hs => ?_, fun _ hs => high_end p m (u.late hs).lt.le⟩
  have e := K.real_strictMono (sub_pos.mpr m)
  rw [map_zero] at e
  apply K.smoothTransition.zero_of_nonpos
  rw [← div_eq_mul_inv, div_le_iff₀ e, zero_mul, sub_nonpos, ← div_eq_mul_inv, div_le_iff₀ p]
  exact hs.coeff p.le i

theorem down [ElemTheory] (p : 0 < a) (g : Gap a b) :
    ∃ r : K → K, Weight r ∧ (∀ s, Fuzzy s a → r s = 1) ∧ (∀ s, Fuzzy b s → r s = 0) := by
  obtain ⟨_, m, j, k⟩ := up p g
  exact ⟨_, m.sub, fun s hs => by rw [j s hs, sub_zero], fun s hs => by rw [k s hs, sub_self]⟩

end Weight

variable {r : K → K}

theorem Weight.neg (k : Weight r) : Weight (-r) where
  price _ := (k.price _).neg
  lifts := k.lifts.neg
  hol p l := (k.hol p l).neg

structure Fine (w : Window) (shifts : K → K → Prop) (f : Bed) : Prop extends w.Reg f where
  deck : Deck shifts w.zone f

def weighted (w : Window) (r : K → K) (f : Bed) : Bed :=
  fun v x => r (w.b.level x) • f v x

namespace Good

include h

theorem fine_weighted (k : Weight r) (m : w.Fine shifts f) :
    w.Fine shifts (w.weighted r f) where
  wx := by
    rw [h.hood_wx]
    intro p hp v
    refine ((k.hol (h.positive hp) (h.exact hp).low).comp (Hol.id.snd.apply 2)
      (fun z hz => (mem_box.mp hz.2 2).mono (h.chain _ (h.mem hp)).2.2.2.1) |>.smul
        (h.hood_wx.mp m.wx p hp v)).congr ?_
    intro z hz
    change _ = w.weighted _ _ _ _
    rw [weighted, h.chart_level (h.inside hp hz.2)]
  symm v x hx := (m.symm v x hx).smul _
  lifts :=
    (k.lifts.comp (h.level_lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _))
      (fun _ _ => Set.mem_univ _)).smul m.lifts
  deck := by
    rw [by_move]
    intro i s g v x hx
    rw [weighted, weighted, h.move_level g, by_move.mp m.deck g v x hx,
      mul_smul_comm, smul_mul_assoc]

theorem fine_primitive [ArcTheory] [Geo.Locate] [IntegrationTheory] (m : w.Fine shifts f) :
    w.Fine shifts (w.primitive f) :=
  ⟨h.reg_primitive m.toReg, h.deck_primitive m.deck⟩

end Good

/-! ### Extension by zero -/

open Classical in
def extend (w : Window) (f : Bed) : Bed :=
  fun v x => if x ∈ w.zone then f v x else 0

theorem extend_on (hx : x ∈ w.zone) (v) : w.extend f v x = f v x := ite_eq_left hx

theorem extend_off (hx : x ∉ w.zone) (v) : w.extend f v x = 0 := ite_eq_right hx

namespace Good

include h

theorem extend_deck (k : Deck shifts w.zone f) : Deck shifts Set.univ (w.extend f) := by
  rw [by_move]
  intro i s m v x _
  by_cases hx : x ∈ w.zone
  · rw [extend_on ((h.move_zone m).mpr hx), extend_on hx, by_move.mp k m v x hx]
  · rw [extend_off ((h.move_zone m).not.mpr hx), extend_off hx, mul_zero, zero_mul]

theorem extend_wx (k : w.HasWx f) : w.HasWx (w.extend f) :=
  h.hood_wx.mpr fun p hp v =>
    (h.hood_wx.mp k p hp v).congr (fun _ hz =>
      (extend_on (h.zone_of (h.inside hp hz.2)) _).symm)

variable [ArcTheory]

theorem extend_uniform (k : w.Reg f) (l : w.l < a) (u : b < w.u)
    (e : ∀ v x, x ∈ w.zone → (Fuzzy (w.b.level x) a ∨ Fuzzy b (w.b.level x)) → f v x = 0) :
    UniformZ w.width (Function.uncurry (w.extend f)) where
  lifts := by
    have t : Lifts (fun z : K × K4 => w.b.level z.2) :=
      h.level_lifts.comp LiftsOn.id.snd (fun _ _ => Set.mem_univ _)
    refine LiftsOn.glue₂ ((DetectOn.lt (.const w.l) t).and (.lt t (.const w.u)))
      ((DetectOn.lt t (.const a)).or (.lt (.const b) t)) ?_ ?_ ?_
    · intro z _
      rcases lt_or_ge w.l (w.b.level z.2) with j | j
      · rcases lt_or_ge (w.b.level z.2) w.u with q | q
        · exact .inl ⟨j, q⟩
        · exact .inr (.inr (u.trans_le q))
      · exact .inr (.inl (j.trans_lt l))
    · exact (k.lifts.congr (fun _ hz => (extend_on hz.2 _).symm)).mono
        (fun _ hz => ⟨Set.mem_univ _, .of_le hz.2.1.le, .of_le hz.2.2.le⟩)
    · refine (LiftsOn.const 0).congr ?_
      rintro ⟨v, x⟩ hz
      change 0 = w.extend f v x
      by_cases hx : x ∈ w.zone
      · rw [extend_on hx, e v x hx (hz.2.imp (fun j => .of_le j.le) (fun j => .of_le j.le))]
      · rw [extend_off hx]
  hol z := by
    by_cases hz : z.2 ∈ w.zone
    · exact h.hol (h.extend_wx k.wx) hz z.1
    · rw [disc_prod]
      exact (Hol.const 0).congr (fun _ hy =>
        (extend_off (fun g => hz (h.wide g (mem_disc.mp hy.2).sub_symm)) _).symm)

end Good

end

/-!
## The strip for short evolution; in particular the integration paths

To go back down a level-coordinate ray with a uniform estimate,
a good parametrization is to let the log depth decrease affinely.
Even over the whole corridor, the path then allows us to charge
one tangential derivative to the speed.
-/

section

variable [Zoom] {w : Window} (h : w.Good)

open Room.Radial

def strip (w : Window) (u : K) (B : Set K4) : Strip where
  zone := B
  inlet := {x ∈ B | w.b.level x = u}
  n := w.n
  c := w.conormal
  len := 200000 * w.fee
  fee := w.fee
  rate x := w.my (rate (w.b.level x)) + w.fee
  base := w.fee
  boxes := w.patch '' {p ∈ w.room | w.b.pocketChart p ∈ B}
  width := w.width

variable {B : Set K4} {l u : K} {p x : K4}

namespace Good

include h

theorem patch_sector (k : w.Sector l u B) (hp : p ∈ w.room) (e : w.b.pocketChart p ∈ B) :
    w.patch p ⊆ B := by
  obtain ⟨A, m, j⟩ := k.aperture
  obtain ⟨a, b, c⟩ := (j _ (h.band hp)).mp e
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, s, t, _⟩ := h.around hp hq
  exact (j _ (h.band t)).mpr
    ⟨a.trans r, s.trans b, m _ (h.mem hp) _ c (mem_box.mp hq 3)⟩

end Good

/-! ### Interpolation path -/

theorem between {a b t : K} (ht : t ∈ Set.Icc 0 1) :
    a + (b - a) * t ∈ Set.uIcc a b :=
  (boxZ_set_k a b) ▸ Cart.mapsTo_boxMap a b ((unitZ_set_k.symm) ▸ ht)

theorem interpolate [ElemTheory] (a b : K) (ha : 0 < a) (hb : 0 < b) :
    ∃ (f : K → K) (d : K), LiftsOn f (Set.Icc 0 1) ∧ Price 0 d ∧ f 0 = a ∧ f 1 = b ∧
      Set.MapsTo f (Set.Icc 0 1) (Set.uIcc a b) ∧
      ∀ t ∈ Set.Icc 0 1, HasDifZ f t 1 (f t * d) := by
  let d := b.log - a.log
  let e t := a.log + d * t
  have bet (t) (ht : t ∈ Set.Icc 0 1) : e t ∈ Set.uIcc a.log b.log := between ht
  have ok (t) (ht : t ∈ Set.Icc 0 1) : ExpOK (e t) := by
    rcases Set.mem_uIcc.mp (bet t ht) with g | g <;> exact (ExpOK.log _).of_le g.2
  refine ⟨fun t => K.exp (e t), d,
    ((LiftsOn.const _).add ((LiftsOn.const d).mul .id)).exp ok,
    (Price.log _).sub (Price.log _), ?_, ?_, ?_, ?_⟩
  · simp only [e, mul_zero, add_zero, K.exp_log ha]
  · simp only [e, d, mul_one, add_sub_cancel, K.exp_log hb]
  · intro t ht
    rw [← K.exp_log ha, ← K.exp_log hb, Set.mem_uIcc]
    rcases Set.mem_uIcc.mp (bet t ht) with g | g
    · exact .inl ⟨K.exp_le_exp (ok t ht) g.1, K.exp_le_exp (.log _) g.2⟩
    · exact .inr ⟨K.exp_le_exp (ok t ht) g.1, K.exp_le_exp (.log _) g.2⟩
  · intro t ht
    refine HasDifZ.exp ?_ (ok t ht)
    exact ((HasDifZ.const _).add ((HasDifZ.const d).mul .id)).congr_value (by simp)

namespace Good

variable [ArcTheory] [ElemTheory]

include h

theorem path (k : w.Sector l u B)
    (nrow : ∀ q ∈ w.room,
      w.n (w.b.pocketChart q) = difZ w.b.pocketChart q (Pi.single 2 1))
    (hx : x ∈ B) :
    ∃ (a : K → K4) (v : K → K), LiftsOn a (Set.Icc 0 1) ∧ LiftsOn v (Set.Icc 0 1) ∧
      a 0 ∈ (w.strip u B).inlet ∧ a 1 = x ∧ Set.MapsTo a (Set.Icc 0 1) B ∧
      (∀ t ∈ Set.Ioo 0 1, HasDifZ a t 1 (v t • w.n (a t))) ∧
      ∀ t ∈ Set.Icc 0 1,
        Price (max (200000 * w.fee) ((w.strip u B).rate (a t) + 100000 * w.fee)) (v t) := by
  obtain ⟨p, hp, rfl⟩ := h.pocket (k.subset hx)
  obtain ⟨A, _, m⟩ := k.aperture
  obtain ⟨bl, bu, g⟩ := (m _ (h.band hp)).mp hx
  have bp := h.positive hp
  obtain ⟨f, d, F, D, f0, f1, r, j⟩ := interpolate u (p 2) (bu.pos bp) bp
  have lo (t) (ht : t ∈ Set.Icc 0 1) : Fuzzy l (f t) ∧ Fuzzy (f t) u := by
    rcases Set.mem_uIcc.mp (r ht) with e | e
    · exact ⟨(bl.trans bu).trans_right e.1, bu.trans_left e.2⟩
    · exact ⟨bl.trans_right e.1, .of_le e.2⟩
  have room (t) (ht : t ∈ Set.Icc 0 1) : row p (f t) ∈ w.room :=
    ⟨(lo t ht).1.trans_left k.order.1, (lo t ht).2.trans_right k.order.2.2⟩
  have zone (t) (ht : t ∈ Set.Icc 0 1) : w.b.pocketChart (row p (f t)) ∈ B :=
    (m _ (h.band (room t ht))).mpr ⟨(lo t ht).1, (lo t ht).2, g⟩
  have e (t) (ht : t ∈ Set.Icc 0 1) : w.b.level (w.b.pocketChart (row p (f t))) = f t :=
    h.chart_level (room t ht)
  have z : (0 : K) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun t => w.b.pocketChart (row p (f t)), fun t => f t * d, ?_, F.mul (.const _),
    ⟨zone 0 z, (e 0 z).trans f0⟩, by simp only [f1, row_self], fun _ ht => zone _ ht, ?_, ?_⟩
  · exact h.chart.lifts.comp
      (row_lifts.comp ((LiftsOn.const p).pair F) (fun _ _ => Set.mem_univ _))
      (fun _ ht => h.band (room _ ht))
  · intro t hto
    have ht := Set.Ioo_subset_Icc_self hto
    rw [nrow _ (room t ht), ← (h.chart_at (room t ht)).difZ_dir_smul]
    refine HasDifZ.comp ?_ (h.chart_at (room t ht))
    rw [hasDifZ_pi_iff]
    intro i
    simp only [Pi.smul_apply, Pi.single_apply, row]
    split
    · rw [smul_eq_mul, mul_one]
      exact j _ ht
    · rw [smul_zero]
      exact HasDifZ.const _
  · intro t ht
    have hz : f t ∈ w.levels := room t ht
    apply ((h.exact hz).price.mul D).mono
    simp only [strip, e t ht, add_zero]
    exact max_le (by rarith [h.fee_pos, h.lower (h.mem hz)])
      (by rarith [h.fee_pos, (h.chain _ (h.mem hz)).2.2.1])

omit [ElemTheory] in
theorem strip_reg (k : w.Sector l u B) {f : Bed} (m : w.Reg f) {v d}
    (price : ∀ y ∈ B, Price d (f v y)) : (w.strip u B).Reg (f v) where
  pays := ⟨_, price⟩
  lifts := m.lifts.comp ((LiftsOn.const v).pair .id)
    (fun _ hx => ⟨Set.mem_univ _, k.subset hx⟩)
  hol := by rintro _ ⟨_, ⟨hp, _⟩, rfl⟩; exact h.hol_patch m.wx hp v

end Good

def rear (w : Window) (a : K) := {x ∈ w.zone | Fuzzy a (w.b.level x)}

include h in
theorem Good.rear_sector (a : w.l ≤ l) (b : l ≤ w.u) : w.Sector l w.u (w.rear l) := by
  refine ⟨⟨a, b, le_rfl⟩, fun _ hx => hx.1,
    Set.univ, fun _ _ _ _ => Set.subset_univ _, ?_⟩
  intro p hp
  rw [← Door.level_chart h.regular hp]
  exact ⟨fun i => ⟨i.2, i.1.2, Set.mem_univ _⟩, fun i => ⟨⟨i.1.trans_left a, i.2.1⟩, i.1⟩⟩

end

/-!
## The cheap-cost frame fields for level-coordinate evolution
-/

section

variable [Zoom] {w : Window} (h : w.Good)

open Room.Radial
open Geo (StaffTheory)
open Geo.Mer (N)
open Rotate

variable {p x : K4}

theorem basis_price (i : Fin 4) : Price 0 (Pi.single i 1 : K4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem pos_dif (i : Iso) (x v) : HasDifZ i.pos x v (i.m *ᵥ v) :=
  (((HasDifZ.const i.m (x := x)).mulVecZ (HasDifZ.id (v := v))).add (.const i.a)).congr_value
    (by simp)

variable [ArcTheory]

theorem dif_gradient {f : K4 → K} (k : HolAt f x) (v : K4) :
    difZ f x v = (fun i => difZ f x (Pi.single i 1)) ⬝ᵥ v := by
  conv_lhs => rw [← Finset.univ_sum_single v, k.difZ_dir_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show Pi.single i (v i) = (v i) • (Pi.single i 1 : K4) by
    ext j; simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]; split <;> simp]
  rw [k.difZ_dir_smul, smul_eq_mul, mul_comm]

theorem dif_jac {f : K4 → K4} (k : HolAt f x) (v : K4) :
    difZ f x v = T.Glide.jac f x *ᵥ v := by
  ext i
  rw [← k.difZ_apply]
  exact dif_gradient (k.apply i) v

namespace Good

include h

omit [ArcTheory] in
theorem level_fair (hx : x ∈ w.zone) : FairZ (w.fee / 100) x w.b.level where
  nonneg := by rarith [h.fee_pos]
  hol :=
    (Hol.const _).mul (((h.regular.pitch_reg.hol x (h.tube hx)).mono
      (disc_anti (by rarith [h.fee_pos]))).sub (.const _))
  bound y hy := by
    have d := Door.high_level (p := 0) h.regular ((mem_disc.mp hy).mono (by rarith [h.fee_pos]))
    have e := d.price.add ((h.tiny hx).price.mono (by rarith [h.fee_pos]))
    rw [sub_add_cancel] at e
    exact e.mono (by rarith [h.fee_pos])

theorem c_fair (hx : x ∈ w.zone) : FairZ (w.fee / 50) x w.conormal :=
  .pi (by rarith [h.fee_pos]) fun i =>
    ((h.level_fair hx).dif (basis_price i)).mono (by rarith)

theorem grad (hx : x ∈ w.zone) (v) : w.conormal x ⬝ᵥ v = difZ w.b.level x v :=
  (dif_gradient ⟨_, (h.level_fair hx).hol⟩ v).symm

theorem move_c {shifts i s} (m : Move shifts i s) (hx : x ∈ w.zone) :
    w.conormal (i.pos x) = i.m *ᵥ w.conormal x := by
  ext j
  let v := i.mᵀ *ᵥ Pi.single j 1
  have z := ((pos_dif i x v).comp ⟨_, (h.level_fair ((h.move_zone m).mpr hx)).hol⟩).difZ
  rw [show i.m *ᵥ v = Pi.single j 1 by rw [Matrix.mulVec_mulVec, i.orth', Matrix.one_mulVec],
    show (fun t => w.b.level (i.pos t)) = w.b.level from funext (fun _ => h.move_level m),
    ← h.grad hx] at z
  unfold v at z
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_single, mul_one] at z
  exact z.symm

omit [ArcTheory] in
private theorem lifts_grad' [TransferTheory] [FilterTheory] :
    LiftsOn (fun z => difZ w.b.level z.1 z.2) (w.zone ×ˢ Set.univ) :=
  (h.level_lifts.mono (Set.subset_univ w.zone)).difZ_local
    (fun x hx => ⟨h.wide hx, (h.level_fair hx).hol.mono
      (disc_anti (by rarith [h.cash, h.fee_pos]))⟩)

omit h [ArcTheory] in
private theorem lifts_section {F : K4 → K4 → K} {U}
    (hf : LiftsOn (fun z => F z.1 z.2) (U ×ˢ Set.univ)) (v) :
    LiftsOn (fun x => F x v) U :=
  hf.comp (LiftsOn.id.pair (.const v)) (fun _ hx => ⟨hx, Set.mem_univ _⟩)

omit [ArcTheory] in
theorem lifts_c [TransferTheory] [FilterTheory] : LiftsOn w.conormal w.zone :=
  .pi fun i => lifts_section (F := difZ w.b.level) h.lifts_grad' (Pi.single i 1)

omit [ArcTheory] in
theorem unit : Pos (w.fee / 1000) w.b.pocketUnit where
  pos := h.regular.pocketUnit_pos
  val := by
    rw [Spine.pocketUnit, div_eq_mul_inv (G := K)]
    exact (h.regular.len.val.mul h.regular.a.inv).mono (by rarith [h.fee_pos])
  inv := by
    rw [Spine.pocketUnit, inv_div, div_eq_mul_inv (G := K)]
    exact (h.regular.a.val.mul h.regular.len.inv).mono (by rarith [h.fee_pos])

theorem chart_dif (hp : p ∈ w.b.pocketBand) (v) :
    difZ w.b.pocketChart p v = w.b.pocketUnit • (N w.b p *ᵥ v) := by
  rw [dif_jac ⟨_, h.chart.hol _ hp⟩, N, Matrix.smul_mulVec,
    smul_inv_smul₀ h.unit.pos.ne']

variable [StaffTheory]

omit [ArcTheory] in
theorem line : Geo.Mer.Line w.b (w.fee / 10000) := Geo.StaffTheory.line h.regular

theorem n_repr (hp : p ∈ w.b.pocketBand) :
    w.n (w.b.pocketChart p) = w.b.pocketUnit • (N w.b p *ᵥ Pi.single 2 1) := by
  obtain ⟨q, e⟩ := Classical.epsilon_spec
    (show ∃ q ∈ w.b.pocketBand, w.b.pocketChart q = w.b.pocketChart p from ⟨p, hp, rfl⟩)
  rw [n, h.chart_dif q, (h.line.bars q).deck hp e]

theorem n_chart (hp : p ∈ w.room) :
    w.n (w.b.pocketChart p) = difZ w.b.pocketChart p (Pi.single 2 1) := by
  rw [h.n_repr (h.band hp), h.chart_dif (h.band hp)]

theorem n_fair (hx : x ∈ w.zone) : FairZ (w.fee / 25) x w.n := by
  obtain ⟨p, hp, rfl⟩ := h.pocket hx
  obtain ⟨i, k⟩ := h.branch hp
  let D := disc (w.fee / 25) (w.b.pocketChart p)
  have band y (hy : y ∈ D) : i y ∈ w.b.pocketBand := by
    refine Door.band h.regular (h.small ?_)
    have g := high_pi_iff.mp (mem_disc.mp (k.near hy)) 2
    exact (sub_add_cancel (i y 2) (p 2)) ▸ g.add ((h.tiny hp).mono (by rarith [h.fee_pos]))
  have eq y (hy : y ∈ D) :
      w.n y = w.b.pocketUnit • (N w.b (i y) *ᵥ Pi.single 2 1) :=
    (congrArg _ (k.right hy).symm).trans (h.n_repr (band _ hy))
  refine ⟨by rarith [h.fee_pos], ?_, ?_⟩
  · have a := (h.line.hol_N (h.band hp)).comp k.hol (k.near.mono_right
      (disc_anti (by rarith [h.fee_pos])))
    exact ((Hol.const _).smul (a.mulVecZ (Hol.const _))).congr (fun _ hy => (eq _ hy).symm)
  · intro y hy
    rw [eq y hy]
    exact (h.unit.val.smul ((h.line.bars (band _ hy)).price.mulVec (basis_price 2))).mono
      (by rarith [h.fee_pos])

theorem lifts_n [Geo.Locate] : LiftsOn w.n w.zone := by
  obtain ⟨r, hr⟩ := h.reader
  have k := h.line.lifts_N ⟨_, fun _ hp => h.room_wide hp⟩ (fun _ hp => h.band hp)
  obtain ⟨f, hf⟩ :=
    (LiftsOn.const w.b.pocketUnit).smul (k.mulVec (LiftsOn.const (Pi.single 2 1)))
  refine ⟨f ∘ r, ?_⟩
  intro x hx a ha
  obtain ⟨p, hp, rfl, v⟩ := hr x hx ha
  rw [h.n_repr (h.band hp)]
  exact hf hp v

theorem gradient_N (hp : p ∈ w.room) (v) :
    w.conormal (w.b.pocketChart p) ⬝ᵥ (N w.b p *ᵥ v) = w.b.pocketUnit⁻¹ * v 2 :=
  (h.grad (h.zone_of hp) _).trans ((h.line.bars (h.band hp)).depth v)

theorem gradient_dif (hp : p ∈ w.room) (v) :
    w.conormal (w.b.pocketChart p) ⬝ᵥ difZ w.b.pocketChart p v = v 2 := by
  rw [h.chart_dif (h.band hp), dotProduct_smul, h.gradient_N hp, smul_eq_mul,
    mul_inv_cancel_left₀ h.unit.pos.ne']

theorem normed (hx : x ∈ w.zone) : w.conormal x ⬝ᵥ w.n x = 1 := by
  obtain ⟨p, hp, rfl⟩ := h.pocket hx
  rw [h.n_chart hp, h.gradient_dif hp, Pi.single_eq_same]

omit [StaffTheory] in
theorem chart_preimage (hp : p ∈ w.room) {v : K4} {d} (hv : Price d v) :
    ∃ a, difZ w.b.pocketChart p a = v ∧ Price (d - w.fee / 10) a := by
  obtain ⟨i, k⟩ := h.branch hp
  have c := k.left mem_disc_self
  have g : HolAt i (w.b.pocketChart p) := ⟨_, k.hol⟩
  have j : HolAt w.b.pocketChart (i (w.b.pocketChart p)) := by rw [c]; exact h.chart_at hp
  have e := (g.hasDifZ v).comp j
  rw [c] at e
  refine ⟨_, e.uniq (HasDifZ.id.congr (Filter.eventually_of_mem (disc_mem_nhdsZ _)
    (fun _ hy => (k.right hy).symm))), ?_⟩
  have t := (k.hol.sub (Hol.const p)).price_difZ_disc
    (fun _ hy => (mem_disc.mp (k.near hy)).price) mem_disc_self hv
  rw [g.difZ_sub (.const p), difZ_const, sub_zero] at t
  exact t.mono (by rarith [h.fee_pos])

variable (u : K) (B : Set K4)

theorem transverse (hp : p ∈ w.room) (j : Fin 4) :
    ∃ a, difZ w.b.pocketChart p a = (w.strip u B).tangent (w.b.pocketChart p) (Pi.single j 1) ∧
      Price (-w.fee) a ∧ a 2 = 0 := by
  let y := w.b.pocketChart p
  let e : K4 := Pi.single j 1
  have hy := h.zone_of hp
  let v := e - (w.conormal y ⬝ᵥ e) • w.n y
  have t : Price (-(w.fee / 2)) v :=
    ((basis_price j).mono (by rarith [h.fee_pos])).sub
      ((((h.c_fair hy).price.dotZ (basis_price j)).smul (h.n_fair hy).price).mono
        (by rarith [h.fee_pos]))
  obtain ⟨a, jv, k⟩ := h.chart_preimage hp t
  refine ⟨a, jv, k.mono (by rarith [h.fee_pos]), ?_⟩
  rw [← h.gradient_dif hp a, jv]
  unfold v y
  rw [dotProduct_sub, dotProduct_smul, h.normed hy, smul_eq_mul, mul_one, sub_self]

theorem test (hp : p ∈ w.room) (i : Fin 4) :
    ∃ (a : K → K4) (r : K),
      Low ((w.strip u B).rate (w.b.pocketChart p)) r ∧ a 0 = w.b.pocketChart p ∧
      Arc a ∧ Set.MapsTo a delta (w.patch p) ∧
      HasDifZ a 0 1 (r • (w.strip u B).tangent (w.b.pocketChart p) (Pi.single i 1)) := by
  obtain ⟨b, e, g, z⟩ := h.transverse u B hp i
  have c := (h.chain _ (h.mem hp)).2.1
  let d := w.my (rate (p 2)) + w.fee
  let v := mon d • b
  have a : Price (w.my (rate (p 2))) v :=
    ((ExactPrice.mon d).price.smul g).mono (by unfold d; rarith)
  have l : Set.MapsTo (fun t => p + t • v) delta (w.hood p) := by
    apply mapsTo_line_box
    intro j; fin_cases j
    · exact (a _).mono c
    · exact (a _).mono c
    · change Price _ (mon d • b 2)
      rw [z, smul_zero]
      exact Price.zero
    · exact a _
  refine ⟨fun t => w.b.pocketChart (p + t • v), mon d, ?_, by simp,
    (h.hol_chart hp).arc (.line p v) l, fun _ ht => ⟨_, l ht, rfl⟩, ?_⟩
  · simp only [strip, h.chart_level hp]
    exact (ExactPrice.mon _).low
  · rw [hasDifZ_line_iff, ← e, ← (h.chart_at hp).difZ_dir_smul]
    exact (h.chart_at hp).hasDifZ _

variable {u B} {l : K}

theorem patch_n (hp : p ∈ w.room) : Hol w.n (w.patch p) :=
  (h.n_fair (h.zone_of hp)).hol.mono
    ((h.patch_near hp).trans (disc_anti (by rarith [h.fee_pos])))

omit [StaffTheory] in
theorem patch_c (hp : p ∈ w.room) : Hol w.conormal (w.patch p) :=
  (h.c_fair (h.zone_of hp)).hol.mono
    ((h.patch_near hp).trans (disc_anti (by rarith [h.fee_pos])))

theorem short [TransferTheory] [FilterTheory] [Geo.Locate] [ElemTheory]
    (k : w.Sector l u B) : (w.strip u B).Short := by
  have n : (w.strip u B).Pays (-w.fee) w.n :=
    fun _ hx => (h.n_fair (k.subset hx)).price.mono (by rarith [h.fee_pos])
  have c : (w.strip u B).Pays (-w.fee) w.conormal :=
    fun _ hx => (h.c_fair (k.subset hx)).price.mono (by rarith [h.fee_pos])
  exact {
    fee := h.fee_pos
    base := h.fee_pos.le
    len := by simp only [strip]; rarith [h.fee_pos]
    inlet := fun _ hx => hx.1
    boxes := by rintro _ ⟨p, ⟨a, b⟩, rfl⟩; exact h.patch_sector k a b
    stable := by rintro _ ⟨p, ⟨a, _⟩, rfl⟩ _; exact h.patch_wide a
    n := {
      hol := by rintro _ ⟨p, ⟨a, _⟩, rfl⟩; exact h.patch_n a
      lifts := h.lifts_n.mono k.subset
      pays := ⟨_, n⟩
    }
    c := {
      hol := by rintro _ ⟨p, ⟨a, _⟩, rfl⟩; exact h.patch_c a
      lifts := h.lifts_c.mono k.subset
      pays := ⟨_, c⟩
    }
    normed := fun _ hx => h.normed (k.subset hx)
    pay_n := n
    pay_c := c
    pay_dn := by
      intro x hx i j
      change Price (-w.fee) (difZ (fun y => w.n y j) x (Pi.single i 1))
      exact (((h.n_fair (k.subset hx)).apply j).price_difZ (basis_price i)).mono
        (by rarith [h.fee_pos])
    pay_Nc := by
      intro x hx
      change Price (-w.fee) (difZ w.conormal x (w.n x))
      exact ((h.c_fair (k.subset hx)).price_difZ (h.n_fair (k.subset hx)).price).mono
        (by rarith [h.fee_pos])
    test := by
      intro x hx i
      obtain ⟨p, hp, rfl⟩ := h.pocket (k.subset hx)
      exact ⟨_, ⟨p, ⟨hp, hx⟩, rfl⟩, h.test u B hp i⟩
    path := fun _ hx => h.path k (fun _ hp => h.n_chart hp) hx
  }

end Good

end

/-!
## Noncharacteristic geometry for the short evolution
-/

section
open scoped KArith

variable [Zoom] {w : Window} (h : w.Good)

open Room.Radial Geo Rotate
open Geo.Mer (N)

variable {p x : K4} {g : Bed} (s : w.Sound g)

omit [Zoom] in
private theorem near_price {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
    {a b : X} {p q r : ℝ}
    (d : Price p (a - b)) (k : Price q b) (l : r ≤ p) (m : r ≤ q) : Price r a :=
  (sub_add_cancel a b) ▸ ((d.mono l).add (k.mono m))

namespace Good
include h

theorem cart_fair (hx : x ∈ w.zone) : FairZ (w.fee / 10000) x w.b.gCart :=
  ⟨by rarith [h.fee_pos], h.regular.cart_reg.hol x (h.tube hx),
    h.regular.cart_reg.val x (h.tube hx)⟩

theorem det_low (hx : x ∈ w.zone) : Low w.fee (w.b.gCart x).det := by
  have k := (h.regular.cart_inv_reg.val _ (h.tube hx) _ mem_disc_self).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at k
  have l := k.inv (inv_ne_zero (h.regular.cart_det (h.tube hx)).ne)
  rw [inv_inv] at l
  exact l.mono (by norm_num; rarith [h.fee_pos])

end Good

variable [ArcTheory]

namespace Sound
include h s

omit [ArcTheory] in
theorem price (hx : x ∈ w.zone) (v) : Price (- (w.fee / 10000)) (g v x) :=
  near_price (s.close _ _ hx) (h.cart_fair hx).price (by rarith [h.cash, h.fee_pos]) le_rfl

theorem det_near {y} (hx : x ∈ w.zone) (hy : y ∈ w.zone) (d : y ∈ disc (9 * w.fee) x) (v) :
    High w.fee ((g v y).det - (w.b.gCart x).det) := by
  have a : High (6 * w.fee) (g v y - w.b.gCart x) :=
    ((s.close _ _ hy).high (by rarith [h.cash, h.fee_pos])).sub_trans
      (((h.cart_fair hx).high_sub (High.mono d (by rarith [h.fee_pos])) d).mono
        (by rarith [h.fee_pos]))
  have k := (FairZ.id (by rarith [h.fee_pos]) (h.cart_fair hx).price).det
  norm_num at k
  exact (k.high_sub (a.mono (by rarith [h.fee_pos])) a).mono (by rarith [h.fee_pos])

theorem det (hx : x ∈ w.zone) (v) : (g v x).det < 0 := by
  have a := (s.det_near h hx hx mem_disc_self v).abs_lt (h.det_low hx)
  rw [abs_of_neg (h.regular.cart_det (h.tube hx))] at a
  exact (sub_lt_iff_lt_add.mp (abs_lt.mp a).2).trans_eq (neg_add_cancel _)

theorem det_low (hx : x ∈ w.zone) (v) : Low w.fee (g v x).det := by
  simpa only [add_sub_cancel] using (h.det_low hx).add (s.det_near h hx hx mem_disc_self v)

theorem inv (hx : x ∈ w.zone) (v) : Price (- (2 * w.fee)) (g v x)⁻¹ :=
  ((s.price h hx v).matrix_invZ (s.det_low h hx v)).mono (by norm_num; rarith [h.fee_pos])

theorem patch_det (hp : p ∈ w.room) :
    ∃ a, ∀ x ∈ w.patch p, ∀ v, ExactPrice a (g v x).det := by
  have hx := h.zone_of hp
  obtain ⟨a, e⟩ := exists_exact (h.det_low hx).ne_zero
  refine ⟨a, fun y hy v => ?_⟩
  simpa only [add_sub_cancel] using e.add ((s.det_near h hx (h.patch_sub hp hy)
    (h.patch_near hp hy) v).mono (e.price.le (h.det_low hx)))

theorem nice (hx : x ∈ w.zone) (v) : Cal.niceM (g v) x :=
  fun i j => (h.hol_at s.wx hx v).entryZ i j

theorem jet (hx : x ∈ w.zone) (v) :
    Price (- w.fee) (dm (g v) x) ∧ Price (- (2 * w.fee)) (ddm (g v) x) := by
  have a : EE.MatchDisc w.width x (4 * w.width) (- (w.fee / 10000)) (g v) w.b.gCart :=
    ⟨h.hol_disc s.wx hx v, h.hol_disc h.cart.wx hx v, fun y hy =>
      ⟨s.price h (h.wide hx hy) v, (h.cart_fair (h.wide hx hy)).price,
        (s.close _ _ (h.wide hx hy)).mono (by rarith [h.fee_pos])⟩⟩
  have b := EE.MatchDisc.refl (w := 0) (h.cart_fair hx).hol (h.cart_fair hx).bound
  exact ⟨near_price a.dm.here.diff b.dm.here.left
      (by rarith [h.fee_pos, h.cash]) (by rarith [h.fee_pos]),
    near_price a.ddm.here.diff b.ddm.here.left
      (by rarith [h.fee_pos, h.cash]) (by rarith [h.fee_pos])⟩

end Sound

open Matrix
omit [ArcTheory] in
private theorem mink {A : KMat 4 4} (a : ∀ i j, |A i j - keta 4 i j| ≤ 1 / 100)
    {y : K4} {r : K} (e : A *ᵥ y = Pi.single 2 r)
    {d : ℝ} (hr : ExactPrice d r) : ExactPrice d (y 2) := by
  obtain ⟨k, _, m⟩ := Finset.exists_max_image _ (fun i => |y i|) Finset.univ_nonempty
  have est (i : Fin 4) : abs (|(Pi.single 2 r : K4) i| - |y i|) ≤ 4 * (1 / 100 * |y k|) := by
    rw [← show |(keta 4 *ᵥ y) i| = |y i| from by simp [keta, mulVec_diagonal]; split <;> simp, ← e]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← Pi.sub_apply, ← sub_mulVec]
    refine (Finset.abs_sum_le_sum_abs (fun j => (A - keta 4) i j * y j) Finset.univ).trans ?_
    simpa using Finset.sum_le_sum (fun j hj => show |(A - keta 4) i j * y j| ≤ 1 / 100 * |y k| from
      (abs_mul ..).trans_le (mul_le_mul (a i j) (m j hj) (abs_nonneg _) (by norm_num)))
  have mk : |y k| ≤ 2 * |r| := by
    have t := (abs_le.mp (est k)).1
    rw [Pi.single_apply] at t
    split at t
    · karith [t, abs_nonneg r]
    · rw [abs_zero] at t; karith [t, abs_nonneg r]
  have two : ExactPrice 0 (2 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)
  constructor
  · refine ((two.mul hr).price.mono (zero_add d).symm.le).of_abs_le
      ((m 2 (Finset.mem_univ _)).trans ?_)
    simpa [abs_mul] using mk
  · have t := (abs_le.mp (est 2)).2
    rw [Pi.single_eq_same] at t
    refine ((hr.div two).low.mono (sub_zero d).le).of_abs_le ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : K) < 2)]
    karith [t, mk, abs_nonneg r]

variable [StaffTheory]

namespace Sound
include h s

omit [ArcTheory] in
theorem near_mink (hp : p ∈ w.room) (v) (i j) :
    |((N w.b p)ᵀ * g v (w.b.pocketChart p) * N w.b p) i j - keta 4 i j| ≤ 1 / 100 := by
  have b := h.line.bars (h.band hp)
  have k := (b.price.transposeZ.mul (s.close v _ (h.zone_of hp))).mul b.price
  rw [mul_sub, sub_mul, b.basis] at k
  have l : ExactPrice 0 (1 / 1000 : K) := by
    simpa only [map_div₀, map_one, map_ofNat] using ExactPrice.real (c := 1 / 1000) (by norm_num)
  have t := ((k i j).high (by rarith [h.cash, h.fee_pos])).abs_lt l.low
  rw [Matrix.sub_apply, abs_of_pos (by norm_num : (0 : K) < 1 / 1000)] at t
  exact (abs_sub_le _ (w.b.gPocket p i j) _).trans ((add_le_add t.le
    (h.regular.close (h.band hp) i j)).trans (by norm_num))

theorem normal :
    ∃ d ≤ w.fee, ∀ x ∈ w.zone, ∀ v, ExactPrice d (Strip.sq (g v x) (w.conormal x)) := by
  obtain ⟨d, e⟩ := exists_exact h.unit.pos.ne'
  refine ⟨-d + -d, by rarith [h.unit.val.le e.low, h.fee_pos], ?_⟩
  intro x hx v
  obtain ⟨p, hp, rfl⟩ := h.pocket hx
  have : ∃ y, N w.b p *ᵥ y = (g v (w.b.pocketChart p))⁻¹ *ᵥ w.conormal (w.b.pocketChart p) := by
    apply (show ∀ z, ∃ y, N w.b p *ᵥ y = z from ?_)
    intro z
    obtain ⟨_, k⟩ := exists_price z
    obtain ⟨a, m, _⟩ := h.chart_preimage hp k
    exact ⟨w.b.pocketUnit • a, by rw [mulVec_smul, ← h.chart_dif (h.band hp), m]⟩
  obtain ⟨y, ey⟩ := this
  rw [Strip.sq, ← ey, h.gradient_N hp]
  refine e.inv.mul (mink (s.near_mink h hp v) ?_ e.inv)
  rw [← mulVec_mulVec, ← mulVec_mulVec, ey, mulVec_mulVec (w.conormal _),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (s.det h hx v).ne), one_mulVec, mulVec_transpose]
  funext i
  have a := h.gradient_N hp (Pi.single i 1)
  rw [dotProduct_mulVec, dotProduct_single, mul_one] at a
  simp only [a, Pi.single_apply, eq_comm (a := 2) (b := i)]
  split <;> simp

theorem sector {l u : K} {B} (k : w.Sector l u B) (v) :
    (w.strip u B).Sound (g v) where
  nice _ hx := s.nice h (k.subset hx) v
  symm _ hx := s.symm _ _ (k.subset hx)
  det _ hx := s.det_low h (k.subset hx) v
  normal x hx := let ⟨_, a, n⟩ := s.normal h; (n x (k.subset hx) v).low.mono a
  pay _ hx := (s.price h (k.subset hx) v).mono (show -w.fee ≤ _ by rarith [h.fee_pos])
  pay_d _ hx := (s.jet h (k.subset hx) v).1
  pay_dd _ hx := (s.jet h (k.subset hx) v).2

end Sound

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear.Window
