module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignEraseLease
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear.Window.Evolution

/-!
# The warm sweep

For the annular chamber in ADS `dann`, working up to the splice with
paying data. This file assumes:

* `Launch`: the initial interpolation between the GA anchor and
  the already installed metric on the annulus (the mix), including
  eligibility as a trial gauge after any admissible edit.
* `Policy`: responses with the idle guest (the activated equation,
  no corrections turned on yet) and responses with a different
  truncation meant to be good even at high cost on the side.
  They should have the analyticity and symmetry properties needed
  for the sweep. We use only metric charges (density); Hamiltonians
  won't play a role here.

Everything else about these operators needed for sweeping comes
from the erasure policy (`Lease`). Compare the `dann` short evolution
and price causality at different truncations. The sweep here uses
**both** residuals for defining its target; this way near the edge of
the aperture we can pay up to the natural local price for both operators
without any tuning in the angular cutoff transition, and the high-cost
side accuracy comes practically for free.

* `Rider` for the use of the erasure policy in this setting,
  in particular the costs near the splice (`Policy.paid`).
* `target`, `spec`, `win_exists`: making available the projected fees.
* `recover`, `Won`: collecting the actual fees.
* `solve`: after rotation through sky.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open T.Glide G Rotate Ultra ZoomCalc
open scoped Matrix

open Stage Silo Join

public theorem unmat_price [Zoom] (a : Sky) {p : ℝ} {M : KM}
    (v : Price p M) : Price p (a.turn.unmat M) := by
  have k : Price 0 a.turn.mc := (Geo.Spring.price_az _).cmat
  have kt : Price 0 a.turn.mcᵀ := fun i j => k j i
  simpa only [Iso.unmat, zero_add, add_zero] using (kt.mul v).mul k

section
variable [Zoom] {p : ℝ} {α : K} {A B C D R S : RM}

public theorem cut_price (h : Price 0 α) (a : Price p A) : Price p (α • A) := by
  simpa only [zero_add] using h.smul a

theorem blend_price (h : Price 0 α) (a : Price p A) (b : Price p B) :
    Price p (A - α • (A - B)) :=
  a.sub (cut_price h (a.sub b))

theorem blend_sub (h : Price 0 α) (a : Price p (A - C)) (b : Price p (B - D)) :
    Price p ((A - α • (A - B)) - (C - α • (C - D))) := by
  rw [sub_sub_sub_comm, ← smul_sub, sub_sub_sub_comm A B]
  exact blend_price h a b

theorem affine_eq (A B R : RM) (α : K) :
    A - α • (A - B) - R = (A - R) - α • ((A - R) - (B - R)) := by
  rw [sub_sub_sub_cancel_right, sub_right_comm]

theorem affine_lip (h : Price 0 α) (a : Price p (A - R - (C - S)))
    (b : Price p (B - R - (D - S))) (T) :
    Price p (((A - α • (A - B)) - T - R) - ((C - α • (C - D)) - T - S)) := by
  rw [sub_right_comm _ T R, sub_right_comm _ T S, sub_sub_sub_cancel_right,
    affine_eq, affine_eq C D]
  exact blend_sub h a b

end

public theorem via {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A] {a b : A} {p : ℝ}
    (d : Price p (a - b)) (g : Price p b) : Price p a := by
  simpa only [sub_add_cancel] using d.add g

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

open Erase

@[expose] public section

variable [Cast] [Hand] [NomNext] [NomNow] [MixBed]

abbrev warm := Warm layout today aheadDay ground
abbrev anchorBed (a : Cloth K) : Bed := fun _ => a
abbrev lamb := layout.lam
abbrev plain := Smear.bare lamb

structure Trial (a : Cloth K) (g : Bed) extends warm g where
  boxed : boxed g
  mix (v x) : Fuzzy (1.89e-6 * dial.W) (level x) ∨
    Fuzzy (level x) (-2.9 * dial.Hdiam) → g v x = MixBed.g v x
  near (v x) : x ∈ zone → Price sw.p (g v x - a x)
  soft (v x) : x ∈ zone → Price (4 * win.width) (g v x - layout.ann.gCart x)

abbrev startPrice := today.f * today.page.v 233.46

structure Launch (a : Cloth K) (g : Bed) : Prop where
  lam : Price (-win.fee) lamb
  ga : win.Sound (anchorBed a)
  vac (v) {x : K4} : x ∈ win.zone → plain (anchorBed a) v x = 0
  valid : Trial a g
  add {h : Bed} : sw.Fix h → Trial a (g + h)
  near (v x) : x ∈ zone → Price startPrice (g v x - a x)
  mix (v x) : Fuzzy (1.7e-6 * dial.W) (level x) → g v x = MixBed.g v x

variable [E.Size] [Office] [Radios]

structure Served (L : K → Raw.Layer) (g f : Bed) : Prop where
  clear : Clear f
  answers (v : K) : ∃ H, L v (castSky g v) (castSky f v) H

structure Policy (r : K → Token) (M S : Bed → Bed) : Prop where
  main {g} : warm g → Served (fun v => PaidFare (r v) v) g (M g)
  side {g} : warm g → Served sideLayer g (S g)

end

section proof

-- Internal lemmas use a common signature for this solver (including the contracts it needs).

set_option linter.unusedSectionVars false

variable [Cast] [Hand] [NomNext] [NomNow] [MixBed] [E.Size] [Office] [Radios]
variable [RSky.Lamp] [Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [Maker] [LastBed] [LastPlate] [Foyer.Seal] [Part] [Lease]
variable [ArcTheory] [ElemTheory] [RawTheory] [Cal.ZoomTheory]
variable [Safe] [Warden.Entry] [Wx.SkyTheory] [Warden.RepairTheory] [SmearTheory] [TurnTheory]

variable {a : Cloth K} {g₀ g h f e : Bed} {x : K4}

theorem Trial.clear (t : Trial a g) : Clear g where
  framed := t.boxed.framed
  tied := tied_iff.mpr t.beat
  symm := t.symm
  lifts := t.uniform.lifts

theorem Trial.sound (t : Trial a g) : win.Sound g :=
  ⟨t.clear.reg, fun v x z => t.soft v x (win_zone z)⟩

theorem Trial.bare (t : Trial a g) (v) (hx : x ∈ win.zone) :
    Raw.E lamb (castSky g v) x = KC.cmat (plain g v x) :=
  t.sound.E good hx lamb v

theorem Clear.nice (c : Clear g) (v) (hx : x ∈ win.zone) :
    Cal.niceM (g v) x := by
  refine Cal.niceM_zoom.mpr ⟨win.width, (SmearTheory.hol good c.reg.wx hx v).comp
    ((Hol.const v).pair Hol.id) ?_⟩
  intro y hy
  change High _ (v - v, y - x)
  rw [sub_self]
  exact High.zero.pair hy

theorem div (c : Clear g) (d : Clear f) (v) (hx : x ∈ win.zone) :
    Raw.div (castSky g v) (castSky f v) x =
    KC.cvec (EE.Spot.divDen (g v) (f v) x) :=
  funext fun _ => (EE.Spot.scalarMap_algebraMap K KC).divDen_map
    (c.nice v hx) (d.nice v hx) _

/-! ## Billing -/

/-- Uniform access to one operator. -/
structure Rider (r : K → Token) (m : Chair) (a : Cloth K) (g f : Bed) : Prop where
  trial : Trial a g
  clear : Clear f
  seat (v) : ∃ H, Seat (r v) v m (castSky g v) (castSky f v) H
  cushion (v x) :
    Price startPrice (castSky f v x - Raw.E lamb (castSky g v) x)

variable {r : K → Token} {M S : Bed → Bed}

theorem Policy.idle (w : Policy r M S) (t : Trial a g) :
    Rider r .idle a g (M g) where
  trial := t
  clear := (w.main t.toWarm).clear
  seat v := by
    obtain ⟨_, h⟩ := (w.main t.toWarm).answers v
    exact ⟨_, .idle h⟩
  cushion v x := by
    obtain ⟨_, _, h, _⟩ := (w.main t.toWarm).answers v
    exact h.bare.vac x

theorem Policy.other (w : Policy r M S) (t : Trial a g) :
    Rider r .side a g (S g) where
  trial := t
  clear := (w.side t.toWarm).clear
  seat v := by
    obtain ⟨_, h, d, _⟩ := (w.side t.toWarm).answers v
    rw [d]
    exact ⟨_, .side h⟩
  cushion v x := by
    obtain ⟨_, h, d, _⟩ := (w.side t.toWarm).answers v
    rw [d]
    exact (Lease.side_bare h).vac x

variable {m n : Chair} {stn : Station} {U : Region} {v : K} {p q : ℝ}

namespace Rider
variable (c : Rider r m a g f)
include c

theorem soft (v) (z : x ∈ win.zone) :
    Price startPrice (f v x - plain g v x) := by
  rw [← price_cmat_iff, KC.cmat_sub, ← c.trial.bare v z]
  exact c.cushion v x

theorem by_anchor (l : Launch a g₀) (q : ℝ) (lp : p ≤ startPrice)
    (k : p ≤ q - 10000 * win.width) (near : ∀ v x, x ∈ zone → Price q (g v x - a x))
    (v) (z : x ∈ win.zone) :
    Price p (f v x) := by
  apply via ((c.soft v z).mono lp)
  have high := (SmearTheory.lip_bare good c.trial.sound l.ga l.lam z
    (v := v) (fun y d => near v y (win_zone (SmearTheory.wide good z d)))).1.mono k
  exact via high (by
    rw [show Smear.bare lamb (anchorBed a) v x = 0 from l.vac v z]
    exact Price.zero)

theorem start (l : Launch a g) (v) (z : x ∈ win.zone) :
    Price (sw.p + win.fee) (f v x) :=
  c.by_anchor l startPrice (by fare) (by fare) l.near v z

theorem base (l : Launch a g₀) (v) (z : x ∈ win.zone) :
    Price 0 (f v x) :=
  c.by_anchor l sw.p (by fare) (by fare) c.trial.near v z

theorem lip (d : Rider r m a h e) (near : ∀ v x, Price p (g v x - h v x))
    (v) (z : x ∈ win.zone) :
    Price (min sw.q p) ((f v x - plain g v x) - (e v x - plain h v x)) := by
  obtain ⟨_, cc⟩ := c.seat v
  obtain ⟨_, dd⟩ := d.seat v
  rw [← price_cmat_iff, KC.cmat_sub, KC.cmat_sub, KC.cmat_sub, ← c.trial.bare _ z,
    ← d.trial.bare _ z]
  refine (Lease.compare (p := p) (f := .royal) .whole
    (Station.compat_whole.mpr rfl) cc dd ?_).eff x trivial |>.mono (min_le_min ?_ ?_)
  · intro y _
    simpa only [Pi.sub_apply, castSky, KC.cmat_sub] using (near v y).cmat
  · fare
  · exact le_add_of_nonneg_right (by fare)

theorem compare (loc : Here layout.ann dial stn U) (fee : Fee)
    (ok : stn.compat fee m n)
    (q : ℝ) (cost : p ≤ fee.amount aheadDay.year ∧ p ≤ q - debit aheadDay.year)
    {F H} (d : Seat (r v) v n (castSky h v) F H)
    (near : ∀ x ∈ U, Price q (g v x - h v x)) (z : x ∈ U) :
    Price p (castSky f v x - F x) := by
  obtain ⟨_, cc⟩ := c.seat v
  rw [← dial_days] at loc
  refine ((Lease.compare (p := q) loc ok cc d ?_).vac x z).mono (le_min cost.1 cost.2)
  intro y hy
  simpa only [Pi.sub_apply, castSky, KC.cmat_sub] using (near y hy).cmat

theorem match_on (d : Rider r n a h e) (loc : Here layout.ann dial stn U)
    (fee : Fee) (ok : stn.compat fee m n) (cost : p ≤ fee.amount aheadDay.year)
    (v) (same : ∀ x ∈ U, g v x = h v x) (z : x ∈ U) :
    Price p (f v x - e v x) := by
  rw [← price_cmat_iff, KC.cmat_sub]
  obtain ⟨_, dd⟩ := d.seat v
  change Price p (castSky f v x - castSky e v x)
  exact c.compare loc fee ok (p + debit aheadDay.year) ⟨cost, (add_sub_cancel_right ..).ge⟩ dd
    (fun x hx => by rw [same x hx, sub_self]; exact Price.zero) z

theorem top_same (d : Rider r m a h e)
    {b} (hb : ¬ Fuzzy b sw.t) (hu : ¬ Fuzzy sw.t' b)
    (v) (same : ∀ x, Fuzzy b (level x) → g v x = h v x)
    (z : ¬ Fuzzy (level x) b) :
    Price sw.q (f v x - e v x) :=
  let w : Terrace.wall.Bound dial b := by rungs [walls, hb, hu]
  c.match_on d (.above w) .royal (by cases m <;> rfl) (by fare)
    _ same (show Fuzzy b (level x) from by rungs [z])

end Rider

abbrev above (b : K) := Scope.above layout.ann b

abbrev shade (b j : K) :=
  Scope.shady layout.ann dial b (2 * dial.Hdiam) j

theorem shade_mem {b j} (z : x ∈ gap) (t : x ∈ above b) (out : ¬ ap j x) : x ∈ shade b j :=
  ⟨⟨t, show Fuzzy (level x) _ from by rungs [z]⟩, out⟩

theorem Policy.cutover (w : Policy r M S) (t : Trial a g)
    (v) (z : x ∈ gap) (out : ¬ ap 590 x) :
    Price (10 * rimGoal) (M g v x - S g v x) := by
  have l : Terrace.floor.Bound dial sw.l' := by rungs [walls]
  have j : Aisle.blind.Bound 590 := by norm_num [Aisle.Bound]
  exact (w.idle t).match_on (w.other t) (.shady l j) .ward rfl (by fare)
    v (fun _ _ => rfl) (shade_mem z z.1 out)

/-! ## Top fees and above -/

structure Lid (a : Cloth K) (g : Bed) (b : K) : Prop where
  trial : Trial a g
  bounds : 1.68e-6 * dial.W ≤ b ∧ b ≤ win.u
  mix (v : K) : Set.EqOn (g v) (MixBed.g v) (above b)

theorem Trial.lid (t : Trial a g) : Lid a g (1.89e-6 * dial.W) :=
  ⟨t, by rungs [walls], fun v _ z => t.mix _ _ (.inl z)⟩

theorem Launch.lid (l : Launch a g) : Lid a g (1.7e-6 * dial.W) :=
  ⟨l.valid, by rungs [walls], fun v _ z => l.mix _ _ z⟩

variable {b j : K}

theorem Lid.wall (t : Lid a g b) : Terrace.wall.Bound dial b := by
  rungs [walls, t.bounds]

theorem Lid.earn (t : Lid a g b) (z : x ∈ gap) (top : x ∈ above b) :
    x ∈ threshold := by
  unfold threshold
  change Fuzzy (1.68e-6 * aheadDay.dial.W) (level x) ∧
    Fuzzy (level x) (2 * aheadDay.dial.Hdiam)
  change Fuzzy b (level x) at top
  rw [dial_days]
  rungs [z, top, t.bounds]

theorem Lid.shade (t : Lid a g b) (v) (hj : j ≤ 980) (z : x ∈ shade b j) :
    g v x = LastBed.g v x := by
  rw [t.mix v z.1.1]
  symm
  apply Part.earn.same
  change Fuzzy (1.68e-6 * aheadDay.dial.W) (level x) ∧
    Fuzzy (level x) (2.5 * aheadDay.dial.Hdiam) ∧ ¬ aheadDay.dial.Admit layout.ann 980 x
  rw [dial_days]
  exact ⟨z.1.1.trans_left t.bounds.1, z.1.2.trans_right (by rungs []), excludes z.2 hj⟩

abbrev baseGoal := today.f * today.page.v 234

namespace Rider

theorem collect_paid (c : Rider r m a g f)
    (loc : Here layout.ann dial stn U) (fee : Fee) (ok : stn.compat fee m .paid)
    (q : ℝ) (cost : p ≤ fee.amount aheadDay.year ∧ p ≤ q - debit aheadDay.year)
    (near : ∀ x ∈ U, Price q (g v x - LastBed.g v x))
    (z : x ∈ U) (earn : Price p ((dividend.prize v).E x)) :
    Price p (f v x) :=
  price_cmat_iff.mp (via (c.compare loc fee ok q cost
    (h := LastBed.g) (.paid Part.last) near z) earn)

theorem shade_paid (c : Rider r m a g f) (t : Lid a g b)
    (aisle : Aisle) (hj : aisle.Bound j)
    (fee : Fee) (ok : (Station.band .wall aisle).compat fee m .paid)
    (cost : p ≤ fee.amount aheadDay.year)
    (z : x ∈ shade b j) (earn : Price p ((dividend.prize v).E x)) :
    Price p (f v x) :=
  c.collect_paid (.shady t.wall hj) fee ok (p + debit aheadDay.year)
    ⟨cost, (add_sub_cancel_right ..).ge⟩
    (fun _ e => by rw [t.shade _ hj.weaken.2 e, sub_self]; exact Price.zero) z earn

end Rider

structure PaidTop (M S : Bed → Bed) (g : Bed) (v : K) (x : K4) : Prop where
  all : Price baseGoal (M g v x)
  rim : ¬ ap 970 x → Price (10 * rimGoal) (M g v x)
  dark : ¬ ap 390 x → Price (10 * highGoal) (S g v x)

theorem Policy.paid (w : Policy r M S) (t : Lid a g b) (v) (z : x ∈ gap)
    (top : x ∈ above b) : PaidTop M S g v x := by
  have ht := t.earn z top
  have high := price_matrix_iff.mpr (Part.earn.high v x ht).1
  constructor
  · exact (w.idle t.trial).collect_paid (.above t.wall) .ward rfl (today.year.cheap 0 / 3)
      (by fare) (fun y hy => by rw [t.mix _ hy]; exact (Part.last.price v y).sub_symm)
      top (high.mono (by fare))
  · intro k
    exact (w.idle t.trial).shade_paid t .edge (by norm_num [Aisle.Bound]) .ward rfl
      (by fare) (shade_mem z top k) high
  · intro k
    have clear : ¬ aheadDay.dial.Admit layout.ann 390 x := by rwa [dial_days]
    exact (w.other t.trial).shade_paid t .dark (by norm_num [Aisle.Bound]) .royal rfl
      (by fare) (shade_mem z top k) (price_matrix_iff.mpr (Part.earn.clear v x ht clear).1)

/-! ## Specifying the sweep

Blend the two equations and sweep with a source: subtract the initial
value of this same blend near the top of the window. Thus we don't
have to be able to afford a cutoff error past the paid price.
-/

structure Shade (δ : K4 → K) : Prop extends Mask δ where
  active {x : K4} : x ∈ gap → δ x ≠ 0 → ¬ ap 590 x
  dark {x : K4} : ¬ ap 390 x → δ x = 1

theorem shade_exists : ∃ δ, Shade δ := by
  obtain ⟨β, v⟩ := TurnTheory.visage climate (by norm_num : (0 : K) ≤ 584)
  refine ⟨1 - β, ⟨(mask_angle v).compl, ?_, ?_⟩⟩
  · intro x z ne k
    have lit := v.on (by depths [win_zone (gap_zone z)]) (admits k (by norm_num))
    exact ne (sub_eq_zero.mpr lit.symm)
  · intro x h
    have : β x = 0 := by
      by_contra ne
      exact h (admits (v.support ne) (by norm_num))
    exact (show 1 - β x = 1 by rw [this, sub_zero])

abbrev tint := tap (1.72e-6 * dial.W) (1.78e-6 * dial.W)

theorem tint_mask : Mask tint := mask_pos (by rungs [])

theorem tint_top (k : tint x ≠ 0) : x ∈ above (1.7e-6 * dial.W) := by
  change Fuzzy _ (level x)
  by_contra h
  exact k (tap_zero (by rungs []) (by rungs [h]))

theorem tint_one (k : Fuzzy sw.t (level x)) : tint x = 1 :=
  tap_one (by rungs []) (by rungs [walls, k])

def blend (M S : Bed → Bed) (δ : K4 → K) (g : Bed) :=
  M g - cut δ (M g - S g)

def target (M S : Bed → Bed) (δ : K4 → K) (g₀ h : Bed) :=
  blend M S δ (g₀ + h) - cut tint (blend M S δ g₀)

variable {δ : K4 → K}

section
variable (w : Policy r M S) (d : Shade δ)
include w d

theorem clear_blend (t : Trial a g) : Clear (blend M S δ g) :=
  let hh := (w.idle t).clear
  hh.sub ((hh.sub (w.other t).clear).cut d.toMask)

variable (l : Launch a g₀)
include l

theorem clear_target (h : sw.Fix e) : Clear (target M S δ g₀ e) :=
  (clear_blend w d (l.add h)).sub ((clear_blend w d l.valid).cut tint_mask)

theorem spec : sw.Spec lamb g₀ (target M S δ g₀) where
  lam := l.lam
  order := by rungs [walls]
  room := by fare
  sound := l.valid.sound
  deck := l.valid.clear.deck
  regular _ h := (clear_target w d l h).reg
  deck_out _ h := (clear_target w d l h).deck
  start v x z := by
    have p : Price (sw.p + win.fee) (blend M S δ g₀ v x) :=
      blend_price (d.price x) ((w.idle l.valid).start l v z) ((w.other l.valid).start l v z)
    rw [target, add_zero]
    exact p.sub (cut_price (tint_mask.price x) p)
  lip e e' h h' k _ p v x z := by
    have near (v x) : Price k ((g₀ + e) v x - (g₀ + e') v x) := by
      change Price k (g₀ v x + _ - (g₀ v x + _))
      rw [add_sub_add_left_eq_sub]
      exact p v x
    exact affine_lip (d.price x)
      ((w.idle (l.add h)).lip (w.idle (l.add h')) near v z)
      ((w.other (l.add h)).lip (w.other (l.add h')) near v z) _
  untouched e h b hb hu same v x _ z := by
    change ¬ Fuzzy (level x) b at z
    change Price _ (blend M S δ (g₀ + e) v x - tint x • blend M S δ g₀ v x)
    rw [tint_one (by rungs [hb, z]), one_smul]
    have eq (y) (k : Fuzzy b (level y)) : (g₀ + e) v y = g₀ v y :=
      (show g₀ v y + e v y = _ from by rw [same v y k, add_zero])
    exact blend_sub (d.price x)
      ((w.idle (l.add h)).top_same (w.idle l.valid) hb hu v eq z)
      ((w.other (l.add h)).top_same (w.other l.valid) hb hu v eq z)

end

/-! ## Collecting -/

def Won (M S : Bed → Bed) (δ : K4 → K) (g₀ g : Bed) : Prop :=
  ∀ v x, x ∈ gap → Price (sw.q - win.fee)
    (win.proj x (blend M S δ g v x - tint x • blend M S δ g₀ v x))

theorem win_exists (w : Policy r M S) (d : Shade δ) (l : Launch a g₀) :
    ∃ g, Trial a g ∧ Won M S δ g₀ g := by
  obtain ⟨h, y, p⟩ := SmearTheory.smear good (spec w d l)
  exact ⟨_, l.add y, fun v x z => p _ _ (gap_zone z) z.1⟩

structure Sector (U : Region) : Prop extends win.Sector sw.l' win.u U where
  wedge : Erase.Wedge U
  gap : U ⊆ gap

theorem sector_gap : Sector gap where
  toSector := gap_sector
  gap := Set.Subset.rfl
  wedge := {
    low := by
      intro x z
      change Fuzzy (1e-19 * aheadDay.dial.Ldiam) _
      rw [dial_days]
      exact z.1
    high := by
      intro x z
      change Fuzzy _ (1.94e-6 * aheadDay.dial.W)
      rw [dial_days]
      exact z.2
    spacious := Spacious.strip (z := aheadDay) (b := sw.l') (t := win.u)
      (by rw [dial_days]; exact Fuzzy.refl _) (by rw [dial_days]; rungs [walls]) }

theorem sector_rim (j) : Sector (rim j) where
  toSector := rim_sector j
  gap := Set.inter_subset_left
  wedge := {
    low z := sector_gap.wedge.low z.1
    high z := sector_gap.wedge.high z.1
    spacious := by
      rintro x y ⟨z, out⟩ m e
      refine ⟨sector_gap.wedge.spacious z m e, fun k => out ?_⟩
      have carry : Carries layout.ann aheadDay x y := m
      specialize carry (zone_tube (win_zone (gap_zone z))) j
      rw [dial_days] at carry
      exact carry k }

section
variable {F : Bed → Bed} {L : K → Raw.Layer}

theorem recover (l : Launch a g₀) (t : Trial a g) (won : Won M S δ g₀ g)
    (U : Region) (s : Sector U)
    (c : Rider r m a g (F g)) (served : Served L g (F g))
    (k : Fee) (recovers : ∀ v, (L v).Rec U (k.amount aheadDay.year) aheadDay.year.spin)
    (p : ℝ) (ceiling : p ≤ sw.q ∧ p ≤ k.amount aheadDay.year)
    (tracks : ∀ {g}, Trial a g → ∀ v x, x ∈ U → Price p (F g v x - blend M S δ g v x))
    (paid : ∀ {g b}, Lid a g b → ∀ v x, x ∈ U → x ∈ above b → Price p (F g v x)) :
    ∀ v x, x ∈ U → Price ((p - win.fee) - 100000 * win.fee) (F g v x) := by
  refine SmearTheory.collect good t.sound served.clear.reg s.toSector
    (fun v _ z => c.base l v (s.subset z)) ?_ ?_ ?_
  · intro v x z
    have k₀ : Price p (tint x • blend M S δ g₀ v x) := by
      by_cases k : tint x = 0
      · rw [k, zero_smul]
        exact Price.zero
      exact cut_price (tint_mask.price x) (via (tracks l.valid v x z).sub_symm
        (paid l.lid v x z (tint_top k)))
    refine via ?_ ((won v x (s.gap z)).mono (sub_le_sub_right ceiling.1 _))
    rw [← Smear.Window.proj_sub, ← sub_add]
    exact SmearTheory.charge good (s.subset z) ((tracks t v x z).add k₀)
  · intro v x z hh
    refine (paid t.lid v x z ?_).mono (sub_le_self _ good.fee_pos.le)
    change Fuzzy _ (win.b.level x)
    rw [hh]
    rungs [walls]
  · intro u hu paid v x z
    obtain ⟨_, dd⟩ := served.answers v
    have rr := recovers v dd (p := u) (fun y hy => (paid v y hy).cmat) x z
    rw [div t.clear served.clear v (s.subset z), price_cvec_iff] at rr
    refine rr.mono ((sub_le_self _ good.fee_pos.le).trans (le_min ?_ ?_))
    · exact hu.2.trans ((sub_le_self _ good.fee_pos.le).trans ceiling.2)
    · exact le_add_of_nonneg_right (by fare)

end

namespace Won

variable (w : Policy r M S) (d : Shade δ)
include w d

theorem follows (t : Trial a g) (v x) (z : x ∈ gap) :
    Price (10 * rimGoal) (M g v x - blend M S δ g v x) := by
  change Price _ (M g v x - (M g v x - δ x • (M g v x - S g v x)))
  rw [sub_sub_cancel]
  by_cases k : δ x = 0
  · rw [k, zero_smul]; exact Price.zero
  exact cut_price (d.price x) (w.cutover t v z (d.active z k))

variable (l : Launch a g₀) (t : Trial a g) (won : Won M S δ g₀ g)
include l t won

theorem center (v) (z : x ∈ gap) :
    Price (today.f * today.page.v 233.9999) (M g v x) :=
  (recover l t won gap sector_gap (w.idle t) (w.main t.toWarm)
    .ward (fun v => Lease.idle_rec _ v sector_gap.wedge) baseGoal (by fare)
    (fun y v x z => (follows w d y v x z).mono (by fare))
    (fun k v _ z h => (w.paid k v z h).all) v x z).mono (by fare)

theorem outside (v) (z : x ∈ rim 970) :
    Price (9.99 * rimGoal) (M g v x) :=
  (recover l t won (rim 970) (sector_rim _) (w.idle t) (w.main t.toWarm)
    .ward (fun v => Lease.idle_rec _ v (sector_rim _).wedge) (10 * rimGoal) (by fare)
    (fun y v x z => follows w d y v x z.1)
    (fun k v _ z h => (w.paid k v z.1 h).rim z.2) v x z).mono (by fare)

theorem side (v) (z : x ∈ rim 580) :
    Price (9.99 * rimGoal) (S g v x) :=
  via ((w.cutover t v z.1 (excludes z.2 (by norm_num))).mono (by fare)).sub_symm
    (outside w d l t won v ⟨z.1, excludes z.2 (by norm_num)⟩)

theorem dark (v) (z : x ∈ rim 390) :
    Price (9.99 * highGoal) (S g v x) := by
  refine (recover l t won (rim 390) (sector_rim _) (w.other t) (w.side t.toWarm)
    .royal (fun v => Lease.side_rec v .royal (sector_rim _).wedge ?_)
    (10 * highGoal) (by fare) ?_
    (fun k v _ z h => (w.paid k v z.1 h).dark z.2) v x z).mono (by fare)
  · intro _ y z
    change ¬ aheadDay.dial.Admit layout.ann 390 y
    rw [dial_days]
    exact z.2
  · intro g t v x z
    change Price _ (S g v x - (M g v x - δ x • (M g v x - S g v x)))
    rw [d.dark z.2, one_smul, sub_sub_cancel, sub_self]
    exact Price.zero

end Won

theorem turn_price (a : Sky) (v : Price p (f (a 2) (a.turn.pos x))) :
    Price p (turnBed f a x) :=
  unmat_price a v.cmat

theorem gap_turn (a : Sky) (z : x ∈ gap) : a.turn.pos x ∈ gap := by
  change turn (a 0) (a 1) x ∈ gap
  rw [gap_iff, level_turn]
  exact z

theorem rim_turn (a : Sky) (z : x ∈ gap) (h : ¬ ap j x) :
    a.turn.pos x ∈ rim j :=
  ⟨gap_turn _ z, mt ((through_turn 0 _ _).same (win_zone (gap_zone z))).mp h⟩

set_option linter.unusedSectionVars true in
public theorem solve (w : Policy r M S) (l : Launch a g₀) :
    ∃ g, Sealed layout today aheadDay ground MixBed.g a g
      (turnBed (M g)) (turnBed (S g)) := by
  obtain ⟨δ, d⟩ := shade_exists
  obtain ⟨g, t, u⟩ := win_exists w d l
  exact ⟨g, {
    toWarm := t.toWarm
    mix := t.mix
    near := t.near
    main _ _ z := turn_price _ (Won.center w d l t u _ (gap_turn _ z))
    rim _ _ z h := turn_price _ (Won.outside w d l t u _ (rim_turn _ z h))
    inner _ _ z h := turn_price _ (Won.side w d l t u _ (rim_turn _ z h))
    outer _ _ z h := turn_price _ (Won.dark w d l t u _ (rim_turn _ z h))
  }⟩

end proof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Wax
