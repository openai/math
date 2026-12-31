module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Panorama
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Half-surveys and the overlap

Low recovery (ADS `jbelt`). Here we handle the deterministic
facet of one bootstrap price improvement: turn flux and the
hard-soft tests into bounds on the defects by the divergence
mechanism (`Sheets.Ready.defect`). This reduces the conclusion
to recovering the metric mismatch from its linearized equation
(`middle_equation`, `advance`).

Zones for the two half-recovery arguments. We arrange that their
intersection is made by a thickened interval in the lane coordinate.
This way we can recover the metric mismatch on the intersection using
the strip-by-strip test of `Soft.Test.recover`. The mismatch strategy
(`Sheets.Seam`, `mend`, `Ready.step`) is to isolate each tone by
averaging translates (`isolate`) and feed these test equations and
the seam observations into the linear recovery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

section

open ZoomCalc Filter
open scoped ZoomCalc.Tablet FastAdd Matrix

variable [Zoom]

open Soft (lane)
open Recoil

/-- Lower bound −1, allowing an infinitesimal power margin. -/
def Allows (x : K) : Prop := ∃ t, High 0 (t+1) ∧ t ≤ x

/-- Intersection parameter set. -/
def middle : Set K := {x | Allows x ∧ Allows (-x)}

namespace Allows

variable {x y a : K}

theorem mono (h : Allows x) (hy : x ≤ y) : Allows y := by
  obtain ⟨t, ht, l⟩ := h
  exact ⟨t, ht, l.trans hy⟩

theorem of_le (hx : -1 ≤ x) : Allows x :=
  ⟨-1, by rw [neg_add_cancel]; exact High.zero, hx⟩

theorem of_nonneg (hx : 0 ≤ x) : Allows x :=
  of_le ((neg_nonpos.mpr zero_le_one).trans hx)

theorem or_neg (x : K) : Allows x ∨ Allows (-x) :=
  (le_total 0 x).imp of_nonneg (fun h => of_nonneg (neg_nonneg.mpr h))

theorem move (h : Allows x) (hy : High 0 (y-x)) : Allows y := by
  obtain ⟨t, ht, l⟩ := h
  refine ⟨y-x+t, ?_, ?_⟩
  · rw [add_assoc]; exact hy.add ht
  · exact le_trans (add_le_add_right l _) (sub_add_cancel y x).le

theorem adjust (h : Allows x) (ha : High 0 (a-1)) (hpos : 0 ≤ a) :
    Allows (x * a) := by
  obtain ⟨t, ht, l⟩ := h
  refine ⟨t*a, ?_, mul_le_mul_of_nonneg_right l hpos⟩
  have pa : Price 0 a := by simpa using ha.price.add (Price.one (A := K))
  rw [show t*a+1 = (t+1)*a-(a-1) by ring]
  exact (show High 0 ((t+1)*a) by simpa using ht.mul_price pa).sub ha

theorem bound (h : Allows x) : -2 ≤ x := by
  obtain ⟨t, ht, l⟩ := h
  have q := ht.abs_lt (ExactPrice.one (A := K)).low
  rw [abs_one, abs_lt] at q
  have p := sub_le_iff_le_add.mpr q.1.le
  rw [← neg_add', one_add_one_eq_two] at p
  exact p.trans l

theorem shrink (h : Allows x) (ha : 0 ≤ a) (ha1 : a ≤ 1) : Allows (a * x) := by
  rcases le_total 0 x with hx | hx
  · exact of_nonneg (mul_nonneg ha hx)
  · exact h.mono ((one_mul _).ge.trans (mul_le_mul_of_nonpos_right ha1 hx))

end Allows

namespace middle

theorem zero : 0 ∈ middle := by
  simp only [middle, Set.mem_ofPred_eq, neg_zero, and_self]
  exact Allows.of_nonneg le_rfl

theorem small (x : K) (hx : x ∈ middle) : |x| ≤ 2 :=
  abs_le.mpr ⟨hx.1.bound, neg_le_neg_iff.mp hx.2.bound⟩

theorem disc {p : ℝ} (hp : 0 ≤ p) (x : K) (hx : x ∈ middle) : disc p x ⊆ middle := by
  intro y hy
  have h : High 0 (y-x) := High.mono hy hp
  exact ⟨hx.1.move h, hx.2.move (by rw [← neg_sub']; exact h.neg)⟩

theorem shrink (x : K) (hx : x ∈ middle) (a : K) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a*x ∈ middle :=
  ⟨hx.1.shrink ha ha1, by rw [← mul_neg]; exact hx.2.shrink ha ha1⟩

end middle

private theorem div_sub [ArcTheory] {a b : MF} {X} (ha : HolAt a X) (hb : HolAt b X) (g : MF) :
    Raw.div g (a - b) X = Raw.div g a X - Raw.div g b X := by
  have diff (k) : EE.Spot.dm (a - b) X k = EE.Spot.dm a X k - EE.Spot.dm b X k := by
    have t : HolAt (a-b) X := ha.sub hb
    rw [dm_eq t, dm_eq ha, dm_eq hb]
    exact ha.difZ_sub hb _
  funext i
  simp only [Pi.sub_apply, Raw.div, EE.Spot.divDen, EE.divDen, diff, Matrix.sub_apply,
    mul_sub, Finset.sum_sub_distrib, sub_add_sub_comm]

variable [Request] [Design] [Forecast]

/-! ## Zone geometry -/

/-- Half-zone used for recovery. -/
def zone (s : Stage) (c : Chamber) (e : ℤˣ) : Set K4 :=
  {X | X ∈ c.lowΩ s ∧ Allows ((e : ℤ) * lane s X)}

/-- Coefficient for this side in the spliced metric. -/
def shutter (s : Stage) (e : ℤˣ) (X : K4) :=
  if e = 1 then snap (lane s X) else 1 - snap (lane s X)

/-- Testing edge of this side. -/
def edge (s : Stage) (e : ℤˣ) := if e = 1 then right s else left s

/-- Recovery chart information. -/
structure Chart (s : Stage) (c : Chamber) : Prop where
  valid : s.Valid
  inside : Inside s c (0.70 * s.front)
  price (x) : ExactPrice 0 (s.ξ x)

variable {s : Stage} {c : Chamber} {e : ℤˣ} {X Y : K4}

theorem chart [RecoveryKit] [PlaneTheory] {G : Rest} (hs : s.Valid) (hc : c.Proper s G) :
    Chart s c := by
  refine ⟨hs, RecoveryKit.inside hc ?_, fun x => (hs.frame.plane.bounds.ξ_unit x).exactPrice⟩
  have hp : 0 < s.front := mon_pos _
  constructor
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) hp.le
  · exact mul_le_mul_of_nonneg_right (by norm_num) hp.le

theorem zone_subset : zone s c e ⊆ half s c e :=
  fun _ h => ⟨h.1, h.2.bound⟩

theorem zone_cases (h : X ∈ c.lowΩ s) :
    X ∈ zone s c 1 ∨ X ∈ zone s c (-1) := by
  simpa [zone, h] using Allows.or_neg (lane s X)

theorem shutter_price (s e X) : Price 0 (shutter s e X) := by
  unfold shutter
  split
  · exact Price.smoothTransition _
  · exact Price.one.sub (Price.smoothTransition _)

theorem shutter_one (h : 1 ≤ (e : ℤ) * lane s X) :
    shutter s e X = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [shutter, ite_eq_left rfl]
    apply K.smoothTransition.one_of_one_le
    simpa using (show (1+1 : K)/2 ≤ _ from
      div_le_div_of_nonneg_right (add_le_add_left (show 1 ≤ lane s X by simpa using h) _) (by norm_num))
  · rw [shutter, ite_eq_right (by decide), sub_eq_self]
    apply K.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by simpa [← le_neg_iff_add_nonpos_left] using h)
      (by norm_num)

theorem shutter_neg (s e X) :
    shutter s (-e) X = 1 - shutter s e X := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [shutter, shutter, ite_eq_right (by decide), ite_eq_left rfl]
  · rw [neg_neg, shutter, shutter, ite_eq_left rfl, ite_eq_right (by decide), sub_sub_cancel]

theorem allows_of_shutter (h : shutter s e X ≠ 0) :
    Allows ((e : ℤ) * lane s X) := by
  refine Allows.of_le (le_of_not_gt fun g => h ?_)
  have h' : 1 ≤ (((-e : ℤˣ) : ℤ) : K) * lane s X := by simpa using neg_le_neg g.le
  have e := shutter_one h'
  rwa [shutter_neg, sub_eq_self] at e

theorem zone_meet (h : X ∈ zone s c e) (h' : X ∈ zone s c (-e)) :
    lane s X ∈ middle := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact ⟨by simpa using h.2, by simpa using h'.2⟩
  · exact ⟨by simpa using h'.2, by simpa using h.2⟩

namespace Chart

variable (h : Chart s c)

include h

theorem ξ_pos (x) : 0 < s.ξ x :=
  h.valid.frame.plane.ξ_pos x

theorem strip_low (hx : X ∈ strip s) : X ∈ c.lowΩ s :=
  (h.inside.inner X hx.1 hx.2).1

theorem allows_disc [ArcTheory] (hx : Allows ((e : ℤ) * lane s X))
    (hy : Y ∈ disc (width s) X) :
    Allows ((e : ℤ) * lane s Y) := by
  have cw : s.fy s.geom ≤ width s := by xpay s.weight_pos []
  have hw : High (s.fy s.geom) (Y-X) := High.mono hy cw
  have h3 : High 0 (s.ξ (Y 3)-s.ξ (X 3)) := by
    simpa using! (h.valid.frame.plane.ξ_reg.uniform.hol (X 3)).high_sub_disc
      (fun x _ => (h.price x).price) (hw.apply 3) mem_disc_self (hw.apply 3)
  have nh := (h.ξ_pos (Y 3)).ne'
  have hd : High 0 (s.ξ (X 3) / s.ξ (Y 3) - 1) := by
    rw [div_sub_one nh, div_eq_mul_inv]
    simpa using h3.neg.mul_price (h.price (Y 3)).inv.price
  apply (hx.adjust hd (div_nonneg (h.ξ_pos _).le (h.ξ_pos _).le)).move
  rw [mul_assoc, ← mul_sub]
  simp only [lane]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (h.ξ_pos _).ne', ← sub_div, div_eq_mul_inv]
  have h2 := (hw.mono (by xpay s.weight_pos []) : High 0 (Y-X)).apply 2
  simpa using (Price.intCast (e : ℤ)).mul_high (h2.mul_price (h.price _).inv.price)

theorem span [ArcTheory] (e) : Span s (zone s c e) := by
  refine ⟨fun X hx Y hy => ⟨h.inside.span.thick X hx.1 hy, h.allows_disc hx.2 hy⟩,
    fun X hx a => ⟨h.inside.span.axial X hx.1 a, ?_⟩, fun X hx => h.inside.span.short X hx.1⟩
  simpa [lane, up, shift4] using hx.2

theorem axis_price (hl : lane s X ∈ middle) : Price 0 (X 2) := by
  have pl : Price 0 (lane s X) :=
    (Price.ofNat 2).of_abs_le (by simpa using middle.small _ hl)
  have px := pl.mul (h.price (X 3)).price
  rw [lane, div_mul_cancel₀ _ (h.ξ_pos _).ne'] at px
  simpa using px

theorem middle_strip (hl : lane s X ∈ middle) : X ∈ strip s :=
  h.inside.middle _ ((h.axis_price hl).mono (by xpay s.weight_pos []))

theorem of_middle (hl : lane s X ∈ middle) (e) : X ∈ zone s c e := by
  refine ⟨h.strip_low (h.middle_strip hl), ?_⟩
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using hl.1
  · simpa using hl.2

theorem reaches (e : ℤˣ) : Reaches (zone s c e) (edge s e) := by
  have r : Reaches (c.lowΩ s) (edge s e) := by
    rw [edge]
    split
    · exact h.inside.quiet
    · exact h.inside.active
  intro X hx y hy
  refine ⟨r X hx.1 y hy, ?_⟩
  simp only [lane, Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  have q := hx.2
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp at q ⊢
    rcases Set.mem_uIcc.mp hy with l | l
    · exact .of_nonneg (div_nonneg ((right_pos s).le.trans (by simpa [edge] using l.1)) (h.ξ_pos _).le)
    · exact q.mono (div_le_div_of_nonneg_right l.1 (h.ξ_pos _).le)
  · simp at q ⊢
    rcases Set.mem_uIcc.mp hy with l | l
    · exact q.mono (neg_le_neg (div_le_div_of_nonneg_right l.2 (h.ξ_pos _).le))
    · rw [edge, ite_eq_right (by decide)] at l
      exact .of_nonneg (neg_nonneg.mpr
        (div_nonpos_of_nonpos_of_nonneg (l.2.trans (left_neg s).le) (h.ξ_pos _).le))

end Chart

/-! ## Outer zones -/

def outside (s : Stage) (c : Chamber) (e : ℤˣ) :=
  zone s c e \ zone s c (-e)

theorem shutter_out (hx : X ∈ outside s c e) : shutter s e X = 1 := by
  by_contra hn
  have hn' : shutter s (-e) X ≠ 0 := by simpa [shutter_neg, sub_eq_zero] using Ne.symm hn
  exact hx.2 ⟨hx.1.1, allows_of_shutter hn'⟩

namespace Chart

variable (h : Chart s c)

include h

theorem outside_disc [ArcTheory] (hx : X ∈ outside s c e) :
    disc (width s) X ⊆ outside s c e :=
  fun Y hy => ⟨(h.span e).thick _ hx.1 hy, fun hy' =>
    hx.2 ((h.span _).thick Y hy' (by rw [mem_disc, ← neg_sub]; exact High.neg hy))⟩

private theorem far (hx : X ∈ c.lowΩ s) (sgn : 0 ≤ (e : ℤ) * X 2)
    (big : ¬Price 0 (X 2)) : X ∈ outside s c e := by
  have pos : 0 ≤ (e : ℤ) * lane s X := by
    rw [lane, ← mul_div_assoc]
    exact div_nonneg sgn (h.ξ_pos _).le
  have hz : X ∈ zone s c e := ⟨hx, Allows.of_nonneg pos⟩
  refine ⟨hz, fun hz' => big ?_⟩
  exact h.axis_price (zone_meet hz hz')

theorem edge_out (hx : X 2 = edge s e) : X ∈ outside s c e := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [edge, ite_eq_left rfl] at hx
    refine h.far (h.strip_low ?_) ?_ ?_
    · exact ⟨(left_lt s).le.trans hx.ge, hx.le⟩
    · simpa [hx] using (right_pos s).le
    · rw [hx]; unfold right
      intro p
      exact (not_le_of_gt (by xpay s.weight_pos [])) (p.le ((ExactPrice.mon _).div (.mon _)).low)
  · rw [edge, ite_eq_right (by decide)] at hx
    refine h.far (h.strip_low ?_) ?_ ?_
    · exact ⟨hx.ge, hx.le.trans (left_lt s).le⟩
    · simpa [hx] using (left_neg s).le
    · rw [hx]; unfold left
      intro p
      exact (not_le_of_gt (by xpay s.weight_pos [])) (p.le ((ExactPrice.mon _).neg.div (.mon _)).low)

theorem wing_strip (hw : wing s e (X 2) ≠ 0) : X ∈ strip s := by
  obtain ⟨hl, hi⟩ := wing_bounds hw
  have pos := (mon_pos _).le.trans hl.le
  have p := ((Price.ofNat 2).mul (Price.mon _)).of_le pos hi.le
  apply h.inside.middle
  have q : Price (-(radius s)) ((e : ℤ) * X 2) := p.mono (by xpay s.weight_pos [])
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using q
  · simpa using q.neg

theorem wing_out (hw : wing s e (X 2) ≠ 0) : X ∈ outside s c e := by
  have hl := (wing_bounds hw).1.le
  refine h.far (h.strip_low (h.wing_strip hw)) ((mon_pos _).le.trans hl) (fun p => ?_)
  have q := ((Price.intCast _).mul p).of_le (mon_pos _).le hl
  exact (not_le_of_gt (by xpay s.weight_pos [])) (q.le (ExactPrice.mon _).low)

end Chart

/-! ## Splicing -/

section

variable (s) (f : ℤˣ → MF)

theorem splice_of_shutter (w : shutter s e X = 1) :
    splice s f X = f e X := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [shutter, ite_eq_left rfl] at w
    simp [splice, w]
  · rw [shutter, ite_eq_right (by decide), sub_eq_self] at w
    simp [splice, w]

theorem splice_price {p : ℝ}
    (hp : ∀ X, lane s X ∈ middle → Price p (f 1 X - f (-1) X))
    (hx : X ∈ zone s c e) :
    Price p (f e X - splice s f X) := by
  by_cases hz : X ∈ zone s c (-e)
  · have d := hp X (zone_meet hx hz)
    unfold splice
    have a := Price.smoothTransition ((lane s X + 1) / 2)
    change Price 0 (snap (lane s X)) at a
    rcases Int.units_eq_one_or e with rfl | rfl
    · convert (show Price p _ from ((Price.one.sub a).smul d).mono (zero_add _).ge) using 1
      simp only [sub_smul, one_smul, smul_sub]; abel
    · convert (show Price p _ from (a.smul d).neg.mono (zero_add _).ge) using 1
      simp only [sub_smul, one_smul, smul_sub]; abel
  · rw [splice_of_shutter s f (shutter_out ⟨hx, hz⟩), sub_self]
    exact Price.zero

private theorem join (X) : splice s f X =
    shutter s (-1) X • f (-1) X + shutter s 1 X • f 1 X := by
  rw [shutter, shutter, ite_eq_right (by decide), ite_eq_left rfl]
  rfl

theorem splice_difZ [ArcTheory] (reg : ∀ e, HolAt (f e) X) (j : Fin 4) (hj : j = 0 ∨ j = 1) :
    difZ (splice s f) X (Pi.single j 1) =
      shutter s (-1) X • difZ (f (-1)) X (Pi.single j 1) +
      shutter s 1 X • difZ (f 1) X (Pi.single j 1) := by
  rw [← (reg _).difZ_const_smul, ← (reg _).difZ_const_smul,
    ← ((HolAt.const _).smul (reg _)).difZ_add ((HolAt.const _).smul (reg _))]
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [join]
  have q : lane s (X + t • Pi.single j 1) = lane s X := by
    rcases hj with rfl | rfl <;> simp [lane]
  simp only [shutter, q]

end

/-! ## Recovery on the halves

Deterministic part of a price improvement. We have

* invariant prices `d` for the density and for the mismatch at the
  middle, with an upper bound on `d`;
* the metric and both sheets close to the nominal (Penrose-scaled) pilot,
  at the perturbation price;
* the comparison rule (`Opening`) for the metric and for residuals,
  giving errors through a high price not participating in the bootstrap.

After recovering the missing tangential (light) equations and
edge leak to a much improved price (a separate argument), we can
recover the full defect `D` on each half; this feeds back to the
middle mismatch equation. To avoid losses at boundaries, we take
the zones and the overlap to be stable under small perturbations.

Prices below are in `fy` units as elsewhere, e.g. allow a regularity
width-cost of `v 202`; perturbative smallness `v 218`; gain
`v 215` recovering the defect; aim for at least `v 210` on overall
price improvement.
-/

open Raw (PriceOn)
open T.Glide (Adapted)

/-- Width allowance for recovery. -/
abbrev fee (s : Stage) := s.fy (s.v 202)
/-- Price for the small perturbation. -/
abbrev pad (s : Stage) := s.fy (s.v 218)

/-- Data for half-sheet recovery. -/
structure Sheets (s : Stage) (c : Chamber) where
  g0 : MF
  F0 : MF
  h : ℤˣ → MF
  D : ℤˣ → MF

namespace Sheets

variable (p : Sheets s c)

/-- Metric and density in pen coordinates. -/
abbrev g : MF := c.pullG s p.g0
abbrev F : MF := c.carry s p.F0

def delta : MF := p.h 1 - p.h (-1)

structure Ready (G : Rest) : Prop extends Chart s c where
  currency : c.Currency s.toParams
  calm : Soft.Calm s G
  earns : c.Earns s G p.g0 p.F0
  opening : Opening s G c p.g p.F p.h p.D
  gross (e : ℤˣ) : PriceOn (zone s c e) (pad s) (p.h e - (G.pen s.α).gc)
  uniform (e : ℤˣ) : UniformZ (fee s) (p.h e)
  sym (e : ℤˣ) : SymF (p.h e)
  uniformD (e : ℤˣ) : UniformZ (fee s) (p.D e)
  symD (e : ℤˣ) : SymF (p.D e)

structure Paid (d : ℝ) : Prop where
  bulk : PriceOn (c.lowΩ s) d p.F
  mid : ∀ X, lane s X ∈ middle → Price d (p.delta X)

variable {p} {G : Rest} {d : ℝ}

theorem Paid.mono (hp : p.Paid d) {d'} (le : d' ≤ d) : p.Paid d' :=
  ⟨hp.bulk.mono le, fun X hx => (hp.mid X hx).mono le⟩

namespace Ready
open scoped DPrice

variable (r : p.Ready G)

include r

theorem tool : c.toolWidth ≤ fee s := by xpay s.weight_pos [r.currency.future]

theorem slack : s.fy (s.v 232) ≤ 0.01 * c.p := by
  simp only [Chamber.p, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay s.weight_pos [r.currency.future, r.currency.advance]

theorem margin (hd : d ≤ 40.6 * c.p) :
    d + s.fy (s.v 232) ≤ 40.84 * c.p := by
  linarith only [hd, r.slack, show 0 ≤ s.fy (s.v 232) by xpay s.weight_pos []]

theorem shift (hm : ∀ X, lane s X ∈ middle → Price d (p.delta X)) :
    PriceOn (zone s c e) d (p.h e - p.g) := by
  intro X hx
  rw [Pi.sub_apply, r.opening.splice hx.1]
  exact splice_price s p.h hm hx

theorem small_mid (X) (hx : lane s X ∈ middle) : Price (pad s) (p.delta X) := by
  have hr (e) := r.gross e _ (r.of_middle hx _)
  simpa only [delta, Pi.sub_apply, sub_sub_sub_cancel_right] using (hr 1).sub (hr (-1))

theorem small_g : PriceOn (zone s c e) (pad s) (p.g - (G.pen s.α).gc) := by
  simpa only [sub_sub_sub_cancel_left] using (r.gross e).sub (r.shift r.small_mid)

theorem start : ∃ d, p.Paid d := by
  obtain ⟨d, h⟩ := r.earns.moderate
  exact ⟨min d (pad s), h.mono (min_le_left ..), fun X hx =>
    (r.small_mid X hx).mono (min_le_right ..)⟩

theorem reg_g : Adapted (fee s) (c.lowΩ s) p.g :=
  r.earns.g_adapted.mono r.tool

theorem patch_g (hx : X ∈ c.lowΩ s) : Raw.Patch (fee s) p.g X :=
  (r.earns.near.patch _ hx).mono r.tool

private theorem lam : Price (-fee s) ((G.pen s.α).lam : KC) := by
  apply Price.ofK
  exact (((Price.mon _).pow 2).mul r.calm.timber.lam_price).mono (by xpay s.weight_pos [])

theorem thick [ArcTheory] (hx : X ∈ zone s c e) : disc (fee s) X ⊆ zone s c e :=
  (disc_anti (by xpay s.weight_pos [])).trans ((r.span e).thick _ hx)

variable [RecoveryKit]

private theorem patch0 (X : K4) : Raw.Patch (fee s) (G.pen s.α).gc X :=
  ((RecoveryKit.uniform r.valid r.calm.timber).2 X).mono (by xpay s.weight_pos [])

variable [ArcTheory]

private theorem snug : Near (zone s c e) (G.pen s.α).gc (p.h e) (fee s) (pad s) :=
  RecoveryKit.near r.valid r.calm.timber (by xpay s.weight_pos []) (by xpay s.weight_pos [])
    (fun _ => r.thick) ⟨(r.uniform e).lifts.restrict _, fun _ _ => (r.uniform e).hol _⟩
    (fun _ _ => r.sym _ _) (r.gross e)

variable [RawTheory]

theorem outer :
    PriceOn (outside s c e) (40.84 * c.p) (p.D e - p.F) := by
  intro X hx
  let q := 40.84 * c.p
  have h : PriceOn (disc (fee s) X) (q + 10000 * fee s) (p.h e - p.g) := by
    intro Y hy
    have hout := r.outside_disc hx (disc_anti (by xpay s.weight_pos []) hy)
    rw [Pi.sub_apply, r.opening.splice hout.1.1, splice_of_shutter _ _ (shutter_out hout), sub_self]
    exact Price.zero
  have err := Raw.E_sub (r.snug.patch X hx.1) (r.patch_g hx.1.1) r.lam h
  rw [add_sub_cancel_right] at err
  simpa only [Pi.sub_apply, sub_add_cancel] using (r.opening.gap e X (zone_subset hx.1)).add err

theorem flow (hd : d ≤ 40.6 * c.p) (hp : p.Paid d) :
    ∃ v, Flow s p.g p.F d v := by
  obtain ⟨v, hv⟩ := r.opening.quiet
  have regF := r.earns.adapted.mono r.tool
  refine ⟨v, ?_, fun _ hx => r.earns.near.metric _ (r.strip_low hx), r.earns.sym,
    ?_, fun _ hx => hp.bulk _ (r.strip_low hx), ?_, ?_, ?_⟩
  · refine ⟨c.lowΩ s, fee s, fun _ => r.strip_low, fun X hx Y hy =>
      r.inside.span.thick X hx (disc_anti (by xpay s.weight_pos []) hy), r.reg_g, regF⟩
  · intro X hx
    have t := r.patch_g (r.strip_low hx)
    exact (t.price X (mem_disc_self ..)).mono (by xpay s.weight_pos [])
  · intro X hx
    exact (r.earns.div hd hp.bulk X (r.strip_low hx)).mono
      (add_le_add_right (by xpay s.weight_pos []) _)
  · intro X hx
    have out := r.outer (e := -1) X (r.edge_out (by rw [edge, ite_eq_right (by decide)]; exact hx))
    rw [Pi.sub_apply] at out
    have t := (r.opening.active X hx).sub out
    rw [sub_sub_cancel] at t
    exact t.mono ((add_le_add_right (by xpay s.weight_pos []) _).trans (r.margin hd))
  · intro X hx j
    have hz := r.edge_out (e := 1) hx
    have t := r.patch_g hz.1.1
    have small := (Price.ofNat 2).mul (((r.outer X hz).mono
      (r.margin hd)).mul (t.price X (mem_disc_self ..)) |>.entry 2 j)
    rw [zero_add, add_assoc, Pi.sub_apply, sub_mul, Matrix.sub_apply, mul_sub] at small
    have big : d + s.fy (s.v 231.4) ≤ 40.84 * c.p :=
      (add_le_add_right (by xpay s.weight_pos []) _).trans (r.margin hd)
    have q := ((hv X hx j).mono big).sub (small.mono (add_le_add_right (by xpay s.weight_pos []) _))
    rwa [sub_sub_sub_cancel_left] at q

private theorem edge_price (hd : d ≤ 40.6 * c.p) {v} (fl : Flow s p.g p.F d v)
    (hv : Price (d + s.fy (s.v 231.30)) v) (hx : X 2 = edge s e) (j) :
    Price (d + s.fy (s.v 231.20)) (p.D e X 2 j) := by
  have hz := r.edge_out hx
  have hi : Price (d + s.fy (s.v 231.20)) (p.D e X 2 j - p.F X 2 j) :=
    ((r.outer X hz).entry 2 j).mono
      ((add_le_add_right (by xpay s.weight_pos []) _).trans (r.margin hd))
  suffices hh : Price (d + s.fy (s.v 231.20)) (p.F X 2 j) by
    simpa only [sub_add_cancel] using hi.add hh
  unfold edge at hx
  split at hx
  case isFalse => exact ((fl.west X hx).entry 2 j).mono (add_le_add_right (by xpay s.weight_pos []) _)
  have a (j) : Price (d + s.fy (s.v 231.30)) ((p.F X * p.g X) 2 j) := by
    have z : Price (d + s.fy (s.v 231.30)) (if j = 1 then v else 0) := by
      split
      · exact hv
      · exact .zero
    have two : Low 0 (2 : KC) := by dprice []
    have t := (((fl.east X hx j).mono (add_le_add_right (by xpay s.weight_pos []) _)).add z).div two
    rwa [sub_add_cancel, mul_div_cancel_left₀ _ two.ne_zero, sub_zero] at t
  let A := p.g X
  have inv := r.earns.near.inv X hz.1.1
  have det := isUnit_iff_ne_zero.mpr (r.earns.near.det X hz.1.1).low.ne_zero
  have w : p.F X = p.F X * A * A⁻¹ := by rw [mul_assoc, A.mul_nonsing_inv det, mul_one]
  rw [w, Matrix.mul_apply]
  refine Price.sum fun i _ => ((a i).mul (inv.entry i j)).mono ?_
  rw [add_assoc]
  exact add_le_add_right (by xpay s.weight_pos [r.currency.future]) _

/-! ### Divergence of the defect

If the density and middle discrepancy have price `d`, then
`D - F` on a side is, to a much higher price, itself
an Einstein density; use the metric

  pilot + (side metric − spliced metric).

Indeed, the comparison rule tells us it is the *difference*
of Einstein densities of the two metrics, whose difference
has price `d` there. Expand about the pilot and use that
the pilot is vacuum.

We can thus use Bianchi on `D - F`; and switch connections
cheaply since this density has price roughly `d`.
-/

omit [ArcTheory] in
private theorem expansion (X : K4) {a b : MF}
    (ha : Hol a (disc (fee s) X)) (hb : Hol b (disc (fee s) X))
    (pa : PriceOn (disc (fee s) X) (pad s) (a - (G.pen s.α).gc))
    (pb : PriceOn (disc (fee s) X) (pad s) (b - (G.pen s.α).gc))
    (hp : PriceOn (disc (fee s) X) d (a - b)) :
    Price (d + s.fy (s.v 217)) (Raw.E ((G.pen s.α).lam : KC) a X - Raw.E ((G.pen s.α).lam : KC) b X -
      Raw.L ((G.pen s.α).lam : KC) (G.pen s.α).gc (a-b) X) := by
  let patch := r.patch0 X
  have idn : a - (G.pen s.α).gc - (b - (G.pen s.α).gc) = a - b := sub_sub_sub_cancel_right ..
  rw [← idn] at hp
  have q := Raw.E_sub_sub (Y := a - (G.pen s.α).gc) (Y' := b - (G.pen s.α).gc) patch patch r.lam
    (ha.sub patch.hol) (hb.sub patch.hol) pa pb (by xpay s.weight_pos [])
    (by rw [sub_self]; exact fun _ _ => Price.zero) hp
  rw [idn, add_sub_cancel, add_sub_cancel, sub_sub_sub_cancel_right] at q
  refine q.mono ?_
  rw [add_sub_assoc]
  exact add_le_add_right (by xpay s.weight_pos []) _

private theorem coarse {q} (hq : q ≤ 40.84 * c.p)
    (hm : ∀ X, lane s X ∈ middle → Price q (p.delta X)) :
    PriceOn (zone s c e) (q - 10000 * fee s) (p.D e - p.F) := by
  intro X hx
  have t := Raw.E_sub (r.snug.patch X hx) (r.patch_g hx.1) r.lam
    ((r.shift hm).subset (r.thick hx))
  have le : q - 10000 * fee s ≤ 40.84 * c.p :=
    (sub_le_self _ (by xpay s.weight_pos [])).trans hq
  simpa only [Pi.sub_apply, sub_add_cancel] using
    ((r.opening.gap e X (zone_subset hx)).mono le).add t

variable [ProfileTheory]

omit [RecoveryKit] [ArcTheory] [RawTheory] in
theorem valid_pen : (G.pen s.α).Valid :=
  r.calm.timber.valid.field.pen (mon_pos _).ne'

omit [ArcTheory] [RawTheory] in
private theorem vacuum (hx : X ∈ c.lowΩ s) : Raw.E ((G.pen s.α).lam : KC) (G.pen s.α).gc X = 0 := by
  have h : (G.pen s.α).Vacuum X := (r.calm.timber.valid.field.pen_vacuum (mon_pos _).ne' X).mpr
    (r.calm.vacuum _ ((r.inside.narrow X hx).high (by xpay s.weight_pos [])))
  rw [Raw.E, RecoveryKit.volume r.valid_pen]
  exact r.valid_pen.field.density_zero h

private theorem auxiliary (hd : d ≤ 40.6 * c.p) (hp : p.Paid d) :
    PriceOn (zone s c e) (d + s.fy (s.v 216))
      (Raw.div (G.pen s.α).gc (p.D e - p.F)) := by
  let U := zone s c e
  let H := (G.pen s.α).gc
  let a := H + (p.h e - p.g)
  let T := p.D e - p.F
  have eq : a - H = p.h e - p.g := add_sub_cancel_left ..
  have base : Adapted (fee s) U H :=
    ⟨(RecoveryKit.uniform r.valid r.calm.timber).1.lifts.restrict _,
      fun X _ => (r.patch0 X).hol⟩
  have reg : Adapted (fee s) U a :=
    ⟨base.lifts.add (((r.uniform e).lifts.restrict U).sub (r.reg_g.lifts.mono fun _ h => h.1)),
      fun X hx => (base.hol X hx).add (((r.uniform e).hol X).sub (r.reg_g.hol X hx.1))⟩
  have sym (X) (hx : X ∈ U) : (a X).IsSymm :=
    ((r.patch0 X).symm _ (mem_disc_self ..)).add
      ((r.sym _ _).sub ((r.patch_g hx.1).symm _ (mem_disc_self ..)))
  have diff : PriceOn U (pad s) (a - H) := by
    rw [eq]
    exact r.shift r.small_mid
  have near := RecoveryKit.near r.valid r.calm.timber (by xpay s.weight_pos [])
    (by xpay s.weight_pos []) (fun _ hx => r.thick hx) reg sym diff
  have lo : PriceOn U d (p.h e - p.g) := r.shift hp.mid
  have le := r.margin hd
  have match_price : PriceOn U (d + s.fy (s.v 217)) (T - Raw.E ((G.pen s.α).lam : KC) a) := by
    intro X hx
    have sub := r.thick hx
    have t := r.expansion X ((r.uniform e).hol X) (r.reg_g.hol X hx.1)
      ((r.gross e).subset sub) (r.small_g.subset sub) (lo.subset sub)
    have lo' : PriceOn U d (a-H) := by rwa [eq]
    have t' := r.expansion X (reg.hol X hx) ((r.patch0 X).hol)
      (diff.subset sub) (by rw [sub_self]; exact fun _ _ => .zero) (lo'.subset sub)
    rw [r.vacuum hx.1, sub_zero, eq] at t'
    have eq2 := t.sub t'
    rw [sub_sub_sub_cancel_right] at eq2
    simpa only [T, Pi.sub_apply, sub_add_sub_cancel] using
      ((r.opening.gap e X (zone_subset hx)).mono
        ((add_le_add_right (by xpay s.weight_pos []) _).trans le)).add eq2
  intro X hx
  have t := Raw.div_of_error (F := T) (near.patch X hx)
    (((r.uniformD e).hol X).sub ((r.earns.adapted.mono r.tool).hol X hx.1))
    (match_price.subset (r.thick hx))
  have led : d ≤ 40.84 * c.p :=
    (le_add_of_nonneg_right (by xpay s.weight_pos [])).trans le
  have w := near.div_diff (T := T) (r.coarse led hp.mid) X hx
  rw [Pi.sub_apply, sub_eq_add_neg d, add_left_comm _ d] at w
  have w' := w.mono (show d + s.fy (s.v 216) ≤ _ from add_le_add_right (by xpay s.weight_pos []) _)
  rw [add_sub_assoc] at t
  simpa only [sub_sub_cancel] using
    (t.mono (add_le_add_right (by xpay s.weight_pos []) _)).sub w'

private theorem divergence (hd : d ≤ 40.6 * c.p) (hp : p.Paid d) :
    PriceOn (zone s c e) (d + s.fy (s.v 216))
      (Raw.div (G.pen s.α).gc (p.D e)) := by
  intro X hx
  have t := r.auxiliary hd hp X hx
  rw [div_sub ((r.uniformD _).holAt X) (b := p.F) ⟨_, r.earns.adapted.hol X hx.1⟩] at t
  simpa only [sub_add_cancel] using
    t.add ((r.earns.div_pilot hd hp.bulk X hx.1).mono (add_le_add_right (by xpay s.weight_pos []) _))

/-- Recovery on one half from divergence, small edge leak and
smallness of tangential equations in the hard-soft split. -/
theorem defect (hd : d ≤ 40.6 * c.p) (hp : p.Paid d) {v}
    (fl : Flow s p.g p.F d v)
    (hv : Price (d + s.fy (s.v 231.30)) v)
    {H : MF} (split : Split s (zone s c e) (p.D e) H)
    (soft : PriceOn (zone s c e) (d + s.fy (s.v 216)) (keepOff 2 (p.D e - H)))
    (hard : PriceOn (zone s c e) (d + s.fy (s.v 216)) (keepOff 1 H)) :
    PriceOn (zone s c e) (d + s.fy (s.v 215)) (p.D e) := by
  have coarse := r.coarse (e := e) (q := d)
    ((le_add_of_nonneg_right (by xpay s.weight_pos [])).trans (r.margin hd)) hp.mid
  have mod : PriceOn (zone s c e) (d - 10000 * fee s) (p.D e) := by
    rw [← sub_add_cancel (p.D e) p.F]
    exact coarse.add ((hp.bulk.subset fun _ h => h.1).mono
      (sub_le_self _ (by xpay s.weight_pos [])))
  refine (RecoveryKit.recover r.valid r.calm.timber (r.span e) (r.reaches e)
    (w := fee s) (by xpay s.weight_pos [])
    ⟨(r.uniformD e).lifts.restrict _, fun X _ => (r.uniformD e).hol X⟩
    (fun X _ => r.symD e X) ⟨_, mod⟩ split soft hard
    (fun _ _ hx j => (r.edge_price hd fl hv hx j).mono ?_)
    (r.divergence hd hp)).mono ?_
  · exact add_le_add_right (by xpay s.weight_pos []) _
  · rw [add_sub_assoc]
    exact add_le_add_right (by xpay s.weight_pos []) _

/-! ### Back to the middle and the full cradle -/

/-- Improved defect on each half gives improvement in the
linear equation for the middle discrepancy. -/
theorem middle_equation (hd : d ≤ 40.6 * c.p) (hp : p.Paid d)
    (hD : ∀ e, PriceOn (zone s c e) (d + s.fy (s.v 215)) (p.D e))
    (hx : lane s X ∈ middle) :
    Price (d + s.fy (s.v 215)) ((G.pen s.α).L p.delta X) := by
  let disc₀ := disc (fee s) X
  have sub (e) : disc₀ ⊆ zone s c e := r.thick (r.of_middle hx e)
  have px : PriceOn disc₀ d (p.h 1 - p.h (-1)) := fun Y hy =>
    hp.mid Y (zone_meet (sub 1 hy) (sub (-1) hy))
  have t := r.expansion X ((r.uniform 1).hol X) ((r.uniform (-1)).hol X)
    ((r.gross 1).subset (sub 1)) ((r.gross (-1)).subset (sub (-1))) px
  have residual (e) : Price (d + s.fy (s.v 215)) (p.F X +
      (Raw.E ((G.pen s.α).lam : KC) (p.h e) X - Raw.E ((G.pen s.α).lam : KC) p.g X)) := by
    have z := r.of_middle hx e
    have q := r.opening.gap e X (zone_subset z)
    simp only [Pi.sub_apply] at q
    rw [sub_sub] at q
    simpa only [sub_sub_cancel] using (hD e X z).sub (q.mono
      ((add_le_add_right (by xpay s.weight_pos []) _).trans (r.margin hd)))
  have v := (residual 1).sub (residual (-1))
  rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_right] at v
  have q := v.sub (t.mono (add_le_add_right (by xpay s.weight_pos []) _))
  rw [sub_sub_cancel, Raw.L, RecoveryKit.volume r.valid_pen] at q
  exact q

omit [ProfileTheory] in
/-- Complete one improvement. -/
theorem advance (hd : d ≤ 40.6 * c.p)
    (hD : ∀ e, PriceOn (zone s c e) (d + s.fy (s.v 215)) (p.D e))
    (hm : ∀ X, lane s X ∈ middle → Price (d + s.fy (s.v 211)) (p.delta X)) :
    p.Paid (d + s.fy (s.v 210)) := by
  refine ⟨fun X hx => ?_, fun X hx => (hm X hx).mono (add_le_add_right (by xpay s.weight_pos []) _)⟩
  obtain ⟨e, hx⟩ : ∃ e, X ∈ zone s c e := (zone_cases hx).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  have v := r.coarse ((add_le_add_right (by xpay s.weight_pos []) _).trans (r.margin hd)) hm X hx
  rw [Pi.sub_apply, add_sub_assoc] at v
  rw [← sub_sub_cancel (p.D e X) (p.F X)]
  exact ((hD e X hx).mono (add_le_add_right (by xpay s.weight_pos []) _)).sub
    (v.mono (add_le_add_right (by xpay s.weight_pos []) _))

end Ready
end Sheets

end

open ZoomCalc Soft Function
open scoped ZoomCalc.Tablet FastAdd Matrix

variable [Zoom]

/-! ## Regular families -/

section

variable {A R B S : Type} [Reps A R] [Reps B S] {w : ℝ}
  {u : Set A} {v : Set B} {f : A → MF}

/-- Regular family of fields. -/
structure Palette (w : ℝ) (f : A → MF) (u : Set A) : Prop where
  rows : Rows f u
  hol : ∀ i ∈ u, ∀ X, Hol (f i) (disc w X)

namespace Palette

theorem liftsAt (h : Palette w f u) (X : K4) : LiftsOn (fun i => f i X) u :=
  h.rows.comp (.pair .id (.const X)) fun _ hu => ⟨hu, trivial⟩

theorem uniform (h : Palette w f u) {i} (hi : i ∈ u) : UniformZ w (f i) :=
  ⟨h.rows.comp (.pair (.const i) .id) (fun _ hX => ⟨hi,hX⟩), h.hol i hi⟩

theorem reg (h : Palette w f u) {i} (hi : i ∈ u) : Reg (f i) :=
  ⟨w,h.uniform hi⟩

theorem comp (h : Palette w f u) {g : B → A} (hg : LiftsOn g v)
    (m : Set.MapsTo g v u) : Palette w (fun i => f (g i)) v :=
  ⟨h.rows.comp
    ((hg.comp LiftsOn.id.fst (fun _ hx => hx.1)).pair LiftsOn.id.snd)
    (fun _ hx => ⟨m hx.1,hx.2⟩),
   fun _ hi => h.hol _ (m hi)⟩

theorem restrict (h : Palette w f Set.univ) (u : Set A) : Palette w f u :=
  h.comp .id fun _ _ => trivial

theorem mask (h : Palette w f u) {p : A → Prop} [DecidablePred p] (hp : LiftsOn p u) :
    Palette w (fun i X => if p i then f i X else 0) u := by
  constructor
  · exact (hp.comp LiftsOn.id.fst (fun _ hx => hx.1)).if_then_else h.rows (.const 0)
  · intro i hi X
    by_cases e : p i
    · simp only [ite_eq_left e]; exact h.hol i hi X
    · simp only [ite_eq_right e]; exact Hol.const _

variable [GenericTheory] [IntegrationTheory] {μ : MeasureZ A} [μ.Finite]

theorem total (h : Palette w f μ.set) : UniformZ w (fun X => ∫ᶻ i, f i X ∂μ) := by
  constructor
  · exact LiftsOn.integralZ_finite
      (h.rows.comp (.pair LiftsOn.id.snd LiftsOn.id.fst) fun _ hx => ⟨hx.2,hx.1⟩)
  · intro X
    exact hol_integralZ (fun i hi => h.hol i hi X)
      (fun Y _ => (h.liftsAt Y).integrableZ)

theorem collect {g : B × A → MF} (h : Palette w g (v ×ˢ μ.set)) :
    Palette w (fun j X => ∫ᶻ i, g (j,i) X ∂μ) v := by
  constructor
  · exact LiftsOn.integralZ_finite
      (h.rows.comp ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd)
        fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩)
  · intro j hj
    exact (h.comp ((LiftsOn.const j).pair .id) fun _ hi => ⟨hj,hi⟩).total.hol

/-- Commute table summation with liftable linear observations, by
telescoping partial sums. -/
theorem commute [Tabular A] (h : Palette w f Set.univ)
    {V T : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    [Reps V T] [AddCommGroup T] [Module ℝ T] [RepsCart V T]
    (m : MF → V)
    (lift : ∀ g : A → MF, Palette w g Set.univ → Lifts (fun i => m (g i)))
    (add : ∀ {g k}, Reg g → Reg k → m (g+k) = m g + m k) :
    m (fun X => ∫ᶻ i, f i X ∂tabZ A) = ∫ᶻ i, m (f i) ∂tabZ A := by
  classical
  let c (p : A → Prop) : MF := fun X => ∫ᶻ i, if p i then f i X else 0 ∂tabZ A
  rw [tabInt_steps (fun p => m (c p))]
  · have rz : Reg (0 : MF) := ⟨w,.mk (.const 0) (fun _ => Hol.const _)⟩
    have z : m 0 = 0 := by simpa using (add rz rz).symm
    have cz : c (fun _ => False) = 0 := funext fun _ => tabInt_zero fun _ => ite_eq_right not_false
    simp only [cz, z, sub_zero, c, ↓reduceIte]
  · intro p hp
    exact lift _ ((h.comp LiftsOn.id.snd (fun _ _ => trivial)).mask (hp.restrict _)).collect
  · intro p hp i hi
    have r : Reg (c p) := ⟨w,(h.mask hp).total⟩
    rw [← add r (h.reg (Set.mem_univ i))]
    refine congrArg m (funext fun X => ?_)
    simp only [Pi.add_apply, c]
    rw [← tabInt_ite_eq' i (fun j => f j X), ← integralZ_add]
    refine tabInt_congr fun j => ?_
    by_cases e : j = i
    · subst j
      simp [hi]
    · simp [e]

theorem track_tally [Tabular A] (h : Palette w f Set.univ)
    {G : Rest} (t : TrackRules G) (l x a) :
    track l G x (fun X => ∫ᶻ i, f i X ∂tabZ A) a = ∫ᶻ i, track l G x (f i) a ∂tabZ A := by
  refine h.commute (fun g => track l G x g a) (fun g hg => ?_) (fun hg hk => ?_)
  · have rows := t.rows (.const l) (.const x) hg.rows (fun i hi X _ => hg.hol i hi X)
    have lifted := rows.comp (LiftsOn.id.pair (.const a))
      (fun i (hi : i ∈ (Set.univ : Set A)) => ⟨hi,trivial⟩)
    exact lifted
  · exact congrFun (t.add l x hg hk) a

theorem sight_tally [Request] [Design] [Forecast] [Tabular A]
    (h : Palette w f Set.univ)
    {s : Stage} {G : Rest} (t : TrackRules (pen s G)) (j a) :
    sight s j (mid s G j (fun X => ∫ᶻ i, f i X ∂tabZ A)) a =
      ∫ᶻ i, sight s j (mid s G j (f i)) a ∂tabZ A := by
  simp only [sight, pins, keep, Pi.add_apply, Soft.mask, mid, integralZ_add, h.track_tally t]
  congr 1
  · by_cases p : Pin s j a
    · simp only [ite_eq_left p]
    · simp only [ite_eq_right p, integralZ_zero]
  · by_cases p : Free s j a
    · simp only [ite_eq_left p]
    · simp only [ite_eq_right p, integralZ_zero]

end Palette
end

/-! ## Lifts and commutation for linearized Euler -/

namespace Palette

variable {A R : Type} [Reps A R] {w : ℝ} {u : Set A} {f : A → MF}

theorem congr (h : Palette w f u) {g : A → MF} (e : Set.EqOn f g u) :
    Palette w g u :=
  ⟨h.rows.congr (fun _ hx => congrFun (e hx.1) _),
   fun i hi => e hi ▸ h.hol i hi⟩

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem dif (h : Palette w f u) (v : K4) :
    Palette w (fun i X => difZ (f i) X v) u := by
  constructor
  · have p := LiftsOn.difZ_family (r := w) (U := u ×ˢ Set.univ) (a := Prod.snd)
      (f := fun x => f x.1)
      (h.rows.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
        (fun _ hx => ⟨hx.1.1,trivial⟩))
      (fun _ hx => h.hol _ hx.1 _) LiftsOn.id.snd (.const v)
    exact p
  · intro i hi X
    exact (h.hol i hi X).hol_difZ_const (.disc _ _) _

open EE.Spot

theorem dm_family (h : Palette w f u) (a : Fin 4) :
    Palette w (fun i X => dm (f i) X a) u := by
  refine (h.dif (Pi.single a 1)).congr fun i hi => funext fun X => ?_
  symm
  apply Matrix.ext
  intro j k
  exact ((h.reg hi).holAt X).difZ_linear (Matrix.entryLinearMap K KC j k) (Pi.single a 1)

theorem lifts_L (h : Palette w f u) (G : Rest) (X) :
    LiftsOn (fun i => G.L (f i) X) u := by
  have d : LiftsOn (fun i => dm (f i) X) u :=
    .pi fun a => (h.dm_family a).liftsAt X
  have dd : LiftsOn (fun i => ddm (f i) X) u :=
    .pi fun a => .pi fun b => ((h.dm_family b).dm_family a).liftsAt X
  have jet := (h.liftsAt X).pair (d.pair dd)
  have lin := EE.linDensity_linear (G.lam : KC) (G.mu X) (G.gc X) (G.gc X)⁻¹
    (dm G.gc X) (ddm G.gc X)
  refine (jet.linear (lin.toLinearMap.restrictScalars K)).congr ?_
  intro i hi
  exact lin.toLinearMap_apply (f i X, dm (f i) X, ddm (f i) X)

variable [GenericTheory] [IntegrationTheory] [ProfileTheory]

theorem L_tab [Tabular A] (h : Palette w f Set.univ) {G : Rest} (g : G.Valid) (X) :
    G.L (fun Y => ∫ᶻ i, f i Y ∂tabZ A) X = ∫ᶻ i, G.L (f i) X ∂tabZ A :=
  h.commute (fun k => G.L k X) (fun _ hk => hk.lifts_L G X)
    (fun hk hl => congrFun (g.field.L_add hk hl) X)

theorem L_beats [Request] [Design] [Forecast] {s : Stage}
    {f : Beat → MF} (h : Palette w f s.beats.set) {G : Rest} (g : G.Valid) (X) :
    G.L (fun Y => ∫ᶻ i, f i Y ∂s.beats) X = ∫ᶻ i, G.L (f i) X ∂s.beats := by
  simp only [Stage.beats, Beat.count]
  exact (h.comp (.pair LiftsOn.id.fst.val LiftsOn.id.snd.val)
    (fun x _ => ⟨x.1.property,x.2.property⟩)).L_tab g X

end Palette

section
variable [Request] [Design] [Forecast] {s : Stage}

/-! ## Isolating one coefficient by a transverse average -/

open Panorama (extent)

def chime (s : Stage) (i : Beat) (x : K) : KC :=
  KC.phase (s.α * s.ct * s.sound i * (extent s 0 * x))

theorem chime_shift (s : Stage) (i : Beat) (x : K) :
    ph (lab s i) (extent s 0 * x) 0 0 = chime s i x := by
  rw [ph, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  have b : (lab s i).b = s.α * s.ct * s.sound i := by
    change s.α * (s.ct * s.sound i + s.cz * 0) = _
    rw [mul_zero, add_zero, mul_assoc]
  rw [b]; rfl

theorem chime_joint (s : Stage) : Lifts (uncurry (chime s)) :=
  .phase (.mul (.mul (.const _) (s.lifts_sound LiftsOn.id.fst))
    (.mul (.const _) LiftsOn.id.snd))

theorem chime_mix (s : Stage) (i j : Beat) (x : K) :
    chime s (-j) x * chime s i x = chime s (i - j) x := by
  rw [mul_comm, chime, chime, chime, ← KC.phase_add, sub_eq_add_neg, s.sound_add, mul_add,
    add_mul]

theorem chime_zero (s : Stage) (x : K) : chime s 0 x = 1 := by
  rw [chime, s.sound_zero, mul_zero, zero_mul, KC.phase_zero]

variable [IntegrationTheory]

theorem chime_off (hs : s.Valid) {i j : Beat} (hi : Tick s i) (hj : Tick s j)
    (ne : i ≠ j) : integralZ unitZ (chime s (i-j)) = 0 := by
  refine Panorama.transverse hs (hs.sound_mesh _) ?_
  rw [s.sound_sub]
  have w : s.fy (20*s.b') ≤ s.fy (100*s.b') := by xpay s.weight_pos []
  exact sub_ne_zero.mpr fun e => ne (hs.eq_of_sound (hi.mono w) (hj.mono w) e)

variable [GenericTheory]

theorem isolate (hs : s.Valid) {p : ℝ} {f : Beat → KM} (lf : LiftsOn f s.beats.set)
    (tick : ∀ i ∈ s.beats.set, f i ≠ 0 → Tick s i)
    (h : ∀ x, Price p (∫ᶻ i, chime s i x • f i ∂s.beats))
    (j) (hj : j ∈ s.beats.set) : Price p (f j) := by
  by_cases z : f j = 0
  · rw [z]; exact Price.zero
  let g (x : K) (i : Beat) := chime s (i-j) x • f i
  have lg : LiftsOn (uncurry g) (unitZ.set ×ˢ s.beats.set) :=
    (((LiftsOn.id.snd.sub (.const j)).pair LiftsOn.id.fst).post (chime_joint s)).smul
      (lf.comp LiftsOn.id.snd fun _ hx => hx.2)
  have eq : (∫ᶻ x, ∫ᶻ i, g x i ∂s.beats ∂unitZ) = f j := by
    rw [integralZ_swap_finite lg, s.counts_beats.single hj]
    · simp only [g, sub_self, chime_zero, one_smul, unitZ_const]
    · intro i hi ne
      simp only [g, integralZ_csmul_const]
      by_cases iz : f i = 0
      · rw [iz, smul_zero]
      rw [chime_off hs (tick i hi iz) (tick j hj z) ne, zero_smul]
  rw [← eq, ← zero_add p]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
    lg.integralZ_finite ?_
  intro x _
  simp only [g, ← chime_mix, mul_smul, integralZ_csmul]
  rw [← zero_add p]
  exact Price.smul (.phase _) (h x)

end

section
open Filter EE.Spot

private theorem dm_congr {f g : MF} {X} (e : f =ᶠ[nhdsZ X] g) : dm f X = dm g X := by
  funext i j k
  change difZ (fun Y => f Y j k) X (Pi.single i 1) = difZ (fun Y => g Y j k) X _
  exact difZ_congr (e.mono fun _ eq => congrArg (· j k) eq) _

theorem L_congr (G : Rest) {f g : MF} {U : Set K4} (u : ∀ X ∈ U, U ∈ nhdsZ X)
    (e : Set.EqOn f g U) : Set.EqOn (G.L f) (G.L g) U := by
  have d : Set.EqOn (dm f) (dm g) U :=
    fun X hx => dm_congr (mem_of_superset (u X hx) fun _ hy => e hy)
  intro X hx
  have dd : ddm f X = ddm g X := by
    funext i j
    exact congrFun (dm_congr (f := fun Y => dm f Y j) (g := fun Y => dm g Y j)
      (mem_of_superset (u X hx) fun _ hy => congrFun (d hy) j)) i
  rw [Rest.L, Rest.L, linDensity, linDensity, e hx, d hx, dd]

end

variable [Request] [Design] [Forecast] {s : Stage}

/-! ## The middle family -/

/-- Properties of terms in the middle mismatch at one beat. -/
structure Color (s : Stage) (i : Beat) (f : MF) : Prop where
  tick : f ≠ 0 → Tick s i
  sym : SymF f
  flo : Flo (lab s i) f
  fine : ∀ t ∈ middle, Fine s f t s.bandN
  row : ∀ X, lane s X ∈ middle → ∀ j, f X 2 j = 0

theorem Color.zero (s : Stage) (i : Beat) : Color s i 0 :=
  ⟨fun h => (h rfl).elim, fun _ => Matrix.isSymm_zero,
    fun _ _ _ _ _ => (smul_zero _).symm,
    fun _ _ _ => Hol.const 0, fun _ _ _ => rfl⟩

omit [Request] [Design] [Forecast] in
theorem int_entry {A : Type} (μ : MeasureZ A) (f : A → KM) (j k) :
    integralZ μ f j k = ∫ᶻ a, f a j k ∂μ :=
  map_integralZ μ f (Matrix.entryLinearMap K KC j k)

theorem Palette.color [IntegrationTheory] {A R : Type} [Reps A R] {μ : MeasureZ A}
    [μ.Finite] {f : A → MF} {w : ℝ} {i : Beat}
    (h : Palette w f μ.set) (c : ∀ a ∈ μ.set, Color s i (f a)) :
    Color s i (fun X => ∫ᶻ a, f a X ∂μ) where
  tick ne := by
    by_contra hi
    refine ne (funext fun X => ?_)
    have z (a) (ha : a ∈ μ.set) : f a = 0 := not_ne_iff.mp (mt (c a ha).tick hi)
    exact Eq.trans (integralZ_congr (g := fun _ => 0)
      (fun a ha => congrFun (z a ha) X)) (integralZ_zero μ)
  sym X := Matrix.IsSymm.ext fun j k => by
    simp only [int_entry]
    exact integralZ_congr fun a ha => ((c a ha).sym X).apply _ _
  flo X y u k hk := by
    dsimp only
    rw [← integralZ_csmul]
    exact integralZ_congr fun a ha => (c a ha).flo _ _ _ _ hk
  fine t ht u :=
    hol_integralZ (f := fun z a => f a (s.nook z))
      (fun a ha => (c a ha).fine _ ht u)
      (fun z _ => (h.liftsAt (s.nook z)).integrableZ)
  row X hx j := by
    rw [int_entry]
    exact Eq.trans (integralZ_congr (g := fun _ => 0)
      (fun a ha => (c a ha).row X hx j)) (integralZ_zero μ)

open Raw (PriceOn)
variable {c : Chamber} {G : Rest} {p : Sheets s c} {X : K4}

namespace Sheets

/-- Decomposition of the mismatch on the overlap. -/
structure Seam (p : Sheets s c) (G : Rest) (f : Beat → MF) : Prop where
  palette : Palette (fee s) f s.beats.set
  color : ∀ i ∈ s.beats.set, Color s i (f i)
  together : ∀ X, lane s X ∈ middle → p.delta X = ∫ᶻ i, f i X ∂s.beats
  seam : ∀ i ∈ s.beats.set,
    Price (40.84 * c.p) (sight s i (mid s G i (f i)))

variable [ArcTheory] [ProfileTheory] [GenericTheory] [IntegrationTheory]
  [TransferTheory] [FilterTheory] {f : Beat → MF}

theorem Seam.derive (r : p.Ready G) (t : p.Seam G f)
    (hx : lane s X ∈ middle) :
    (pen s G).L p.delta X = ∫ᶻ i, (pen s G).L (f i) X ∂s.beats := by
  rw [← t.palette.L_beats r.valid_pen]
  refine L_congr _ (U := {X | lane s X ∈ middle}) ?_ (fun _ hy => t.together _ hy) hx
  intro Y hy
  exact Filter.mem_of_superset (disc_mem_nhdsZ (fee s)) fun _ hz =>
    zone_meet (r.thick (r.of_middle hy 1) hz) (r.thick (r.of_middle hy (-1)) hz)

theorem Seam.eq_price (r : p.Ready G) (t : p.Seam G f)
    {q : ℝ} (hq : ∀ Y, lane s Y ∈ middle → Price q ((pen s G).L p.delta Y))
    (hx : lane s X ∈ middle) (i) (hi : i ∈ s.beats.set) : Price q ((pen s G).L (f i) X) := by
  refine isolate r.valid (t.palette.lifts_L (pen s G) X) ?_ ?_ i hi
  · intro j hj ne
    apply (t.color j hj).tick
    intro z
    exact ne (by rw [z, r.valid_pen.field.L_zero]; rfl)
  · intro x
    let Y := X + shift4 (Panorama.extent s 0 * x) 0 0
    have hy : lane s Y ∈ middle := by simpa [Y, shift4, lane] using! hx
    have eq : (pen s G).L p.delta Y = ∫ᶻ j, chime s j x • (pen s G).L (f j) X ∂s.beats := by
      rw [t.derive r hy]
      refine integralZ_congr fun j hj => ?_
      rw [← chime_shift]
      exact r.valid_pen.field.flo_L (t.palette.reg hj) (t.color _ hj).flo _ _ _ _ IntK.zero
    exact eq ▸ hq Y hy

theorem Seam.mend [Soft.Test] (r : p.Ready G) (t : p.Seam G f)
    {d : ℝ} (hd : d ≤ 40.6*c.p)
    (hq : ∀ Y, lane s Y ∈ middle → Price (d + s.fy (s.v 215)) ((pen s G).L p.delta Y))
    (X : K4) (hx : lane s X ∈ middle) :
    Price (d + s.fy (s.v 211)) (p.delta X) := by
  have each (i) (hi : i ∈ s.beats.set) : Price (d + s.fy (s.v 215) - Soft.fee s) (f i X) := by
    by_cases z : f i = 0
    · rw [z]; exact Price.zero
    have h := t.color i hi
    exact Soft.Test.recover r.valid r.calm (h.tick z) h.sym h.flo (t.palette.reg hi) h.fine
      middle.zero middle.small (middle.disc (by xpay s.weight_pos [])) middle.shrink h.row
      (fun _ hy => t.eq_price r hq hy i hi)
      ((t.seam i hi).mono ((add_le_add_right (by xpay s.weight_pos []) _).trans (r.margin hd)))
      X hx
  rw [t.together X hx]
  refine (s.price_beats (t.palette.liftsAt X) each).mono ?_
  rw [add_sub_assoc, add_sub_assoc]
  exact add_le_add_right (by xpay s.weight_pos []) _

/-- The half-defect gain closes a price step, once the mismatch is
decomposed with small enough trace. -/
theorem Ready.step [Soft.Test] [RawTheory] [RecoveryKit]
    (r : p.Ready G) (t : p.Seam G f)
    {d : ℝ} (hd : d ≤ 40.6 * c.p) (hp : p.Paid d)
    (hD : ∀ e, PriceOn (zone s c e) (d + s.fy (s.v 215)) (p.D e)) :
    p.Paid (d + s.fy (s.v 210)) :=
  r.advance hd hD (t.mend r hd (fun _ => r.middle_equation hd hp hD))

end Sheets

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery
