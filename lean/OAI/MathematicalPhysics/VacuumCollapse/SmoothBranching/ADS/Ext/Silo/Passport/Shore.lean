module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Annual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Next
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.DawnHub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Quiet nominations

On the zone used to cross with short chords, we want the exact
quiet geometry as our nomination, for all observers. We verify
the scale considerations for this and derive the lining budgets,
including for the first year where there's a special choice.

We also include budget comparisons between years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KArith

open Ultra ZoomCalc D.Geo T.Glide

/-! ## Quiet levels -/

variable [Zoom]

theorem pos_low {w : ℝ} {a : K} (h : T.Glide.Pos w a) : Low w a := by
  simpa only [inv_inv, neg_neg] using h.inv.inv (inv_ne_zero h.pos.ne')

theorem central_low {w : ℝ} {b : Ann K} (h : b.Regular w) :
    Low (w+w) (b.a * b.quiet / 3) := by
  rw [← sub_zero (w+w)]
  exact ((pos_low h.a).mul (pos_low h.quiet)).div (Price.ofNat 3) (by norm_num)

theorem central_quiet {w : ℝ} {b : Ann K} (h : b.Regular w)
    {x} (hx : |b.level x| ≤ b.a * b.quiet / 3) : b.Quiet (b.pitch x) := by
  have hb : |b.pitch x - b.pdag| ≤ b.quiet / 3 := by
    rw [Ann.level, Ann.x, abs_mul, abs_of_pos h.a.pos, mul_div_assoc] at hx
    exact le_of_mul_le_mul_left hx h.a.pos
  unfold T.Glide.Spine.Quiet
  exact (abs_sub_le _ b.pdag _).trans_lt (by karith [hb, h.pdag, h.quiet.pos])

theorem central_tube {w : ℝ} {b : Ann K} (h : b.Regular w)
    {x} (hx : |b.level x| ≤ b.a * b.quiet / 3) : x ∈ b.tube :=
  (show |b.pitch x - b.p₀| < _ from central_quiet h hx).trans
    (by karith [h.quiet_small, h.near_small, h.quiet.pos])

theorem tiny {a b : K} {p q : ℝ} (ha : Price p a) (hb : Low q b)
    (h : q < p) (hp : 0 < b) : a < b :=
  (le_abs_self _).trans_lt (((ha.high h).abs_lt hb).trans_eq (abs_of_pos hp))

theorem scalePrice {a b : K} {p : ℝ} (hb : ExactPrice p b) (ha : Price 0 a) :
    Price p (a*b) := zero_add p ▸ ha.mul hb.price

variable [Request] [Design] [Forecast]
variable {v : Vintage}

theorem fee_lt_W {s : Slip} (h : s.Sequence) :
    s.annulusFee + s.annulusFee < s.dialPrices.W := by
  have a := h.cost_chi
  have b := s.chi_room
  have c := h.room_pitch
  have d : (2:ℝ) ≤ Slip.dialMargin := le_trans (by norm_num) Slip.dialMargin_large
  rw [← two_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right d s.annulusFee_pos.le
    _ < _ := a
    _ ≤ Slip.dialMargin * _ := le_mul_of_one_le_left s.chi_pos.le Slip.dialMargin_one
    _ < _ := b
    _ ≤ Slip.dialMargin * _ := le_mul_of_one_le_left s.room_pos.le Slip.dialMargin_one
    _ < _ := c
    _ ≤ 20 * _ := le_mul_of_one_le_left h.pitch_pos.le (by norm_num)
    _ ≤ _ := s.pitch_W

theorem central_gt (h : v.Fresh) {a : K} (ha : Price 0 a) :
    a * v.dial.Hdiam < v.ann.a * v.ann.quiet / 3 :=
  tiny (scalePrice v.slip.H_price ha) (central_low h.regular)
    (fee_lt_W h.seq) (div_pos (mul_pos h.regular.a.pos h.regular.quiet.pos) (by norm_num))

theorem zone_central (h : v.Fresh) {x} (hx : x ∈ zone v) :
    |v.ann.level x| ≤ v.ann.a * v.ann.quiet / 3 :=
  le_trans hx (central_gt h (Price.ofNat 2)).le

theorem zone_tube (h : v.Fresh) : zone v ⊆ v.ann.tube :=
  fun _ hx => central_tube h.regular (zone_central h hx)

theorem private_admit (h : v.Fresh) (hn : v.lane ≠ .main)
    {x} (hx : |v.ann.level x| ≤ v.ann.a * v.ann.quiet / 3) (r) :
    v.dial.Admit v.ann r x := by
  obtain ⟨q,hq,rfl⟩ := h.regular.onto (central_tube h.regular hx)
  exact ⟨q,hq,rfl,.inl (h.orient.trans (ite_eq_right hn))⟩

/-! ## The next zone -/

theorem W_later {s : Slip} (h : s.age ≠ 0) :
    s.dialPrices.W = 2 * (s.old * D.Depth.U) := by
  rw [Slip.dialPrices, show (s.age == 0) = false by simpa using h]
  rfl

theorem old_lt_W {s : Slip} (h : s.age ≠ 0) (hp : 0 < s.old) :
    10 * s.old < s.dialPrices.W := by
  rw [W_later h]
  eprice [hp]

theorem W_lt_x {s : Slip} (h : s.Sequence) :
    s.dialPrices.W < s.x := h.W_lt_delta.trans h.delta_lt_x

theorem a_before {s t : Slip} (hs : s.SendsTo t) :
    s.dialPrices.a < t.dialPrices.W := by
  rw [s.prices_a, mul_comm]
  exact hs.old ▸ old_lt_W hs.age_ne_zero (hs.old ▸ s.pos)

theorem H_shrink {s t : Slip} (hs : s.SendsTo t) (h : s.Sequence) :
    t.dial.Hdiam < s.dial.Hdiam := by
  refine tiny t.H_price.price s.H_price.low (lt_trans ?_ (a_before hs)) s.H_pos
  rw [s.prices_a]
  exact (W_lt_x h).trans_le (le_mul_of_one_le_right s.pos.le (by norm_num))

theorem zone_shrink {v' : Vintage} (ha : v.ann = v'.ann)
    (hs : v.slip.SendsTo v'.slip) (h : v.Fresh) :
    zone v' ⊆ zone v := by
  intro x hx
  change |v.ann.level x| ≤ _
  rw [ha]
  exact le_trans hx (mul_le_mul_of_nonneg_left (H_shrink hs h.seq).le (by norm_num))

theorem H_near {s : Slip} (h : s.age ≠ 0) (hp : 0 < s.old)
    (hx : s.oldX = mon (-s.old))
    {a : K} (ha : Price 0 a) :
    a * s.dial.Hdiam ≤ 10000 * (s.oldX ^ 10)⁻¹ := by
  rw [hx]
  have p : 0 < (mon (-s.old)^10)⁻¹ :=
    inv_pos.mpr (pow_pos (mon_pos _) _)
  refine le_trans ?_ (le_mul_of_one_le_left p.le (by norm_num))
  have w := ((ExactPrice.mon (-s.old)).pow 10).inv
  rw [mul_neg, neg_neg, Nat.cast_ofNat] at w
  exact (tiny (scalePrice s.H_price ha) w.low (old_lt_W h hp) p).le

end

/-! ## On shore -/

section
open Ultra ZoomCalc D.Geo T.Glide Warden Rotate

variable [Request] [Design] [Forecast] [Zoom]

/-- Wage useful for the chord geometry. -/
structure Coat (w : ℝ) (v : Vintage) (g : K → Cloth K) : Prop where
  minWidth : 0 ≤ w
  healthy (u x) : Healthy (g u x)
  width : UniformZ w (Function.uncurry g)
  quiet (u) {x} : x ∈ zone v → g u x = v.ann.gCart x
  far (u x) : 6 ≤ Hall.radius x → g u x = keta 4

theorem Coat.mono {v g w w'} (hc : Coat w v g) (hw : w ≤ w') :
    Coat w' v g :=
  { hc with minWidth := hc.minWidth.trans hw, width := hc.width.mono' hw }

theorem Coat.lining [ElemTheory] {v g w} (hc : Coat w v g) (hf : v.Fresh) :
    Lining w (base g) v.ann (zone v) := by
  refine Lining.sky hc.minWidth hc.width hc.far hc.healthy hf.regular (zone_tube hf) ?_
  intro x hx y hy z
  refine hc.quiet z ?_
  change |v.ann.level y| ≤ _
  rw [hy]; exact hx

variable [Block] {v : Vintage} {g : K → Cloth K} {V : Cloth K}
variable {w : ℝ} {e : Spacing K} {r : K}

def Far (V : Cloth K) : Prop := ∀ x, 4 ≤ Hall.radius x → V x = keta 4

theorem coat_paid (hw : 0 ≤ w) (h : Paid w v.hall e V r g) (hfar : Far V)
    (hq : ∀ u, ∀ x ∈ zone v, g u x = v.ann.gCart x) :
    Coat w v g where
  minWidth := hw
  healthy := h.healthy
  width := h.width
  quiet u x hx := hq u x hx
  far u x hx := (h.taut.fake u x hx).trans (hfar x (le_trans (by norm_num) hx))

theorem coat_later (hf : v.Fresh) (hw : 0 ≤ w) (h : Paid w v.hall e V r g)
    (hfar : Far V) (hl : v.slip.age ≠ 0) (hx : v.slip.oldX = mon (-v.slip.old))
    (hn : Near v.hall v.slip.oldX g) :
    Coat w v g :=
  coat_paid hw h hfar fun u x hg =>
    hn u x (le_trans hg (H_near hl hf.seq.old_pos hx (Price.ofNat 2)))

theorem coat_repair {raw} (hf : v.Fresh)
    (h : Foundation v.slip v.hall V raw) (hfar : Far V) :
    Coat (stipend v.slip) v (fun _ => repairK v.ann V) :=
  coat_paid h.stipend_pos.le h.paid hfar fun _ x hg => h.central x (zone_central hf hg)

end

open Ultra ZoomCalc Warden Stage

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]

theorem coat_dawn [DawnHub] [T.Fill.DawnHub]
    (hf : dawnTicket.vintage.Fresh) :
    Coat (stipend (Dawn.slip .main)) dawnTicket.vintage dawn.nom :=
  coat_repair hf DawnHub.budget T.Fill.DawnHub.holds.mink

variable [AlmanacTables] [Script] [Cast]
variable [T.Fill.Entry]
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

theorem coat_now [Archive] [NomNow] [Entry] [Now]
    (hf : nowTicket.vintage.Fresh) :
    Coat ((y).x * c 92) nowTicket.vintage NomNow.g := by
  have hm : Far Scenario.venue := T.Fill.Entry.holds.mink
  have hw : 0 ≤ (y).x * c 92 := mul_nonneg (y).pos.le (Nat.cast_nonneg _)
  by_cases hb : (y).age = 0
  · apply coat_paid hw Now.paid hm
    intro u x hx
    rw [Now.zero hb]
    exact Entry.budget.central x (zone_central hf hx)
  · exact coat_later hf hw Now.paid hm hb rfl Now.near

omit [T.Glide.Early] in
theorem coat_next [TrayBed] [NomNext] [Next]
    (hf : nextTicket.vintage.Fresh) :
    Coat ((y).x * c 98) nextTicket.vintage NomNext.g := by
  have hm : Far Scenario.venue := T.Fill.Entry.holds.mink
  have hw : 0 ≤ (y).x * c 98 := mul_nonneg (y).pos.le (Nat.cast_nonneg _)
  have hs : (y).SendsTo (Calendar.slip 1) := Calendar.sendsTo Calendar.today
  refine coat_later hf hw Next.paid hm hs.age_ne_zero rfl ?_
  change Near _ (Calendar.slip 1).oldX _
  rw [hs.oldX]
  exact Next.near

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
