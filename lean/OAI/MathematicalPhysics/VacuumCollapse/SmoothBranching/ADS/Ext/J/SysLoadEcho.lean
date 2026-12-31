module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOscAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac

/-!
# Echo stability through a chord move

Proof of the `RindTheory` lemma for the mixed band at a junction
(ADS, `jbelt` and `dstations`). We integrate an input signal at one
label over legs of a chord move. Starting with a signal living
in the forest with specified energies and widths in the wake,
we get the *same conditions* after integration.

After common principles, we treat transport through glider legs,
then the short chord legs. We use analytic widths throughout and
follow a common momentum prescription even at nearby energetic
satellites. The glider formula and the short chord nonstationarity
test are two key places to see this in action.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section
open scoped XPay KArith

/-!
# Common setup

For the ADS mixed-band echo calculation at a junction (`jbelt`, `dstations`).
We establish some features of the wake width tests, the energetic
aperture, and motion of the energy mismatch. For a hard label,
the aperture is an energetic region near its pitch. Through the aperture
we have radial widths determined by the *ratio* rule at the pitch
(for site width; with a separate wake tilt near zero depth). This detail pays for glider motion at
all offsets, including e.g. an energetic `√n`-offset at bounded charge.

Also, changes of coordinates between glider chart and pocket,
stripping carriers, and a criterion for width inheritance
by testing on moving gaps.
-/

section
namespace Eddy

open ZoomCalc D Chamber
open T.Glide

variable [Request] [Design] [Forecast] [Zoom]

set_option genSizeOf false in
set_option genInjectivity false in
/-- Data in the stability calculation at one label. -/
structure Ticket where
  c : Chamber
  s : Stage
  d : Slip
  G : Rest
  b : Book
  m : Ink b.Wave
  v : Speed b
  r : ℝ
  l : ℝ
  f : SkyField
  E : Sky → (K4 → KC) → K4 → KC
  stock : c.Stock s d G v l
  tier : s.Tier m.card r l
  lift : Lifts f
  fresh : c.Sprig s v r l m f
  move : E ∈ c.full.air.move

namespace Ticket

variable (t : Ticket)

theorem quay : t.c.Quay t.s t.d t.G := t.stock.toQuay
theorem proper : t.c.Proper t.s t.G := t.quay.proper
theorem valid : t.s.Valid := t.proper.valid

abbrev Hard := (t.b.charge t.m.word).2 ≠ 0
abbrev Sector := t.b.Sector t.s t.m
abbrev sites := t.b.sites t.s

abbrev label := flag t.s t.b t.m
def offset (q : K4) := t.c.wand t.s (q 2)
def sep (q : K4) := t.offset q - t.label.pitch
def mismatch (q : K4) := t.label.q * t.sep q ^ 2
abbrev Energy (q : K4) := Price (-t.s.bandN) (t.mismatch q)

open scoped Classical in
/-- Cost in a hard sector: log-size of charge (large or small branch). -/
def mag : ℝ := if ExactPrice (-t.s.bandN) t.label.q then t.s.bandN else 0

theorem mag_bounds : 0 ≤ t.mag ∧ t.mag ≤ t.s.bandN := by
  have := (bandN_pos t.s).le
  unfold mag
  split
  · exact ⟨this, le_rfl⟩
  · exact ⟨le_rfl, this⟩

/-- Carrier cost in the most rapid direction. -/
abbrev rapid := t.mag + 2 * t.s.peel
/-- A width fee available throughout a hard energetic aperture. -/
abbrev hardFee := t.s.peel + t.s.bandN

/-! ## Final chart coordinates -/

abbrev Range (q : K4) := Clip.InRange t.d (t.c.ann.x (q 2))
abbrev Wake (q : K4) := t.c.Wake t.s (t.c.ann.x (q 2))
abbrev Q := t.c.Q t.s
abbrev Brink := t.c.Brink t.s t.sites
abbrev box := rindBox t.s
abbrev gate := gateBox t.s

variable {q q' : K4} {h : ℝ}

theorem wake_range (hq : t.Wake q) : t.Range q := t.quay.wake_range hq
theorem range_chart (hq : t.Range q) : q ∈ t.Q := t.quay.range_chart hq

theorem brink_move [BarkTheory] (b : t.Brink h q) (hz : q' ∈ t.box h q) : t.Brink h q' :=
  Chamber.Brink.move b t.quay hz

theorem brink_wake [BarkTheory] (hw : t.Wake q) : t.Brink (rimCap t.s) q :=
  ⟨hw, t.quay.full_husk hw⟩

theorem offset_sub (q' q : K4) :
    t.offset q' - t.offset q = -((q' 2 - q 2) / t.s.α) := wand_sub

/-! ## Hard aperture -/

theorem bud (sec : t.Sector) : t.c.Bud t.s t.d t.G t.v t.l t.m :=
  t.stock.bud sec t.tier.count

section

variable [BookTheory]
variable (sec : t.Sector) (hard : t.Hard)
include sec hard

theorem q_exact : ExactPrice (-t.mag) t.label.q := by
  unfold mag
  split
  · assumption
  · rename_i e
    rw [neg_zero]
    exact ((t.bud sec).q_band hard).resolve_left e

theorem b_eq : t.label.b = t.label.q * t.label.pitch :=
  (mul_div_cancel₀ _ (t.q_exact sec hard).ne_zero).symm

theorem offset_price (he : t.Energy q) : Price (-t.s.pitchR) (t.offset q) :=
  (t.bud sec).near hard he

variable [BarkTheory]

theorem hard_brink (he : t.Energy q) : t.Brink t.hardFee q := by
  have h := t.offset_price sec hard he
  refine ⟨(t.quay.at_hard h).2.2,
    Quay.husk_above (t.quay.hard_front h) ?_⟩
  rw [hardFee, add_sub_cancel_left]
  exact t.valid.bark.wide _ _

omit hard in
/-- Energy propagation to another point in the box and slow variation
of the mismatched phase coefficient. -/
theorem mismatch_motion (b : t.Brink h q) (he : t.Energy q)
    (hm : High h (q' 2 - q 2)) :
    t.Energy q' ∧ High 0 (t.mismatch q' - t.mismatch q) := by
  have e : High (h - t.s.peel) (t.offset q' - t.offset q) := by
    rw [offset_sub]
    exact (hm.div (alpha_exact t.s).low).neg
  exact ⟨(t.bud sec).energy_nudge he b.husk.wand e.price,
    (t.bud sec).energy_shift he b.husk.wand e⟩

theorem energy_motion (he : t.Energy q) (hm : High t.hardFee (q' 2 - q 2)) :
    t.Energy q' :=
  (t.mismatch_motion sec (t.hard_brink sec hard he) he hm).1

end

theorem energy_soft (h : ¬ t.Hard) (q : K4) : t.Energy q :=
  energy_vacant (t.stock.flag_q.mpr (not_ne_iff.mp h))

/-! ## Pockets

`put`: from final chart q into pocket coordinates z.
`take`: its inverse. Chord-motion rules are in pockets.
-/

abbrev put := t.c.ann.unpocket
abbrev take := t.c.ann.pocket
abbrev chart := t.c.ann.pocketChart

variable {z z' : K4}

theorem take_put (q) : t.take (t.put q) = q :=
  t.proper.regular.pocket_unpocket q

theorem chart_put (q) : t.chart (t.put q) = t.c.ann.chart q :=
  congrArg _ (t.take_put q)

theorem range_take : t.Range (t.take z) ↔ Clip.InRange t.d (z 2) := by
  rw [Range, t.quay.depth_pocket]

theorem put_hol : Hol t.put Set.univ := by
  unfold put Ann.unpocket Ann.x
  simp only [div_eq_mul_inv]
  refine hol_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact ((Hol.id.apply 0).mul (Hol.const _)).mul (Hol.const _)
  · exact ((Hol.id.apply 1).mul (Hol.const _)).mul (Hol.const _)
  · exact (Hol.const _).mul ((Hol.id.apply 2).sub (Hol.const _))
  · exact (Hol.id.apply 3).mul (Hol.const _)

theorem take_hol : Hol t.take Set.univ := by
  unfold take Ann.pocket Ann.atDepth
  simp only [div_eq_mul_inv]
  refine hol_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact ((Hol.id.apply 0).mul (Hol.const _)).mul (Hol.const _)
  · exact ((Hol.id.apply 1).mul (Hol.const _)).mul (Hol.const _)
  · exact (Hol.const _).add ((Hol.id.apply 2).mul (Hol.const _))
  · exact (Hol.id.apply 3).mul (Hol.const _)

def scale : K4 :=
  ![t.c.ann.pocketUnit * t.c.ann.red, t.c.ann.pocketUnit / 3,
    t.c.ann.a⁻¹, t.c.ann.a⁻¹]

theorem scale_price : Price (-(2 * t.s.seam)) t.scale := by
  have pu : Price (-(2 * t.s.seam)) t.c.ann.pocketUnit :=
    (t.proper.regular.len.val.div t.quay.a_low).mono (by karith)
  have red : Price 0 t.c.ann.red := by
    rw [t.proper.regular.red]; zprice [K.sq_sqrt (by karith : (0:K) ≤ 3)]
  have three : Low 0 (3:K) := by zprice []
  have a := t.proper.regular.a.inv.mono (show -(2 * t.s.seam) ≤ _ by
    karith [t.proper.regular.width])
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (pu.mul red).mono (add_zero _).ge
  · exact (pu.div three).mono (sub_zero _).ge
  · exact a
  · exact a

theorem take_sub (z' z) :
    t.take z' - t.take z = (z' - z) * t.scale := by
  funext i
  fin_cases i <;>
    simp [take, Ann.pocket, Ann.atDepth, scale,
      div_eq_mul_inv, ← mul_assoc, sub_mul]

theorem take_price (hd : Price h (z' - z)) :
    Price (h - 2 * t.s.seam) (t.take z' - t.take z) := by
  rw [t.take_sub]
  exact hd.mul t.scale_price

theorem take_price_from (hd : Price h (z - t.put q)) :
    Price (h - 2 * t.s.seam) (t.take z - q) := by
  simpa only [t.take_put] using t.take_price hd

theorem take_p_diff (z' z) :
    t.take z' 2 - t.take z 2 = (z' 2 - z 2) / t.c.ann.a := by
  rw [div_eq_mul_inv]
  exact congrFun (t.take_sub z' z) 2

theorem take_p (z q) :
    t.take z 2 - q 2 = (z 2 - t.put q 2) / t.c.ann.a := by
  simpa only [t.take_put] using t.take_p_diff z (t.put q)

theorem take_same (hz : z 2 = t.put q 2) : t.take z 2 = q 2 := by
  rw [← sub_eq_zero, take_p, hz, sub_self, zero_div]

theorem take_y_diff (z' z) :
    t.take z' 3 - t.take z 3 = (z' 3 - z 3) / t.c.ann.a := by
  rw [div_eq_mul_inv]
  exact congrFun (t.take_sub z' z) 3

/-! ### Mixed widths -/

abbrev radial (h : ℝ) := h + t.c.baseFee
abbrev angular := t.s.bandN + t.c.baseFee
abbrev driftFee := t.s.fy (5 * t.s.b')

theorem put_x (hx : High h (q' 2 - q 2)) :
    High (t.radial h) (t.put q' 2 - t.put q 2) := by
  change High _ (t.c.ann.x _ - t.c.ann.x _)
  rw [depth_diff]
  exact hx.mul_price t.quay.a_exact.price

theorem put_y (hy : High h (q' 3 - q 3)) :
    High (h + t.c.baseFee) (t.put q' 3 - t.put q 3) := by
  change High _ (_ * _ - _ * _)
  rw [← sub_mul]
  exact hy.mul_price t.quay.a_exact.price

theorem box_x (hq : q' ∈ t.box h q) :
    High (t.radial h) (t.put q' 2 - t.put q 2) := t.put_x (hq 2)

theorem box_y (hq : q' ∈ t.box h q) :
    High t.angular (t.put q' 3 - t.put q 3) := t.put_y (hq 3)

theorem radial_lower (b : t.Brink h q) : t.angular ≤ t.radial h :=
  add_le_add_left b.angular _

/-- Transfer from a box at final observer q to one at pocket child z.
A small variation of the pocket drift permits exact widths to carry over in translation
coordinates. Depth and angle pay exact width. -/
theorem box_transfer {h' : ℝ} (b : t.Brink h q) (hq : q' ∈ t.box h q)
    (hd : Price t.driftFee ((z' - t.put q') - (z - t.put q)))
    (hx : High (t.radial h') (z' 2 - z 2))
    (hy : High t.angular (z' 3 - z 3)) :
    t.take z' ∈ t.box h' (t.take z) := by
  have small : High t.s.rindTurn ((t.take z' - t.take z) - (q' - q)) := by
    rw [t.take_sub, ← t.take_put q', ← t.take_put q, t.take_sub, ← sub_mul, sub_sub_sub_comm]
    exact (hd.mul t.scale_price).high (by xpay t.s.weight_pos [])
  have e := small.add (mem_disc.mp (b.coarse hq))
  rw [sub_add_cancel] at e
  intro i
  fin_cases i
  · exact e.apply 0
  · exact e.apply 1
  · change High h' (t.take z' 2 - t.take z 2)
    rw [t.take_p_diff]
    exact (hx.div t.quay.a_exact.low).mono (add_sub_cancel_right _ _).ge
  · change High t.s.bandN (t.take z' 3 - t.take z 3)
    rw [t.take_y_diff]
    exact (hy.div t.quay.a_exact.low).mono (add_sub_cancel_right _ _).ge

/-! ### Which pose -/

abbrev span := Clip.span t.d

abbrev stoolL (q : K4) := Clip.short t.d (t.put q 2) (t.put q 3)
abbrev stoolA (q : K4) := Clip.alcove t.c.ann t.d (t.put q 2) (t.put q 3)

theorem centerL (q : K4) : t.put q ∈ (t.stoolL q).rows := Clip.short_center ..
theorem centerA (q : K4) : t.put q ∈ (t.stoolA q).rows := Clip.alcove_center ..

/-- Ambient fee for the hard phase comparison on short chords. -/
abbrev apron := t.s.fy (t.s.b' / 2)

theorem apron_fee : t.s.fee ≤ t.apron := by xpay t.s.weight_pos []
theorem apron_turn : t.apron ≤ t.s.rindTurn := by xpay t.s.weight_pos []

theorem box_apron (b : t.Brink h q) :
    t.box h q ⊆ disc t.apron q :=
  b.coarse.trans (disc_anti t.apron_turn)

theorem apronL (hq : q' ∈ disc t.apron q) :
    t.put q' ∈ (t.stoolL q).rows := by
  have hi : 2 * t.span + Clip.ζ t.d ≤ t.radial t.apron := by
    xpay t.s.weight_pos [t.quay.span_eq, t.quay.ζ_eq, t.quay.base_bounds]
  have lo : t.span + Clip.ζ t.d ≤ t.radial t.apron :=
    le_trans (add_le_add_left
      (by have : 0 < t.span := Clip.span_pos _; karith [this]) _) hi
  exact ⟨(t.put_x ((mem_disc.mp hq).apply 2)).mono hi,
    (t.put_y ((mem_disc.mp hq).apply 3)).mono lo⟩

theorem boxL (b : t.Brink h q) (hq : q' ∈ t.box h q) :
    t.put q' ∈ (t.stoolL q).rows := t.apronL (t.box_apron b hq)

theorem boxA (b : t.Brink h q) (hq : q' ∈ t.box h q) :
    t.put q' ∈ (t.stoolA q).rows := by
  have deep : Clip.X t.d (t.put q 2) + Clip.ζ t.d ≤ t.radial h :=
    (le_sub_iff_add_le.mp (((t.quay.husk b.wake).mp b.husk).2.trans
      (sub_le_sub_left (by xpay t.s.weight_pos [t.quay.ζ_eq]) _))).trans
      (le_add_of_nonneg_right t.quay.base_bounds.1)
  exact Clip.deep_rows_subset (b.range t.quay)
    ⟨(t.box_x hq).mono deep, (t.boxL b hq).2⟩

theorem wake_small (hw : t.Wake q) : High (2 * t.span) (t.put q 2) :=
  hw.2.high (by xpay t.s.weight_pos [t.quay.span_eq])

/-! ## Guide to the rest of the proof

Work at one observation point in the annular chart. Legs and
integral representations are exact on this chart.

* If the output sounds (nonzero at some sky), some leg is **live**:
  both weight and input at child are nonzero. This easily gives
  support in the forest. At wake observations, such children are
  in the wake; hence localization and stripped-profile rules apply
  at them. We need not use such information on the whole support
  of a ping.
* Beats transfer by combining faint sky profiles.
* In proving the width test (analyticity on a gate),
  we may assume the output sounds at center, by recentering.
  We'll change the integral to use a moving gap, transferring
  observation gates to child gates.

All moves fall under either A (glider) or L (short chord). The
glider phase delay is strongly tied to the quadratic mismatch
and has particularly good width. Through short chords the
hard charges are nonstationary, allowing us to ignore all but
the shortest gaps; for soft labels (zero charge) the real skin phase has
good width directly.
-/

open D.Geo.Echo

abbrev pos := t.c.ann.chart
abbrev output := bounced t.E t.f
abbrev strip := t.c.bast t.s t.v t.m

def Sounds (q : K4) : Prop := ∃ a, t.output (a, t.pos q) ≠ 0

abbrev TasselInput (σ : K) :=
  t.c.AllowsTassel t.s σ ∧ t.Hard ∧ t.c.Tasselled t.s σ t.f

/-- The two easier goals. -/
structure Support (q : K4) : Prop where
  rear : t.Sounds q → t.pos q ∈ t.c.forest t.s t.r
  beats : t.Wake q → ∃ g, t.s.Faint t.l g ∧ ∀ a, t.strip t.output (a, q) = g (a 0)

/-- Goal at one observation. -/
structure Goal (q : K4) : Prop extends t.Support q where
  active : t.Wake q → t.Sounds q → t.Sector ∧ t.Energy q
  tassel {σ} : t.TasselInput σ → t.Sounds q → t.pos q ∈ t.c.tussock t.s σ
  hol {h : ℝ} : t.Brink h q → t.Sounds q → ∀ a, Hol (t.strip t.output) (t.gate h a q)

def input (a : Sky) := fun X => t.f (a, X)

theorem lifts (a : Sky) : Lifts (t.input a) :=
  t.lift.comp ((LiftsOn.const a).pair LiftsOn.id) (fun _ _ => trivial)

theorem output_support [RoomTheory] {a X} (hne : t.output (a, X) ≠ 0) :
    ∃ q, t.Range q ∧ t.pos q = X ∧ t.Sounds q := by
  have hi : Function.support (t.input a) ⊆ Clip.Atrium t.c.ann t.d :=
    fun _ hf => t.quay.atrium.mpr
      (((t.quay.buds t.tier.lower).mp (t.fresh.2 a _ hf)).1)
  obtain ⟨z, hz, rfl⟩ := t.quay.arcade.shutter t.move (still a) _ (t.lifts a) hi hne
  exact ⟨t.take z, t.range_take.mpr hz, rfl, a, hne⟩

theorem finish [RoomTheory] [BarkTheory]
    (done : ∀ q, t.Range q → t.Goal q) :
    t.c.Sprig t.s t.v t.r t.l t.m t.output ∧
      ∀ σ, t.TasselInput σ → t.c.Tasselled t.s σ t.output := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun hw ne => (done _ (t.wake_range hw)).active hw ⟨_, ne⟩,
      fun hw => (done _ (t.wake_range hw)).beats hw, ?_⟩
    intro a q h hw husk
    change Hol _ (t.gate h a q)
    by_cases has : ∃ q' ∈ t.box h q, t.Sounds q'
    · obtain ⟨q', hq, hs⟩ := has
      have b := t.brink_move ⟨hw, husk⟩ hq
      exact ((done q' (b.range t.quay)).hol b hs a).mono
        (Set.prod_mono (by rfl) (box_eq hq).ge)
    · refine (Hol.const 0).congr (fun ⟨a', q'⟩ hz => ?_)
      have zero : t.output (a', t.c.ann.chart q') = 0 :=
        not_ne_iff.mp fun ne => has ⟨q', hz.2, a', ne⟩
      simp only [bast, zero, mul_zero]
  · intro a X h
    obtain ⟨q, hq, rfl, hs⟩ := t.output_support h
    exact (done _ hq).rear hs
  · intro σ ht a X h
    obtain ⟨q, hq, rfl, hs⟩ := t.output_support h
    exact (done _ hq).tassel ht hs

/-! ## Live legs -/

abbrev Spec (μ : Ping) (p : Stool) (ζ H : ℝ) (leg) :=
  μ.Spec t.chart p ζ H leg t.E

abbrev kid (μ : Ping) (k : K) (q : K4) := μ.child (t.put q) k
abbrev child (μ : Ping) (k : K) (q : K4) := t.take (t.kid μ k q)
abbrev weight (μ : Ping) (k : K) (q : K4) := μ.weight (t.put q) k

structure Live (μ : Ping) (k : K) (q : K4) : Prop where
  ne : t.weight μ k q ≠ 0
  calls : ∃ a, t.f (a, t.pos (t.child μ k q)) ≠ 0

abbrev Step (μ : Ping) (k : K) (q : K4) :=
  Clip.legL t.d (t.put q) (t.kid μ k q)

variable {μ : Ping} {p : Stool} {ζ H : ℝ} {leg : K4 → K4 → Prop} {k : K}

theorem live (s : t.Spec μ p ζ H leg)
    (obs : t.put q ∈ p.rows) (hs : t.Sounds q) :
    ∃ k, t.Live μ k q := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨k, w, hf⟩ := s.exists_child (b := still a) obs (t.lifts a) (by rwa [chart_put])
  exact ⟨k, w, a, hf⟩

theorem step_range (step : t.Step μ k q) : t.Range (t.child μ k q) :=
  t.range_take.mpr step.1

theorem live_active (l : t.Live μ k q) (hw : t.Wake (t.child μ k q)) :
    t.Sector ∧ t.Energy (t.child μ k q) := by
  obtain ⟨a, ha⟩ := l.calls
  exact t.fresh.1.active hw ha

theorem live_rear [RoomTheory] (l : t.Live μ k q)
    (step : t.Step μ k q) (hq : t.Range q) :
    t.pos q ∈ t.c.forest t.s t.r ∧ (t.Wake q → t.Wake (t.child μ k q)) := by
  obtain ⟨a, ha⟩ := l.calls
  have hz : t.chart (t.kid μ k q) ∈ t.c.forest t.s t.r := t.fresh.2 a _ ha
  have bud := (t.quay.buds t.tier.lower).mp hz
  rw [t.quay.level_pocket step.1] at bud
  obtain ⟨-, h, b⟩ := t.quay.shallow t.tier.lower hq bud step.2
  exact ⟨(t.quay.buds t.tier.lower).mpr (by rwa [t.quay.depth_chart hq]),
    fun hw => by rw [Wake, t.quay.depth_pocket]; exact b hw⟩

theorem live_wake [RoomTheory] (l : t.Live μ k q)
    (step : t.Step μ k q) (hw : t.Wake q) : t.Wake (t.child μ k q) :=
  (t.live_rear l step (t.wake_range hw)).2 hw

theorem live_tassel [RoomTheory] (l : t.Live μ k q)
    (step : t.Step μ k q) {σ : K} (ta : t.TasselInput σ) :
    t.Wake (t.child μ k q) ∧ Tassel t.s σ (t.child μ k q 3) := by
  obtain ⟨a, ha⟩ := l.calls
  obtain ⟨h, ht⟩ := (t.quay.tassel_chart (t.step_range step)).mp (ta.2.2 a _ ha)
  exact ⟨(t.quay.at_hard h).2.2, ht⟩

/-! ## Stripped integral -/

abbrev foil := t.c.foil t.s t.v t.m

def piece (μ : Ping) (a : Sky) (q : K4) (k : K) :=
  KC.phase (-t.foil a q) * μ.integrand t.chart (t.input a) (t.put q) k

theorem piece_live {a} (ne : t.piece μ a q k ≠ 0) : t.Live μ k q :=
  have w := right_ne_zero_of_mul ne
  ⟨left_ne_zero_of_mul w, a, right_ne_zero_of_mul w⟩

theorem piece_eq (μ : Ping) (a q k) :
    t.piece μ a q k =
      t.weight μ k q *
        (KC.phase (t.foil a (t.child μ k q) - t.foil a q)
          * t.strip t.f (a, t.child μ k q)) := by
  rw [strip, bast, ← mul_assoc (KC.phase _), ← KC.phase_add]
  rw [← foil, sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  exact mul_left_comm (KC.phase (-t.foil a q)) _ _

variable (s : t.Spec μ p ζ H leg)
include s

theorem strip_eq (obs : t.put q ∈ p.rows) (a) :
    t.strip t.output (a, q) = integralZ volumeZ (t.piece μ a q) := by
  unfold piece
  rw [integralZ_const_mul_c, ← s.eq (still a) (t.lifts a) obs, chart_put]
  rfl

variable [IntegrationTheory]

theorem piece_integrable_shift (obs : t.put q ∈ p.rows) (a) {u : K} (hu : Price H u) :
    IntegrableZ (fun k => t.piece μ a q (k + u)) volumeZ := by
  apply LiftsOn.integrable_volumeZ
  · exact (LiftsOn.const _).mul ((s.integrand_lifts obs (t.lifts a)).comp
      (LiftsOn.id.add (LiftsOn.const u)) (fun _ _ => trivial))
  · exact ⟨H, fun k ne => add_sub_cancel_right k u ▸
      ((s.exact_price obs (t.piece_live ne).ne).price.sub hu)⟩

/-- Test analyticity after a translation of the gap controlled on the box. -/
theorem strip_test {a : Sky} (obs : Set.MapsTo t.put (t.box h q) p.rows)
    {u : K4 → K} (hu : ∀ q' ∈ t.box h q, Price H (u q'))
    (ht : ∀ k, Hol (fun r => t.piece μ r.1 r.2 (k + u r.2)) (t.gate h a q)) :
    Hol (t.strip t.output) (t.gate h a q) := by
  refine (hol_integralZ (fun k _ => ht k)
    (fun r hr => t.piece_integrable_shift s (obs hr.2) _ (hu _ hr.2))).congr ?_
  intro ⟨a', q'⟩ hq
  rw [t.strip_eq s (obs hq.2)]
  apply volumeZ_translate
  simpa only [add_zero] using t.piece_integrable_shift s (obs hq.2) a' Price.zero

/-! ### Support and beats -/

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [RoomTheory] [FaintTheory] [ElemTheory]

omit [IntegrationTheory] in
theorem pieces_lift (obs : t.put q ∈ p.rows) (hq : q ∈ t.Q) :
    Lifts (fun z : K × Sky => t.piece μ z.2 q z.1) := by
  by_cases w : μ.Awake p
  · have move : Lifts (fun z : K × Sky => (t.put q, z.1)) :=
      (LiftsOn.const _).pair LiftsOn.id.fst
    have x := (s.pos_lifts w).comp move (fun _ _ => ⟨obs, trivial⟩)
    exact (((t.stock.foil_lifts t.m).comp (LiftsOn.id.snd.pair (LiftsOn.const q))
      (fun _ _ => ⟨trivial, hq⟩)).neg.phase).mul
        ((s.weight_lifts.comp move (fun _ _ => ⟨obs, trivial⟩)).mul
          (t.lift.comp (LiftsOn.id.snd.pair x) (fun _ _ => trivial)))
  · simp only [piece, Ping.integrand, Ping.weight_eq_zero w obs, zero_mul, mul_zero]
    exact LiftsOn.const _

/-- Thin pieces can be assembled on a finite interval containing
the gap support. -/
theorem strip_thin (obs : t.put q ∈ p.rows) (hq : q ∈ t.Q)
    (thin : ∀ k, Thin t.s t.l (fun a => t.piece μ a q k)) :
    Thin t.s t.l (fun a => t.strip t.output (a, q)) := by
  let R := mon (H-1)
  have le : -R ≤ R := neg_le_self (mon_pos _).le
  have lift := t.pieces_lift s obs hq
  refine thin_congr (t.stock.thin_integral (μ := boxZ (-R) R)
    (f := fun k a => t.piece μ a q k)
    (lift.mono (Set.subset_univ _)) (fun k _ => thin k)) (fun a => ?_)
  rw [t.strip_eq s obs]
  refine (volumeZ_eq_boxZ (a := -R) (b := R)
    (lift.comp (LiftsOn.id.pair (LiftsOn.const a)) (fun _ _ => trivial))
    (fun _ => le) ?_).symm
  intro k ne
  rw [boxZ_set_k, Set.uIcc_of_le le]
  exact abs_le.mp ((s.exact_price obs (t.piece_live ne).ne).price.high
    (sub_lt_self _ one_pos)).abs_lt_mon.le

theorem support (obs : t.put q ∈ p.rows) (hq : t.Range q)
    (legs : ∀ k, t.Live μ k q → t.Step μ k q ∧
      Price (-t.s.fy 10) (t.child μ k q - q)) :
    t.Support q where
  rear hs := by
    obtain ⟨k, l⟩ := t.live s obs hs
    exact (t.live_rear l (legs k l).1 hq).1
  beats hw := by
    have x := t.range_chart hq
    refine t.strip_thin s obs x (fun k => ?_)
    by_cases l : t.Live μ k q
    · obtain ⟨step, m⟩ := legs k l
      have y := t.range_chart (t.step_range step)
      have thin : Thin _ _ (fun a => t.strip t.f (a, t.child μ k q)) :=
        t.fresh.1.beats (t.live_wake l step hw)
      simp only [t.piece_eq]
      exact t.stock.thin_mul (t.stock.thin_const _)
        (t.stock.thin_mul (t.stock.thin_delta x y (m.apply 0) _) thin)
    · exact thin_congr (t.stock.thin_const 0) (fun _ =>
        (not_ne_iff.mp (mt (t.piece_live) l)).symm)

/-! ### Moving gap criterion -/

omit s

abbrev skin := t.c.skin t.s t.label
def delay (q z : K4) := t.skin z - t.skin q

omit [IntegrationTheory] in
theorem skin_hol (hq : q ∈ t.Q) : Hol t.skin (disc t.apron q) :=
  (t.stock.skin_hol hq _).mono (disc_anti (by xpay t.s.weight_pos []))

variable [BookTheory] {a : Sky} {u : K4 → K}

omit [IntegrationTheory] in
/-- If the delay phase has small variation on a gate (only needed for
hard labels), we can carry the exponential of the phase delay. -/
theorem delay_hol (sec : t.Sector) (b : t.Brink h q)
    {C : K4 → K4} {h' : ℝ} {z : K4} (z' : t.Brink h' z)
    (hc : Hol C (t.box h q)) (cm : Set.MapsTo C (t.box h q) (t.box h' z))
    {val : K} (stay : ∀ y ∈ t.box h q, t.Hard → High 0 (t.delay y (C y) - val)) :
    Hol (fun r => KC.phase (t.foil r.1 (C r.2) - t.foil r.1 r.2)) (t.gate h a q) := by
  have x := t.range_chart (b.range t.quay)
  have y := t.range_chart (z'.range t.quay)
  refine t.stock.foil_delta_phase x y Hol.id.fst Hol.id.snd
    (hc.comp Hol.id.snd (fun _ h => h.2)) (a := a) (fun _ h => h.1)
    (fun _ h => b.coarse h.2) (fun _ h => z'.coarse (cm h.2))
    (Hol.comp (S := t.box h q) (g := fun y => KC.phase (t.delay y (C y))) ?_
      Hol.id.snd (fun _ h => h.2))
  by_cases hard : t.Hard
  · exact (hol_phase val).comp
      (((t.skin_hol y).comp hc (fun _ h => t.box_apron z' (cm h))).sub
        ((t.skin_hol x).mono (t.box_apron b)))
      (fun _ h => stay _ h hard)
  · exact phase_hol_sub
      (((t.bud sec).skin_soft_phase (not_ne_iff.mp hard) y).comp hc
        (fun _ h => z'.coarse (cm h)))
      (((t.bud sec).skin_soft_phase (not_ne_iff.mp hard) x).mono b.coarse)

include s

/-- Test width on stripped echo by carrying a moving gap.
It's enough that for each moving gap, at every live anchor (both the
weight and the child call nonzero), the legs for that moving gap from
every observation in the box land in a single brink box at anchor child.
On hard labels we also ask for small variation of the skin phase delay
across the box. -/
theorem criterion (sec : t.Sector) (b : t.Brink h q)
    (obs : Set.MapsTo t.put (t.box h q) p.rows) (he : 0 ≤ ζ)
    (hu : Hol u Set.univ) (us : ∀ x ∈ t.box h q, High (H+ζ) (u x))
    (geom : ∀ x ∈ t.box h q, ∀ k, t.Live μ k x →
      ∃ h', t.Brink h' (t.child μ k x) ∧
        ∀ y ∈ t.box h q, ∀ k', k'-k = u y - u x →
          t.child μ k' y ∈ t.box h' (t.child μ k x) ∧
          (t.Hard → High 0 (t.delay y (t.child μ k' y) - t.delay x (t.child μ k x)))) :
    Hol (t.strip t.output) (t.gate h a q) := by
  refine t.strip_test s obs (fun _ hx => (us _ hx).price.mono
    (le_add_of_nonneg_right he)) (fun m => ?_)
  let gap y := m + u y
  by_cases has : ∃ x ∈ t.box h q, t.Live μ (gap x) x
  · obtain ⟨x, hx, l⟩ := has
    let k := gap x
    obtain ⟨h', bz, g⟩ := geom x hx k l
    have dg (y) : gap y - k = u y - u x := add_sub_add_left_eq_sub ..
    have near : μ.Near p ζ H k := Ping.near (obs hx) l.ne
    have f : Hol (fun y => (t.put y, gap y)) (t.box h q) :=
      (t.put_hol.pair ((Hol.const m).add hu)).mono (Set.subset_univ _)
    have dom : Set.MapsTo (fun y => (t.put y, gap y))
        (t.box h q) (p.rows ×ˢ disc (H+ζ) k) :=
      fun y hy => ⟨obs hy, by rw [mem_disc, dg]; exact (us _ hy).sub (us _ hx)⟩
    have c : Hol (fun y => t.child μ (gap y) y) (t.box h q) :=
      t.take_hol.comp ((s.child_hol near).comp f dom) (fun _ _ => trivial)
    -- Whole integrand factors analytically into weight, delay exponential, child.
    simp only [t.piece_eq]
    exact (((s.weight_hol k).comp f dom).comp Hol.id.snd (fun _ h => h.2)).mul
      ((t.delay_hol sec b bz c (fun y h => (g _ h _ (dg y)).1)
        (fun y h => (g _ h _ (dg y)).2)).mul
        ((t.fresh.1.hol a bz.wake bz.husk).comp
          (Hol.id.fst.pair (c.comp Hol.id.snd (fun _ h => h.2)))
          (fun r h => ⟨h.1, (g _ h.2 _ (dg r.2)).1⟩)))
  · exact (Hol.const 0).congr fun r hr =>
      (not_ne_iff.mp (fun ne => has ⟨r.2, hr.2, t.piece_live ne⟩)).symm

end Ticket
end Eddy
end

/-!
# Transport on the glider family

Related to the width move of `dstations`. Costs in the velocity
formula yielding a price gain don't need additional width tracking:
given analyticity of the delay *phase* on the box at issue,
such errors are affordable in testing its exponential. We use the
energy formula all the way across an energetic aperture.
-/

section
namespace Eddy.Ticket

open ZoomCalc D Chamber T.Glide
open D.Geo.Echo

variable [Request] [Design] [Forecast] [Zoom]
variable (t : Ticket)
open scoped Matrix

/-! ## The glider family through the pitch -/

abbrev start (q : K4) := t.c.ann.ungauss (q 2) q
abbrev trace (q : K4) (u : K) := t.start q + u • t.c.ann.drift (q 2)
def arc (q : K4) (u : K) := t.c.ann.gauss (q 2) (t.trace q u)

variable {q : K4} {u : K}

section

variable [RoomTheory] (hx : t.Range q)
include hx

theorem start_dom : (q 2, q) ∈ t.c.ann.udom :=
  ⟨t.proper.regular.quiet_near (t.proper.kit.Q_quiet (t.range_chart hx)),
    by simpa using t.proper.regular.near.pos⟩

theorem arc_zero : t.arc q 0 = q := by
  rw [arc, trace, zero_smul, add_zero]
  exact t.proper.regular.gauss_ungauss (t.start_dom hx)

theorem trace_n : t.trace q u 2 = 0 := by
  have := t.proper.regular.ungauss_n (t.start_dom hx)
  rw [sub_self, sub_zero, abs_zero, zero_div, abs_nonpos_iff] at this
  change _ + u * 0 = _
  rw [mul_zero, add_zero]; exact this

theorem trace_dom : (q 2, t.trace q u) ∈ t.c.ann.gdom :=
  ⟨(t.start_dom hx).1, by simpa [t.trace_n hx] using t.proper.regular.near.pos⟩

theorem arc_pitch : t.arc q u 2 = q 2 := by
  have := t.proper.regular.gauss_n (t.trace_dom (u := u) hx)
  rw [t.trace_n hx, sub_zero, abs_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at this
  exact this

theorem arc_range : t.Range (t.arc q u) := by rwa [Range, t.arc_pitch hx]

theorem arc_offset : t.offset (t.arc q u) = t.offset q := by
  unfold offset
  rw [t.arc_pitch hx]

theorem arc_lifts : Lifts (t.arc q) :=
  t.proper.regular.gauss_reg.lifts.comp ((LiftsOn.const _).pair
    ((LiftsOn.const _).add (LiftsOn.id.smul (LiftsOn.const _))))
    (fun _ _ => t.trace_dom hx)

theorem arc_shift (hu : Price 0 u) : Price (-t.s.seam) (t.arc q u - q) := by
  have wide := t.proper.regular.near_wide (t.start_dom hx).1
  have hd : Price (-t.s.seam) (t.c.ann.drift (q 2)) := by
    refine price_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact (t.proper.regular.τ_pos wide).val
    · exact (t.proper.regular.dz_pos wide).val
    · exact .zero
    · exact Price.one.mono (neg_nonpos.mpr t.proper.regular.width)
  have h : Price (-t.s.seam) (t.trace q u - q) := by
    rw [trace, add_sub_right_comm]
    exact (t.proper.regular.ungauss_shift (t.start_dom hx)).add
      ((hu.smul hd).mono (zero_add _).ge)
  rw [← sub_add_sub_cancel (t.arc q u) (t.trace q u) q]
  exact (t.proper.regular.gauss_shift (t.trace_dom hx)).add h

variable [ArcTheory]

theorem arc_velocity :
    HasDifZ (t.arc q) u 1 (t.c.ann.vel (t.arc q u)) := by
  have h : HolAt (Function.uncurry t.c.ann.gauss) (q 2, t.trace q u) :=
    ⟨_, t.proper.regular.gauss_reg.hol _ (t.trace_dom hx)⟩
  have h' : HolAt (t.c.ann.gauss (q 2)) (t.trace q u) :=
    h.comp ((HolAt.const _).pair HolAt.id)
  have velocity : HasDifZ (t.trace q) u 1 (t.c.ann.drift (q 2)) := by
    simpa only [one_smul, smul_zero, add_zero, zero_add] using
      (HasDifZ.const (t.start q)).add
        ((HasDifZ.id (x := u) (v := 1)).smul (HasDifZ.const (t.c.ann.drift (q 2))))
  conv => rhs; rw [arc, ← t.proper.regular.drift_tangent (t.trace_dom hx) (t.trace_n hx)]
  rw [jac_mulVec h']
  exact velocity.comp h'

theorem arc_angle :
    HasDifZ (fun v => t.arc q v 3) u 1 1 := by
  have := (t.arc_velocity (u := u) hx).apply 3
  rwa [t.proper.regular.vel_s
    (t.proper.kit.Q_band (t.range_chart (t.arc_range hx)))] at this

end

section mean
omit [Request] [Design] [Forecast]

/-- MVT in a form to use after estimating all along a glider. -/
theorem mean [IntegrationTheory] {F G : K → K} {c : ℝ}
    (hl : Lifts F) (hd : ∀ u, HasDifZ F u 1 (G u)) (hp : ∀ u, Price c (G u))
    {x y : K} (h : Price 0 (x - y)) :
    Price c (F x - F y) := by
  have ordered {x y : K} (lt : y < x) (h : Price 0 (x - y)) :
      Price c (F x - F y) := by
    obtain ⟨z, -, e⟩ := mean_valueZ lt (hl.mono (Set.subset_univ _)) (fun u _ => hd u)
    rw [e]
    exact ((hp z).mul h).mono (add_zero _).ge
  rcases lt_trichotomy y x with hl|rfl|hg
  · exact ordered hl h
  · rw [sub_self]; exact .zero
  · rw [← neg_sub]
    exact (ordered hg (by rw [← neg_sub]; exact h.neg)).neg

theorem const_mul {f : K → K} {a x} (hf : HasDifZ f x 1 a) (c : K) :
    HasDifZ (fun x => c * f x) x 1 (c * a) := by
  simpa only [zero_mul, zero_add] using (HasDifZ.const c).mul hf

end mean

abbrev up := t.c.upChart t.s
abbrev recoilFee := t.s.fy 0.25
def sway (f : K → K) (q z : K4) := f (z 3) - f (q 3)

def rise (q : K4) : K4 :=
  dil t.s.α⁻¹ (T.Glide.jac t.c.fold q *ᵥ t.c.ann.vel q)

section
variable [RoomTheory] [ArcTheory] [IntegrationTheory]

/-- Change of one coordinate up in Penrose coordinates is a
multiple of the change of an angular function, up to small error, if the velocity has
the corresponding form. -/
theorem recoil (hx : t.Range q) (hu : Price 0 u) {i : Fin 4} {c : K}
    {f : K → K} {w : ℝ} (hf : UniformZ w f)
    (bound : ∀ z, z 2 = q 2 →
      Price t.recoilFee (t.rise z i + c * difZ f (z 3) 1)) :
    Price t.recoilFee (t.up (t.arc q u) i - t.up q i + c * sway f q (t.arc q u)) := by
  have e := mean (c := t.recoilFee)
    (F := fun v => t.up (t.arc q v) i + c * f (t.arc q v 3))
    (G := fun v => t.rise (t.arc q v) i + c * difZ f (t.arc q v 3) 1)
    (by
      apply LiftsOn.add
      · exact (LiftsOn.const _).mul ((t.proper.fold_rate.lifts.comp (t.arc_lifts hx)
          (fun _ _ => t.range_chart (t.arc_range hx))).apply i)
      · exact (LiftsOn.const c).mul
          (hf.lifts.comp ((t.arc_lifts hx).apply 3) (fun _ _ => trivial)))
    (by
      intro v
      have h : HolAt t.c.fold (t.arc q v) :=
        ⟨_, t.proper.fold_rate.hol _ (t.range_chart (t.arc_range hx))⟩
      rw [rise, jac_mulVec h]
      exact (const_mul (((t.arc_velocity hx).comp h).apply i) _).add
        (const_mul ((t.arc_angle hx).comp ⟨_, hf.hol _⟩) c))
    (fun _ => bound _ (t.arc_pitch hx)) (hu.sub Price.zero)
  rw [t.arc_zero hx, add_sub_add_comm, ← mul_sub] at e
  exact e

def swayV (q z : K4) :=
  t.up z 0 - t.up q 0 + -t.offset q * sway t.s.W q z

def swayU (q z : K4) :=
  t.up z 1 - t.up q 1 + t.offset q ^ 2 / 2 * sway t.s.bough q z

theorem recoil_both {w : ℝ} (w_uniform : UniformZ w t.s.W) (b_uniform : UniformZ w t.s.bough)
    (hx : t.Range q) (hu : Price 0 u) (hd : Price (t.s.fy (-0.01)) (t.offset q)) :
    Price t.recoilFee (t.swayV q (t.arc q u)) ∧
    Price t.recoilFee (t.swayU q (t.arc q u)) := by
  constructor
  · apply t.recoil hx hu w_uniform
    intro z e
    change Price _ (t.s.α⁻¹ * _ + _)
    rw [← div_eq_inv_mul, neg_mul, ← sub_eq_add_neg, offset, ← e]
    exact (t.proper.glider z (by rw [e]; exact hd)).1
  · apply t.recoil hx hu b_uniform
    intro z e
    change Price _ (t.s.α⁻¹ ^ 2 * _ + _)
    rw [inv_pow, ← div_eq_inv_mul, offset, ← e]
    exact (t.proper.glider z (by rw [e]; exact hd)).2

end

/-! ## Energy formula -/

def song (q z : K4) := t.mismatch q * sway t.s.bough q z

variable {q' : K4} {h : ℝ}
variable (sec : t.Sector) (hard : t.Hard) {z : K4}

section energy
variable [BookTheory]
include sec hard

/-- Quadratic angular delay after subtracting the leading glider changes. -/
theorem song_identity (same : t.offset z = t.offset q) :
    t.delay q z + t.song q z / 2 =
      t.label.q * t.swayU q z + t.label.b * t.swayV q z := by
  unfold delay skin Chamber.skin Plane.scar Label.strut song mismatch sep
    swayU swayV sway Plane.bough up
  rw [← offset, ← offset]
  rw [same, t.b_eq sec hard]
  grind only

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [RoomTheory] [IntegrationTheory]

/-- The energy formula for delay on one glider. -/
theorem formula (hx : t.Range q) (he : t.Energy q) (hu : Price 0 u) :
    High 0 (t.delay q (t.arc q u) + t.song q (t.arc q u) / 2) := by
  rw [t.song_identity sec hard (t.arc_offset hx)]
  obtain ⟨hv, hu⟩ := t.recoil_both t.stock.planeW.toUniformZ t.stock.bough.toUniformZ
    hx hu ((t.offset_price sec hard he).mono (by xpay t.s.weight_pos []))
  exact (((t.bud sec).q_price.mul hu).high (by xpay t.s.weight_pos [])).add
    (((t.bud sec).b_price.mul hv).high (by xpay t.s.weight_pos []))

omit sec hard [BookTheory] in
theorem sway_price (hx : t.Range q) (hu : Price 0 u) :
    Price 0 (sway t.s.bough q (t.arc q u)) := by
  have b := t.stock.bough
  have m := mean (b.lifts.comp ((t.arc_lifts hx).apply 3) (fun _ _ => trivial))
    (fun v => (t.arc_angle hx).comp (b.holAt _)) (fun _ => b.slope _) (hu.sub Price.zero)
  rw [t.arc_zero hx] at m
  exact m

/-- Along chords moving within the two boxes, the delay has width.
* Δ(Δbough) costs exactly the angular width, paying the full mismatch
  coefficient.
* Δ(mismatch) is paid at the radial width. -/
theorem delay_width [BarkTheory]
    (b : t.Brink h q) (he : t.Energy q) (hq : q' ∈ t.box h q)
    (hu : Price 0 u) (hz : t.arc q' u ∈ t.box h (t.arc q u)) :
    High 0 (t.delay q' (t.arc q' u) - t.delay q (t.arc q u)) := by
  obtain ⟨he', hm⟩ := t.mismatch_motion sec b he (q' := q') (hq 2)
  have x := b.range t.quay
  have y := (t.brink_move b hq).range t.quay
  have hs : High 0 (t.song q' (t.arc q' u) - t.song q (t.arc q u)) := by
    unfold song
    rw [← sub_add_sub_cancel _ (t.mismatch q' * sway t.s.bough q (t.arc q u)),
      ← mul_sub, ← sub_mul]
    refine High.add ?_ ((hm.mul_price (t.sway_price x hu)).mono (add_zero _).ge)
    rw [sway, sway, sub_sub_sub_comm, ← neg_add_cancel t.s.bandN]
    have lo : t.s.fy t.s.geom ≤ t.s.bandN := by xpay t.s.weight_pos []
    exact Price.mul_high he' ((t.stock.bough.shift lo (hz 3)).sub
      (t.stock.bough.shift lo (hq 3)))
  have d := (t.formula sec hard y he' hu).sub (t.formula sec hard x he hu)
  rw [add_sub_add_comm, ← sub_div] at d
  have := d.sub ((hs.div (by zprice [] : Low 0 (2:K))).mono (sub_zero _).ge)
  rwa [add_sub_cancel_right] at this

end energy

/-! ## Long chords -/

abbrev feeA := Clip.ζA t.d
abbrev Long (μ : Ping) (q : K4) (H : ℝ) :=
  μ.Long t.chart (t.stoolA q) t.feeA H (Clip.legA t.c.ann t.d) (Clip.CheckA t.c.ann) t.E

variable {μ : Ping} {H : ℝ} {k : K} {x y : K4} (s : t.Long μ q H)
include s

section
variable (hx : t.put x ∈ (t.stoolA q).rows) (nk : μ.Near (t.stoolA q) t.feeA H k)
include hx nk

theorem leg_arc :
    Price 0 (k / t.c.ann.a) ∧
    t.child μ k x = t.arc x (k / t.c.ann.a) := by
  have e := s.valid hx nk
  unfold Clip.CheckA at e
  rw [show t.c.ann.pocket (t.put x) = x from t.take_put x] at e
  refine ⟨Price.of_abs_le (by zprice [] : Price 0 (20:K)) ?_, e.2⟩
  have a := t.proper.regular.a.pos
  rw [abs_div, abs_of_pos a, div_le_iff₀ a]
  exact e.1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) a.le)

theorem long_p : t.child μ k x 2 = x 2 := t.take_same (s.x hx nk)

theorem long_brink (b : t.Brink h x) : t.Brink h (t.child μ k x) := by
  constructor
  · rw [t.long_p s hx nk]
    exact b.wake
  · rw [t.long_p s hx nk]
    exact b.husk

theorem long_step (r : t.Range x) : t.Step μ k x := by
  rw [Step, Clip.legL, kid, s.x hx nk]
  exact ⟨r, fun _ => le_rfl⟩

theorem long_active (l : t.Live μ k x) (hw : t.Wake x) :
    t.Sector ∧ t.Energy x := by
  have p := t.long_p s hx nk
  have he := t.live_active l (by rwa [Wake, p])
  rwa [Energy, mismatch, sep, offset, p] at he

theorem long_move (hy : t.put y ∈ (t.stoolA q).rows)
    (b : t.Brink h x) (d : y ∈ t.box h x) :
    t.child μ k y ∈ t.box h (t.child μ k x) := by
  refine t.box_transfer b d ?_ ?_ ?_
  · exact (s.variation hx hy nk ((t.box_x d).mono (t.radial_lower b))
      (t.box_y d)).price.mono (by xpay t.s.weight_pos [t.quay.base_bounds, t.quay.ζA_eq])
  · rw [kid, kid, s.x hy nk, s.x hx nk]
    exact t.box_x d
  · rw [kid, kid, s.y hy nk, s.y hx nk, add_sub_add_right_eq_sub]
    exact t.box_y d

end

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [RoomTheory] [FaintTheory] [ElemTheory]
variable [IntegrationTheory] [BookTheory] [BarkTheory]

theorem long_goal (hq : t.Range q) : t.Goal q := by
  have o := t.centerA q
  have active (w : t.Wake q) (hs : t.Sounds q) : t.Sector ∧ t.Energy q :=
    let ⟨_, l⟩ := t.live s.toSpec o hs
    t.long_active s o (Ping.near o l.ne) l w
  refine ⟨t.support s.toSpec o hq ?_, active, ?_, ?_⟩
  · intro k l
    obtain ⟨p, e⟩ := t.leg_arc s o (Ping.near o l.ne)
    rw [e]
    exact ⟨t.long_step s o (Ping.near o l.ne) hq,
      (t.arc_shift hq p).mono (by xpay t.s.weight_pos [])⟩
  · intro σ ta hs
    obtain ⟨k, l⟩ := t.live s.toSpec o hs
    have step := t.long_step s o (Ping.near o l.ne) hq
    have ap := ta.1 _ (t.live_tassel l step ta).2
    change t.c.dial.Ap _ _ (_ * (_ / _)) at ap
    rw [t.quay.dial, mul_div_cancel₀ _ t.proper.regular.a.pos.ne'] at ap
    exact ((s.legal o l.ne).2.1 ap).elim
  · intro h b hs a
    refine t.criterion s.toSpec (active b.wake hs).1 b (fun _ => t.boxA b)
      (Clip.ζA_pos _).le (Hol.const 0) (fun _ _ => .zero) ?_
    -- Static angular gap. Not just width inheritance: even the relative
    -- leg phase stays slow thanks to the energy formula.
    intro x hx k l
    have bx := t.brink_move b hx
    have ox := t.boxA b hx
    have nk : μ.Near (t.stoolA q) t.feeA H k := Ping.near ox l.ne
    refine ⟨_, t.long_brink s ox nk bx, ?_⟩
    intro y hy k' e
    rw [sub_self, sub_eq_zero] at e
    subst k'
    have oy := t.boxA b hy
    have d : y ∈ t.box h x := (box_eq hx).ge hy
    have m := t.long_move s ox nk oy bx d
    refine ⟨m, fun hard => ?_⟩
    obtain ⟨p, f⟩ := t.leg_arc s ox nk
    rw [f, (t.leg_arc s oy nk).2] at m ⊢
    obtain ⟨z, he⟩ := t.long_active s ox nk l bx.wake
    exact t.delay_width z hard bx he d p m

end Eddy.Ticket
end

/-!
# Short chords

For the ADS mixed-band stability calculation through chord moves
(`jbelt`, `dstations`). This is case L: the legs are rides of a short
chord. We use both angular and depth-gap representations of the move.
We must address potential transfer from very narrow radial widths
to broader widths. And for a hard charge label we need nonstationarity
along any long enough integration gap.
-/

section
namespace Eddy.Ticket

open ZoomCalc D Chamber T.Glide
open D.Geo.Echo

variable [Request] [Design] [Forecast] [Zoom]
variable (t : Ticket)

abbrev leg := Clip.legL t.d
abbrev feeL := Clip.ζL t.d

abbrev Short (μ : Ping) (q : K4) (H : ℝ) :=
  μ.Short t.chart (t.stoolL q) t.feeL H t.span t.d.dial.Ldiam
    t.leg (Clip.CheckL t.c.ann t.d) t.E

abbrev Radial (μ : Ping) (q : K4) (H : ℝ) :=
  μ.Radial t.chart (t.stoolL q) t.feeL H t.span t.leg t.E

theorem rates (q) : Rates (t.stoolL q) t.feeL t.span := Clip.rates_short ..

variable {q : K4} {H : ℝ} {μ : Ping} {k : K}

theorem driftL {x : K4} (s : t.Short μ q H) (row : t.put x ∈ (t.stoolL q).rows)
    (nk : μ.Near (t.stoolL q) t.feeL H k) :
    Price (H - 2*t.s.seam) (t.child μ k x - x) :=
  t.take_price_from ((s.ride nk.awake).drift ((t.rates q).wide row) s.le_gap
    (s.price_near (t.rates q).nonneg nk).price)

theorem shallow_wake (w : t.Wake q) : t.put q 2 ≤ 1e-8*t.d.dial.Ldiam := by
  have pos : (0 : K) < 1e-8*t.d.dial.Ldiam := mul_pos (by karith) (Clip.ld_pos _)
  have low : Low (2*t.span) (1e-8*t.d.dial.Ldiam) := by
    zprice [Clip.ld_price t.d]
  have e := (t.wake_small w).abs_lt low
  rw [abs_of_pos pos, abs_lt] at e
  exact e.2.le

theorem wake_kid {z} (w : t.Wake (t.take z)) : High (2*t.span) (z 2) := by
  have h := t.wake_small w
  change High _ (t.c.ann.x _) at h
  rwa [t.quay.depth_pocket] at h

theorem to_radial [FlowTheory] [RoomTheory] (s : t.Short μ q H)
    (w : t.Wake q) (hs : t.Sounds q) :
    ∃ ν angle, t.Radial μ q H ν angle := by
  refine FlowTheory.radial s (t.rates q) (t.wake_small w) ?_
  obtain ⟨k, l⟩ := t.live s.toSpec (t.centerL q) hs
  have cw := t.live_wake l (s.legal (t.centerL q) l.ne) w
  have gap := (s.gap (t.centerL q) l.ne (.inl (t.shallow_wake w))).2
  by_contra! h
  exact gap.low (((t.wake_kid cw).sub (t.wake_small w)).mono (by karith [h]))

/-! ## Geometry of mixed widths

Use the depth-gap representation. For the variation estimate
the child angle inherits width if we take care not to change the
depth gap too much. That's affordable because radial variation
is small compared to the angular width, even allowing a loss for
changing from depth to angle at chord scale.
-/

variable {h : ℝ} {ν : Ping} {angle : K4 → K → K} {x y : K4} {k' : K}

theorem margin (b : t.Brink h x) : t.angular + t.span ≤ t.radial h := by
  unfold angular radial
  rw [add_right_comm]
  exact add_le_add_left (le_trans (by xpay t.s.weight_pos [t.quay.span_eq]) b.lower) _

theorem span_angular : t.span ≤ t.angular := by
  xpay t.s.weight_pos [t.quay.span_eq, t.quay.base_bounds]

theorem drift_angular : t.driftFee ≤ t.angular := by
  xpay t.s.weight_pos [t.quay.base_bounds]

/-- For a depth gap with good radial width, pocket drift varies very
little. First pass from depth gap to angle gap. A loss inversely
proportional to chord slope is acceptable here, and we can conclude
with the exact required width in angle gap.

Then vary parent only, at fixed angular gap (`v`); then angular gap
at fixed parent (`step`). -/
theorem radial_motion [FlowTheory] (s : t.Short μ q H) (r : t.Radial μ q H ν angle)
    (hx : t.put x ∈ (t.stoolL q).rows) (hy : t.put y ∈ (t.stoolL q).rows)
    (b : t.Brink h x) (d : y ∈ t.box h x)
    (nk : ν.Near (t.stoolL q) t.feeL (H + t.span) k)
    (dk : k' ∈ disc (H + t.span + t.feeL) k)
    (hk : High (t.radial h) (k' - k)) :
    High t.angular ((t.kid ν k' y - t.put y) - (t.kid ν k x - t.put x)) := by
  have slope := t.margin b
  have ge := s.le_gap
  have da : High t.angular (angle (t.put y) k' - angle (t.put x) k) := by
    rw [show t.angular = H + (t.angular - H) by karith]
    exact r.variation hx hy nk dk ((t.box_x d).mono (by karith [slope, ge]))
      ((t.box_y d).mono (by karith [ge])) (hk.mono (by karith [slope]))
  have na := r.near hx nk
  have pa := (s.price_near (t.rates q).nonneg na).price
  have g := FlowTheory.rides s (t.rates q) na.awake
  have v := (g.variation hx hy ((t.box_x d).mono (t.radial_lower b)) (t.box_y d) ge pa).1
  rw [min_self] at v
  rw [kid, kid, r.child hx nk, r.child hy (nk.around dk)]
  refine High.sub_trans ?_ (v.mono (by karith [ge, (t.rates q).lt]))
  rw [sub_sub_sub_cancel_right]
  exact (g.step hy (pa.mono ge) t.span_angular da).1

abbrev Spread (H h : ℝ) := H + t.span + t.feeL ≤ t.radial h

/-- When to slide the integration gap to hold child depth constant. -/
abbrev Slide (H h : ℝ) := t.Spread H h ∧ ¬t.Hard

open Classical in
def shift (H h : ℝ) (q : K4) : K4 → K :=
  if t.Slide H h then fun x => t.put q 2 - t.put x 2 else fun _ => 0

theorem shift_hol (H h q) : Hol (t.shift H h q) Set.univ := by
  unfold shift
  split
  · exact (Hol.const _).sub (t.put_hol.apply 2)
  · exact Hol.const _

theorem shift_hard (a : t.Hard) : t.shift H h q = fun _ => 0 :=
  ite_eq_right fun g => g.2 a

theorem shift_high (H) (hx : x ∈ t.box h q) :
    High (t.radial h) (t.shift H h q x) ∧
    High (H + t.span + t.feeL) (t.shift H h q x) := by
  unfold shift
  split
  next g =>
    have high := (t.box_x hx).sub_symm
    exact ⟨high, high.mono g.1⟩
  · exact ⟨.zero, .zero⟩

theorem slide_motion [FlowTheory] [BarkTheory] (s : t.Short μ q H)
    (r : t.Radial μ q H ν angle) (b : t.Brink h q)
    (hx : x ∈ t.box h q) (hy : y ∈ t.box h q)
    (nk : ν.Near (t.stoolL q) t.feeL (H + t.span) k)
    (e : k' - k = t.shift H h q y - t.shift H h q x) {h' : ℝ}
    (g : h' = h ∨ t.Slide H h) :
    t.child ν k' y ∈ t.box h' (t.child ν k x) := by
  have yr : y ∈ t.box h x := (box_eq hx).ge hy
  have d := t.brink_move b hx
  have X := t.boxL b hx
  have Y := t.boxL b hy
  have hp : High (t.radial h) (k'-k) := by
    rw [e]
    exact (t.shift_high H hy).1.sub (t.shift_high H hx).1
  have dk : k' ∈ disc (H+t.span+t.feeL) k := by
    rw [mem_disc, e]
    exact (t.shift_high H hy).2.sub (t.shift_high H hx).2
  have v := t.radial_motion s r X Y d yr nk dk hp
  refine t.box_transfer d yr (v.price.mono t.drift_angular) ?_ ?_
  · rw [kid, kid, r.x Y (nk.around dk), r.x X nk, add_sub_add_comm]
    rcases g with rfl|g
    · exact (t.box_x yr).add hp
    · rw [e, shift, ite_eq_left g, sub_sub_sub_cancel_left, sub_add_sub_cancel, sub_self]
      exact .zero
  · rw [sub_sub_sub_comm] at v
    simpa only [Pi.sub_apply, sub_add_cancel] using (v.apply 3).add (t.box_y yr)

/-- Threshold gap price. Hard labels sounding in the wake will force
gap price at least this (via nonstationarity). -/
abbrev threshold := t.rapid - t.s.fy (t.s.b' / 4)

/-- Called to transfer the box at a radial gap.
If parent width is very narrow compared to depth gap (`Spread`),
we can hold child depth fixed if soft; if hard we already inherit
the width, using the threshold condition and energy of the child.
If parent width is wider, then the depth gap is automatically so
small that brink geometry persists; just keep gap constant. -/
theorem radial_brink [BookTheory] [BarkTheory] [RoomTheory] (r : t.Radial μ q H ν angle)
    (close : t.Hard → t.threshold ≤ H)
    (X : t.put x ∈ (t.stoolL q).rows) (b : t.Brink h x) (l : t.Live ν k x) :
    ∃ h', t.Brink h' (t.child ν k x) ∧ (h' = h ∨ t.Slide H h) := by
  have w := t.live_wake l (r.spec.legal X l.ne) b.wake
  by_cases f : t.Spread H h
  · by_cases a : t.Hard
    · obtain ⟨sec, he⟩ := t.live_active l w
      refine ⟨h, (t.hard_brink sec a he).mono ?_, .inl rfl⟩
      have le : t.hardFee + t.c.baseFee ≤ t.threshold := by
        xpay t.s.weight_pos [t.quay.base_bounds, t.mag_bounds]
      unfold Spread radial at f
      have rates := t.rates q
      karith [le, f, close a, rates.nonneg, rates.lt]
    exact ⟨_, t.brink_wake w, .inr ⟨f, a⟩⟩
  · -- depth movement cannot leave the brink
    have sep : High (h - t.s.rindTilt) (t.child ν k x 2 - x 2) := by
      rw [child, take_p, kid, r.x X (Ping.near X l.ne), add_sub_cancel_left]
      refine ((r.spec.exact_price X l.ne).price.div t.quay.a_exact.low).high ?_
      have ft : t.feeL ≤ t.s.rindTilt := by
        xpay t.s.weight_pos [t.quay.ζL_eq]
      unfold Spread radial at f
      karith [not_le.mp f, ft]
    exact ⟨h, ⟨w, (t.quay.nudge b.wake b.husk sep).2⟩, .inl rfl⟩

/-! ## Nonstationarity for hard labels

The most rapidly varying part of the phase is the charge times
a longitudinal coordinate (fold coordinate 1, unpeeled).
Its derivative suffices. On a live leg, when the child is at
wake depth, this derivative has a lower bound from the chord
velocity test. -/

open scoped Matrix

abbrev loud := t.s.fy (t.s.b' / 100) - t.rapid

def spear (x : K4) := t.label.q * (t.c.upChart t.s x 1)

section
variable (s : t.Short μ q H) (l : t.Live μ k q)
include s l

theorem kid_hol :
    Hol (fun u => t.kid μ u q) (disc (H+t.feeL) k) :=
  (s.child_hol (Ping.near (t.centerL q) l.ne)).comp
    ((Hol.const _).pair Hol.id) (fun _ hk => ⟨t.centerL q, hk⟩)

theorem spear_slope [FlowTheory] [ArcTheory] [BookTheory] (a : t.Hard)
    (w : t.Wake (t.child μ k q)) :
    Low t.loud (difZ (fun u => t.spear (t.child μ u q)) k 1) := by
  obtain ⟨sec, he⟩ := t.live_active l w
  let z := t.kid μ k q
  let v := μ.velocity (t.put q) k
  have pay : Low (t.s.fy (t.s.b' / 100))
      ((T.Glide.jac t.c.fold (t.take z) *ᵥ (T.Glide.jac t.take z *ᵥ v)) 1) := by
    have row := t.centerL q
    have hcost := (s.exact_price row l.ne).price.mono s.le_gap
    have aw := Ping.awake row l.ne
    exact t.proper.pocket z v
      ((t.offset_price sec a he).mono (by xpay t.s.weight_pos []))
      ((FlowTheory.rides s (t.rates q) aw).velocity_price ((t.rates q).wide row) hcost)
      ((s.ride aw).valid row hcost).2.2.2.1
      ((s.slope row l.ne (t.wake_kid w)).low.mono (by xpay t.s.weight_pos [t.quay.span_eq]))
  have f : HolAt t.c.fold (t.take z) :=
    ⟨_, t.proper.fold_rate.hol _ (t.range_chart (t.wake_range w))⟩
  have h : HolAt t.take z := t.take_hol.atZ_of_univ
  have j : HolAt (fun u => t.kid μ u q) k := ⟨_, t.kid_hol s l⟩
  rw [jac_mulVec f, jac_mulVec h] at pay
  have d : HasDifZ (fun u => t.spear (t.child μ u q)) k 1
      (t.label.q * ((t.s.α⁻¹)^2 * difZ t.c.fold (t.take z) (difZ t.take z v) 1)) :=
    (((((j.hasDifZ 1).comp h).comp f).apply 1).linear
      (LinearMap.mulLeft K _)).linear (LinearMap.mulLeft K _)
  rw [d.difZ]
  have p := (alpha_exact t.s).inv.pow 2
  exact ((t.q_exact sec a).low.mul (p.low.mul pay)).mono (by
    unfold loud rapid
    push_cast
    karith)

end

/-! The prices used in both the zero test and the width argument: -/

/-- Variation fee in final coordinates for phase comparison.
A movement at this fee changes the rapid phase by at most
log-size `-hushCost`. -/
abbrev hush := t.rapid - t.s.fy (0.26 * t.s.b')

abbrev hushCost := t.s.fy (-0.27 * t.s.b')

/-- Ambient and testing fees for nonstationarity. -/
abbrev bulb := t.rapid - t.s.fy (0.18 * t.s.b')
abbrev test := t.rapid - t.s.fy (0.04 * t.s.b')

theorem hush_hard : t.hardFee ≤ t.hush := by
  xpay t.s.weight_pos [t.mag_bounds]

theorem hush_box : disc t.hush x ⊆ t.box t.hardFee x := by
  have ang : t.s.bandN ≤ t.hardFee := by xpay t.s.weight_pos []
  have low : t.s.rindTurn ≤ t.hardFee := by xpay t.s.weight_pos []
  intro y hy i
  have high := ((mem_disc.mp hy).apply i).mono t.hush_hard
  fin_cases i
  · exact high.mono low
  · exact high.mono low
  · exact high
  · exact high.mono ang

theorem close_drift (s : t.Short μ q H) (X : t.put x ∈ (t.stoolL q).rows)
    (nk : μ.Near (t.stoolL q) t.feeL H k) (close : t.threshold ≤ H) :
    t.child μ k x ∈ disc t.hush x := by
  have clear : t.hush + 2*t.s.seam < t.threshold := by
    rw [hush, threshold, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, sub_lt_sub_iff_left]
    xpay t.s.weight_pos []
  exact mem_disc.mpr ((t.driftL s X nk).high (by karith [close, clear]))

theorem bulb_drift [FlowTheory] (s : t.Short μ q H) (l : t.Live μ k q)
    (u : k' ∈ disc t.bulb k) : t.child μ k' q ∈ disc t.hush (t.child μ k q) := by
  have row := t.centerL q
  have cost := (s.exact_price row l.ne).price.mono s.le_gap
  have g := FlowTheory.rides s (t.rates q) (Ping.awake row l.ne)
  have ge : t.span ≤ t.bulb := by
    xpay t.s.weight_pos [t.quay.span_eq, t.mag_bounds]
  exact mem_disc.mpr ((t.take_price (g.step row cost ge u).1.price).high
    (by rw [hush, bulb, sub_sub, sub_lt_sub_iff_left]; xpay t.s.weight_pos []))

theorem bulb_wide (far : H < t.threshold) : H + t.feeL ≤ t.bulb :=
  le_trans (add_le_add_left far.le _) (by
    rw [threshold, bulb, sub_add_eq_add_sub, ← sub_sub_eq_add_sub, sub_le_sub_iff_left]
    xpay t.s.weight_pos [t.quay.ζL_eq])

theorem spear_hol (hq : x ∈ t.Q) : Hol t.spear (disc t.apron x) := by
  exact (Hol.const _).mul ((Hol.const _).mul
    (((t.proper.fold_rate.hol _ hq).apply 1).mono (disc_anti (by xpay t.s.weight_pos []))))

theorem hush_turn : t.s.rindTurn ≤ t.hush := by xpay t.s.weight_pos [t.mag_bounds]
theorem hush_apron : t.apron ≤ t.hush := t.apron_turn.trans t.hush_turn

theorem test_smaller : t.bulb ≤ t.test := by
  rw [bulb, test, sub_le_sub_iff_left]
  xpay t.s.weight_pos []

theorem slack : 0 ≤ t.hushCost + 2 * (t.test - t.bulb) := by
  rw [bulb, test, sub_sub_sub_cancel_left]
  xpay t.s.weight_pos []

theorem slope_cost : t.loud < -t.test := by
  rw [test, loud, neg_sub, sub_lt_sub_iff_right]
  xpay t.s.weight_pos []

variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [RoomTheory] [FaintTheory] [ElemTheory]
variable [BookTheory]

theorem spear_cost (sec : t.Sector) (a : t.Hard) (hq : x ∈ t.Q) (d : y ∈ disc t.hush x) :
    High t.hushCost (t.spear y - t.spear x) := by
  rw [spear, spear, ← mul_sub]
  refine ((t.q_exact sec a).price.mul_high
    (t.stock.up1_shift hq (t.apron_fee.trans t.hush_apron) d)).mono ?_
  rw [hush, rapid]
  have : t.hushCost ≤ -(t.s.fy (0.26 * t.s.b')) - t.s.fee := by xpay t.s.weight_pos []
  karith [this]

theorem weak_cost (sec : t.Sector) (hq : x ∈ t.Q) (d : y ∈ disc t.hush x) :
    High 0 ((t.skin y - t.spear y) - (t.skin x - t.spear x)) := by
  have hl : t.s.fy t.s.geom ≤ t.hush := by xpay t.s.weight_pos [t.mag_bounds]
  have e z : t.skin z - t.spear z = t.label.b * t.c.rod t.s z -
      t.label.strut * t.s.bough (z 3) := by
    rw [skin, spear, skin_eq, sub_right_comm, add_sub_cancel_left]
  rw [e, e]
  rw [sub_sub_sub_comm, ← mul_sub, ← mul_sub]
  exact (((t.bud sec).b_price.mul_high
      (t.stock.rod_shift hq hl d)).mono (by xpay t.s.weight_pos [t.mag_bounds])).sub
    (((t.bud sec).strut.mul_high
      (t.stock.bough.shift hl ((mem_disc.mp d).apply 3))).mono
      (by xpay t.s.weight_pos [t.mag_bounds]))

theorem delay_cost (sec : t.Sector) (a : t.Hard) (hq : x ∈ t.Q)
    (d : y ∈ disc t.hush x) : Price t.hushCost (t.delay x y) := by
  have := t.weak_cost sec hq d
  rw [sub_sub_sub_comm] at this
  have g := (this.mono (by xpay t.s.weight_pos [])).add (t.spear_cost sec a hq d)
  rw [sub_add_cancel] at g
  exact g.price

def bell (a x) := KC.phase (t.foil a x - t.spear x) * t.strip t.f (a, x)

/-- Analytic amplitude on a narrow disc about a hard energetic child. -/
theorem bell_hol (sec : t.Sector) (b : t.Brink t.hardFee x) (a) :
    Hol (t.bell a) (disc t.hush x) := by
  have hq := t.range_chart (b.range t.quay)
  unfold bell
  refine Hol.mul ?_ ((t.fresh.1.hol a b.wake b.husk).comp
    ((Hol.const a).pair Hol.id) (fun _ h => ⟨mem_disc_self, t.hush_box h⟩))
  have e y : t.foil a y - t.spear y =
      (t.skin y - t.spear y + (t.b.charge t.m.word).1 * a 0 + (t.b.charge t.m.word).2 * a 1) +
        t.c.clapper t.s t.v t.m a y := by
    rw [foil, foil_eq, add_sub_right_comm, add_sub_right_comm, add_sub_right_comm]
    rfl
  simp only [e]
  have c := (t.stock.clapper_phase hq t.m a).comp (U := disc t.hush x)
    ((Hol.const a).pair Hol.id) (fun _ h => ⟨mem_disc_self, disc_anti t.hush_turn h⟩)
  refine phase_hol_add (phase_hol_add (phase_hol_add ?_ (Hol.const _)) (Hol.const _)) c
  exact (hol_phase _).comp
    (((t.skin_hol hq).sub (t.spear_hol hq)).mono (disc_anti t.hush_apron))
    (fun _ h => t.weak_cost sec hq h)

variable [BarkTheory] [OscTheory] [FlowTheory]

/-- Microscopic nonstationarity of the integrand.
On a `bulb` disc: factor as the rapidly varying phase of
the spear times an analytic amplitude. At the narrower `test`
wavelength the spear phase still oscillates thanks to
`spear_slope`, but its quadratic error doesn't. -/
theorem ns (s : t.Short μ q H) (hard : t.Hard) (far : H < t.threshold)
    (l : t.Live μ k q) (w : t.Wake (t.child μ k q)) (a : Sky) :
    NonstationaryZ t.test (μ.integrand t.chart (t.input a) (t.put q)) k := by
  obtain ⟨sec, he⟩ := t.live_active l w
  have hq := t.range_chart (t.wake_range w)
  have b := t.hard_brink sec hard he
  have c : Hol (fun u => t.child μ u q) (disc t.bulb k) :=
    t.take_hol.comp ((t.kid_hol s l).mono (disc_anti (t.bulb_wide far))) (fun _ _ => trivial)
  have m : Hol (fun u => t.weight μ u q) (disc t.bulb k) :=
    (s.weight_hol k).comp ((Hol.const _).pair Hol.id)
      (fun _ h => ⟨t.centerL q, disc_anti (t.bulb_wide far) h⟩)
  refine (nonstationaryZ_of_phase t.test_smaller t.slack
    (((t.spear_hol hq).mono (disc_anti t.hush_apron)).comp c (fun _ => t.bulb_drift s l))
    (fun _ h => (t.spear_cost sec hard hq (t.bulb_drift s l h)).price)
    ((m.mul ((t.bell_hol sec b a).comp c (fun _ => t.bulb_drift s l))).mono
      (disc_anti t.test_smaller)) Price.one
    (fun p => t.spear_slope s l hard w (p.high t.slope_cost))).congr (fun u _ => ?_)
  beta_reduce
  rw [smul_eq_mul, mul_left_comm, bell, ← mul_assoc (KC.phase _), ← KC.phase_add,
    add_sub_cancel, strip, bast, ← foil, ← mul_assoc (KC.phase _), ← KC.phase_add,
    add_neg_cancel, KC.phase_zero, one_mul]
  rfl

/-- If all live children are in wake, any hard charge that
sounds after integration forces very short gaps. Applies even
at non-wake observations for input localized with a tassel. -/
theorem close (s : t.Short μ q H) (hs : t.Sounds q)
    (awake : ∀ k, t.Live μ k q → t.Wake (t.child μ k q)) (hard : t.Hard) :
    t.threshold ≤ H := by
  by_contra! far
  obtain ⟨a, ha⟩ := hs
  apply ha
  rw [pos, ← t.chart_put]
  refine (s.eq (still a) (t.lifts a) (t.centerL q)).trans ?_
  refine volumeZ_eq_zero_of_nonstationary (s.integrand_lifts (t.centerL q) (t.lifts a))
    ⟨H, fun k ne => (s.exact_price (t.centerL q) (left_ne_zero_of_mul ne)).price⟩ ?_
  intro k ne
  have l : t.Live μ k q :=
    ⟨left_ne_zero_of_mul ne, a, right_ne_zero_of_mul ne⟩
  exact ⟨_, t.ns s hard far l (awake k l) a⟩

/-! ## Width of hard short-gap phase delays

Work on a much larger comparison disc in the glider chart. We
know the depth gap is so short that the real phase delay on that
whole disc can't be very large. Therefore it varies slowly on the
wake width box. -/

omit [OscTheory] [BarkTheory] [FlowTheory] in
theorem delay_short (s : t.Short μ q H) (r : t.Radial μ q H ν angle)
    (sec : t.Sector) (hard : t.Hard) (close : t.threshold ≤ H)
    (nk : ν.Near (t.stoolL q) t.feeL (H+t.span) k)
    (b : t.Brink h q) (hx : x ∈ t.box h q) (hy : y ∈ t.box h q) :
    High 0 (t.delay y (t.child ν k y) - t.delay x (t.child ν k x)) := by
  have hq := t.range_chart (b.range t.quay)
  have skin := t.skin_hol hq
  have drift z (hz : z ∈ disc t.apron q) : t.child ν k z ∈ disc t.hush z := by
    rw [child, kid, r.child (t.apronL hz) nk]
    exact t.close_drift s (t.apronL hz) (r.near (t.apronL hz) nk) close
  have c : Hol (t.child ν k) (disc t.apron q) :=
    t.take_hol.comp ((r.spec.child_hol nk).comp
      ((t.put_hol.mono (Set.subset_univ _)).pair (Hol.const k))
      (fun _ hz => ⟨t.apronL hz, mem_disc_self⟩)) (fun _ _ => trivial)
  have f : Hol (fun z => t.delay z (t.child ν k z)) (disc t.apron q) :=
    (skin.comp c (fun z hz => (disc_eq hz).le
      (disc_anti t.hush_apron (drift z hz)))).sub skin
  exact (f.high_sub_disc (fun z hz => t.delay_cost sec hard
    (t.stock.kit.disc_Q hq (disc_anti t.apron_fee hz)) (drift z hz))
    (t.box_apron b hy) (t.box_apron b hx)
    (mem_disc.mp ((disc_eq (b.coarse hx)).ge (b.coarse hy)))).mono
      (by xpay t.s.weight_pos [])

/-! ## Assembling the short case -/

variable (s : t.Short μ q H)
include s

theorem short_active (hs : t.Sounds q)
    (awake : ∀ k, t.Live μ k q → t.Wake (t.child μ k q)) :
    t.Sector ∧ t.Energy q ∧ (t.Hard → t.threshold ≤ H) := by
  have g := t.close s hs awake
  obtain ⟨k, l⟩ := t.live s.toSpec (t.centerL q) hs
  obtain ⟨sec, he⟩ := t.live_active l (awake k l)
  refine ⟨sec, ?_, g⟩
  by_cases a : t.Hard
  · have o := t.centerL q
    have d := t.close_drift s o (Ping.near o l.ne) (g a)
    exact t.energy_motion sec a he
      (((mem_disc.mp d).apply 2).sub_symm.mono t.hush_hard)
  exact t.energy_soft a q

theorem short_tassel (hq : t.Range q) {σ} (ta : t.TasselInput σ) (hs : t.Sounds q) :
    t.pos q ∈ t.c.tussock t.s σ := by
  have o := t.centerL q
  have childT k (l : t.Live μ k q) := t.live_tassel l (s.legal o l.ne) ta
  obtain ⟨sec, he, g⟩ := t.short_active s hs (fun k l => (childT k l).1)
  obtain ⟨k, l⟩ := t.live s.toSpec o hs
  have a := ta.2.1
  have d := t.close_drift s o (Ping.near o l.ne) (g a)
  exact (t.quay.tassel_chart hq).mpr ⟨t.offset_price sec a he,
    (childT k l).2.of_price (((mem_disc.mp d).apply 3).sub_symm.price.mono
      (by xpay t.s.weight_pos [t.mag_bounds]))⟩

theorem short_goal [IntegrationTheory] (hq : t.Range q) : t.Goal q := by
  have o := t.centerL q
  have active (w : t.Wake q) (hs : t.Sounds q) :=
    t.short_active s hs (fun _ l => t.live_wake l (s.legal o l.ne) w)
  refine ⟨t.support s.toSpec o hq ?_, (fun w hs => ⟨(active w hs).1, (active w hs).2.1⟩),
    fun ta => t.short_tassel s hq ta, ?_⟩
  · intro k l
    exact ⟨s.legal o l.ne, (t.driftL s o (Ping.near o l.ne)).mono
      (le_trans (by xpay t.s.weight_pos [t.quay.span_eq]) (sub_le_sub s.le_gap le_rfl))⟩
  intro h b hs a
  obtain ⟨sec, -, g⟩ := active b.wake hs
  obtain ⟨ν, angle, r⟩ := t.to_radial s b.wake hs
  refine t.criterion r.spec sec b (fun _ => t.boxL b) (t.rates q).nonneg
    (t.shift_hol H h q) (fun _ hx => (t.shift_high H hx).2) ?_
  intro x hx k l
  have row := t.boxL b hx
  have nk : ν.Near (t.stoolL q) t.feeL (H+t.span) k := Ping.near row l.ne
  obtain ⟨h', z, v⟩ := t.radial_brink r g row (t.brink_move b hx) l
  refine ⟨_, z, fun y hy _ e => ⟨t.slide_motion s r b hx hy nk e v, fun hard => ?_⟩⟩
  rw [t.shift_hard hard, sub_self, sub_eq_zero] at e
  rw [e]
  exact t.delay_short s r sec hard (g hard) nk b hx hy

end Eddy.Ticket
end

/-! # Echo lemma -/

section

open Eddy Chamber ZoomCalc D D.Geo.Echo

variable [Request] [Design] [Forecast]
variable [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable [RoomTheory] [FaintTheory] [ElemTheory]
variable [IntegrationTheory] [BookTheory] [BarkTheory]
variable [OscTheory] [FlowTheory]

theorem Eddy.Ticket.goal [Zoom] (t : Ticket) (q : K4) (hq : t.Range q) : t.Goal q := by
  rcases t.quay.arcade.move t.move with ⟨H, -, l⟩ | ⟨-, H, a⟩
  · obtain ⟨μ, s⟩ := l (t.put q 2) (t.put q 3) hq
    exact t.short_goal s hq
  · obtain ⟨μ, s⟩ := a (t.put q 2) (t.put q 3) hq
    exact t.long_goal s hq

public theorem rindTheory : RindTheory where
  bounce quay book speed tier lift fresh move := by
    let t : Ticket := {
      stock := stock_of quay book speed tier
      tier := tier
      lift := lift
      fresh := fresh
      move := move
      .. }
    have h := t.finish t.goal
    exact ⟨h.1, fun σ g a p => h.2 σ ⟨g, a, p⟩⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.rindTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
