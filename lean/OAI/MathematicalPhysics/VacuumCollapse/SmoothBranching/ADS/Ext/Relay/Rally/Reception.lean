module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEmber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally.Spans
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetSlipway
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetKnife
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeAtlas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Moving at polar coincidences; assembly of the ray motion results

At the waist the only extra caution is the active depth.
It throttles legal movements where there's angular alignment.
We use the hard interaction option for the motion on this lane:
actors can ride with even more mobility than our pose test,
while secancy allows the needed affine sliding across thin depth.

* Make one depth (`aisle`) selecting the hot sheet if any.
* At a thin crossing the selected sheet remains hot through
  differentiation, letting us use `VeinCross`.
* `porch`: lane permit and motion coverage.
* Finally assemble with all the actor receipts, earning `Rally`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc DSL Room Room.Zones Wax Heel Stave Silo
open Zinc (Iron)

open Room.Polaris
open scoped Filter

variable [Zoom]

def hot (P : Pier) (x : Pin) (i : Bool) : Prop :=
  x.2 ∈ P.lines.active ∧ P.Hot i x.2

/-- Pose lane at the polar waist. -/
def aisle [Grain] (P : Pier) : Lane where
  toGrid := .pace P.lines.frame
  pocket := polarPocket
  exposure := {x | ∃ i, hot P x i}
  depth := by
    classical
    exact fun x => if hot P x true then P.lines.z true x.2 else P.lines.z false x.2
  width := fun _ => P.lines.frame.σ

variable [Request] [Design] [Forecast]

private theorem point_hol [PiecerAll] [ArcTheory] {a : Take} (h : a.Clean)
    (e v l t) : HolAt (point (a.half e) v l) t := by
  have pos := (h.solo.fit.broad e).platform.pos
  have g : HolAt (fun t' => (v, l, t')) t :=
    (.pair (.const _) (.pair (.const _) .id))
  exact .pair (.const _) (((pos.hol _).at_disc mem_disc_self).comp g)

variable [Block] [Grain]

structure Entry (c : Coupon) (μ : K) (P : Pier) : Prop where
  layout : Layout c P
  b : Budget c μ
  fresh : c.Fresh
  mark : VeinMark P

variable {c : Coupon} {μ : K} {P : Pier}

namespace Entry

variable (g : Entry c μ P)
include g

theorem pos : 0 < P.lines.frame.σ :=
  g.layout.frame.symm ▸ g.b.spin.pos

theorem cost : (aisle P).T = s 302 :=
  congrArg Zones.Frame.T g.layout.frame

theorem grid : (aisle P).toGrid = Seal.porch.grid c μ := by
  change Grid.pace P.lines.frame = _
  rw [g.layout.frame]
  rfl

theorem depth {x i} (hx : hot P x i) :
    (aisle P).depth x = P.lines.z i x.2 := by
  simp only [aisle]
  split
  next ht => rw [g.mark.unique _ hx.1 hx.2 ht.2]
  next ht => cases i <;> [rfl; contradiction]

variable [AxK.Theory]

theorem move {x y i} (hx : hot P x i)
    (pace : P.lines.frame.pace x y) : hot P y i :=
  g.layout.hot_of g.mark hx.1 pace hx.2

theorem exposed {x y} (hx : x ∈ (aisle P).exposure)
    (pace : P.lines.frame.pace x y) :
    y ∈ (aisle P).exposure :=
  let ⟨_, h⟩ := hx
  ⟨_, g.move h pace⟩

theorem ok : (aisle P).OK where
  near := pace_equiv _
  keeps hx n :=
    ⟨g.layout.polar hx n.1,
     fun h => g.exposed h n.1,
     fun h => g.exposed h ((pace_equiv _).symm n.1)⟩
  pos _ _ := g.pos
  slow _ _ _ := by simp [aisle]
  arc := by
    rintro x _ ⟨i, hx⟩
    exact (g.mark.hol i x hx.1).congr (fun _ pace => (g.depth (g.move hx pace)).symm)
  high := by
    rintro x y _ ⟨i, hx⟩ pace
    rw [g.depth hx, g.depth (g.move hx pace), g.cost]
    exact (g.mark.move i x y hx.1 pace).1

/-- The test indexed by sheet and the single-depth test agree.
For non-hot sheets in the test, depth itself isn't small
and pace already pays. -/
theorem nudge : (aisle P).nudge = P.lines.near := by
  funext x y
  apply propext
  constructor
  · rintro ⟨pace, fee⟩
    refine ⟨pace, fun act i pos => ?_⟩
    by_cases hii : High 0 (P.lines.z i x.2)
    · have hx : hot P x i := ⟨act, pos, hii⟩
      have hi := fee ⟨i, hx⟩
      rw [g.depth hx, g.depth (g.move hx pace)] at hi
      rw [add_comm]
      exact hi
    · have hz : Low 0 (P.lines.z i x.2) := hii
      have lo : Low 0 (P.lines.frame.σ + |P.lines.z i x.2|) :=
        hz.of_abs_le ((le_add_of_nonneg_left g.pos.le).trans (le_abs_self _))
      exact (((g.mark.move i x y act pace).1).div lo).mono (by eprice [])
  · rintro ⟨pace, fee⟩
    refine ⟨pace, ?_⟩
    rintro ⟨i, hx⟩
    rw [g.depth hx, g.depth (g.move hx pace), add_comm]
    exact fee hx.1 i hx.2.1

theorem probes : (aisle P).probes = P.lines.probes := by
  rw [Lines.probes, g.layout.region, Lane.probes, g.nudge]
  rfl

omit [AxK.Theory] in
theorem spot {f : K → Half K} {v l t}
    (thin : (aisle P).thin (point f v l t)) (light : Bright ((f v).light (l, t))) :
    ∃ i, hot P (point f v l t) i ∧ hit P (f v) l i t := by
  obtain ⟨⟨i, hot⟩, den⟩ := thin
  refine ⟨i, hot, hot.1, light, hot.2.1, ?_⟩
  rw [Lane.den, g.depth hot, g.cost] at den
  exact den.of_abs_le ((le_add_of_nonneg_right g.pos.le).trans (le_abs_self _))

variable [PiecerAll] [ArcTheory]
variable {a : Take} {e : Bool}

/-- Vein secancy pays. Transfer the derivative test: we differentiate
only on the hot sheet, and it remains hot on nearby parameters. -/
theorem pierced (ha : a.Clean) (cross : ∀ v l, VeinCross P (a.half e v) l) :
    Pierced (a.half e) (aisle P) := by
  intro v l
  obtain ⟨δ, hp, sec⟩ := (cross v l).secant
  refine ⟨δ, hp, ?_⟩
  intro s t _ leg mid thin
  obtain ⟨i, hot, hit⟩ := g.spot thin leg.first
  constructor
  · let track := point (a.half e) v l
    have agrees : (aisle P).depth ∘ track =ᶠ[nhdsZ s] fun r => P.lines.z i (track r).2 := by
      obtain ⟨q, cont⟩ := (point_hol ha e v l s).contAtZ ((SmoothBranching.ADS.s 302 : ℝ) + Wage.sp c.dw)
      filter_upwards [eventually_high_nhdsZ q] with r hr
      exact g.depth (g.move hot (g.layout.pace_of g.b (cont hr)))
    rw [difZ_congr agrees]
    exact (cross v l).transverse hit
  · intro thin' d
    obtain ⟨_, _, endhit⟩ := g.spot thin' leg.last
    rw [g.cost]
    exact sec hit endhit d (fun r hr => (mid r hr).2)

end Entry

variable [PiecerAll]

/-- Crossings for relevant actors. -/
def Crossings (c : Coupon) (P : Pier) : Prop :=
  ∀ a : Take, a.plays → a.b = c.y → a.crop = .full →
    a.role = .wall ∨ a.role = .pole →
    ∀ e v l, VeinCross P (a.half e v) l

variable [AxK.Theory] [ArcTheory] [Peaks] [Iron]
variable [Press] [Head] [Harmony] [Loom] [Facia]

namespace Entry
variable (g : Entry c μ P) (w : Wallet.Sealed c) (cross : Crossings c P)
include g w cross

theorem pierced_here {a : Take} {d} (scope : a.Scope c d) (crop : a.crop = .full)
    (e) : Pierced (a.half e) (aisle P) := by
  by_cases low : a.role.rank < 8
  · -- these actors are not present in the chamber
    intro v l
    refine ⟨1, one_pos, ?_⟩
    intro s t _ leg mid
    have absent := (harbor w v).expires d _ low
    exact (absent (mid _ Set.left_mem_uIcc).1 (alive scope leg.first)).elim
  have role : a.role = .wall ∨ a.role = .pole := by
    revert low
    cases a.role <;> decide
  have eq : a.b = c.y := by
    rw [scope.eq]; cases d; rfl; exact g.b.solo g.fresh.solo
  exact g.pierced scope.clean (cross a scope.plays eq crop role e)

theorem permit : Permit c μ .porch .porch (aisle P) where
  ok := g.ok
  fine := by
    rw [g.nudge]
    intro x _ y h
    exact g.layout.near g.b g.fresh.age g.mark h
  seat := polar_seat
  nom := by
    intro d a ha
    have pos : 0 ≤ (aisle P).T := by rw [g.cost]; eprice []
    exact polar_hol g.b g.fresh d ha.2.1 pos ha.1 (fun _ ht => (ha.2.2 _ ht).1.1)
  earned := g.fresh
  grid := g.grid
  crop := rfl
  charge := id
  gate := by
    intro a d scope crop choose e
    refine ⟨True, ?_, polar_secure w g.fresh.age scope, fun _ => g.pierced_here w cross scope crop e⟩
    intro x _ _
    refine ⟨?_, ?_, fun n => (n trivial).elim⟩
    · revert choose; cases a.role <;> decide
    · rw [Seal.goal, ← g.grid]
      exact fun _ n => ⟨n.1, fun exp => by cases exp⟩

end Entry

/-- Lane coverage in the polar test at a pier. -/
theorem porch (b : Budget c μ) (w : Wallet.Sealed c) (fresh : c.Fresh)
    (l : Layout c P) (mark : VeinMark P) (cross : Crossings c P) :
    Covered c μ .porch P.lines.probes := by
  have g : Entry c μ P := ⟨l, b, fresh, mark⟩
  rw [← g.probes]
  exact (g.permit w cross).covered

end

/-! ## Motion on the ensemble -/

section

open ZoomCalc DSL Room Room.Zones Wax Silo
open Zinc (Iron)

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]
variable [Loom] [Facia] [Keel] [Aperture] [Vista] [Bell] [Rider]
variable [Press] [Head] [Harmony] [Meridian]
variable [Range] [Wax.Ramp] [Wax.Vein]
variable [AxK.Theory] [ArcTheory]
variable [Forecast.Ready] [Peaks.OK] [Pole.Survey] [Wallet.Slipway]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
variable {p : Province} {g : Ensemble}

private theorem covered (hp : p.OK) (hg : g.OK p)
    (j : VenueLane) {z} (paid : j.paid g.coupon Calendar.slow z) :
    Covered g.coupon Calendar.slow j (j.probes g.coupon Calendar.slow z) := by
  have tiny := Wax.tiny hp hg
  have b : Budget g.coupon Calendar.slow :=
    ⟨tiny.wages, tiny.coins, Calendar.tag_slow.pos.ne', tiny.solo⟩
  have peaks : SmoothPeak := fun _ _ _ h => Wallet.peakK_high h
  have layout : Layout g.coupon (Keel.pier g.coupon.y) := by
    rw [Wallet.Slipway.eq]
    exact ⟨rfl,rfl,rfl⟩
  have w := Meridian.sealed hp hg
  cases j with
  | cap => exact cap b paid w z
  | opening => exact opening b paid.2 peaks paid.1 w
  | floor => exact floor b w paid.1 paid.2 (Ramp.floor hp hg paid) z
  | face => exact faces hp hg b w paid
  | porch => exact porch b w paid layout (Vein.mark hp hg paid) (Vein.crosses hp hg paid)

end

variable [Lens.Theory] [CrossTheory] [ChartTheory] [IntegrationTheory]
variable [Film] [Zinc.Treasury] [Wax.Stamped] [Ember]

theorem reception : Rally where
  runs hp hg j _ paid := (covered hp hg j paid).runs
  courses hp hg j _ paid d t a free ha crop choose := by
    have cv := covered hp hg j paid
    have dress := Ember.dressed hp (hg.day d) ha.pays
    refine cv.courses (d := d) (Take.scope hp hg ha.plays ?_) crop choose dress ?_
    · cases d <;> exact ha.eq
    intro i earn crop' e choose'
    have rank : 6 ≤ a.role.rank := by
      revert choose'
      cases i <;> cases a.role <;> decide
    exact (Stamped.issues rank hp hg).ride i d a t earn choose' rfl free ha crop' e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Rally.reception

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally
