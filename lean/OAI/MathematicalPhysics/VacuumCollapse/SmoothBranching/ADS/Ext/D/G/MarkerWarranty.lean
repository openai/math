module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutSurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerMigration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Prize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.MarkerFilm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.IrisDisplay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIRendering
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Yard.MarkerSeam

/-!
# Transition packets: warranty and guest proofs

For one leaf with ink
and for initial packets: price, occupancy, sliding and overlap
(`makeMarker`). Also, as needed when using the guest:

* `makeMigration`: matching
* `makeMirror` and `makeDisplay`: real recipe and its service
  as a renderer of that guest
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

section

-- A single provider is proved here; carry its contracts throughout.

set_option linter.unusedSectionVars false

open Ultra ZoomCalc Lyre Head Geo DSL Rotate T.Glide
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [E.Size] [Flute]
variable [Pen.Press] [Camera] [Heads] [Sprig] [Lawn] [Return] [CameraLaw]
variable [Shell] [Quay]

namespace Issue
variable [Zoom]
variable {i : Issue} (r : i.Credible)
variable {e : Option EChi} (u : i.Usage e)
variable {ρ ρ' : Type} [Finite ρ] [Finite ρ']
variable {y : Yard i.menu ρ} {y' : Yard i.menu ρ'}
variable {l : Leaf i.menu} {I : Ink ρ} {I' : Ink ρ'}

include r u in
theorem backyard_exists (t z : K) :
    ∃ y : Yard i.menu Unit, i.Permit e y ∧ y.wind 0 = i.drift t z := by
  -- Use a yard with constant wind.
  have proper := r.backyard.proper Unit e (fun _ => (t, z)) u
    ⟨LiftsOn.const _, fun _ => Hol.const _⟩
    (fun _ _ _ => mem_disc_self)
  exact ⟨_, ⟨proper, rfl, rfl⟩, rfl⟩

namespace Permit

variable (p : i.Permit e y) (p' : i.Permit e y')

include p

theorem roll : y.b = i.roll := by
  rw [Yard.b, p.skin]
  rfl

include r u

theorem package : y.skin.Package i.ann := by
  rw [p.skin]
  exact r.suite.piece e u

theorem coast (h) : y.b.Coast i.ann h := by
  rw [p.roll]
  exact r.ready.coast h

theorem unit (hv : l.Valid) (he : y.skin.enjoys l.hue) :
    y.Launches i.post l 1 where
  length := by rw [p.skin]; exact r.suite.length
  enjoys := he
  valid := hv
  fixed := p.fixed
  dye := {
    lifts := LiftsOn.const _
    duplicate := by intros; rfl
    arc := by intros; exact Arc.const 1
    hol := by intros; exact Hol.const 1
  }

theorem launches {h} (he : y.skin.enjoys h) (l) (hl : l ∈ Leaf.batch h) :
    y.Launches i.post l 1 :=
  p.unit r u (Leaf.mem_batch.mp hl).2.1 (by rw [(Leaf.mem_batch.mp hl).1]; exact he)

variable {h : Hue i.menu}
variable {x : K4} {σ : ρ → K} {σ' : ρ' → K}

/-! ## Price -/

theorem brace_price {a : Coord K} (ha : y.b.Lit l.hue a) :
    Price (-y.skin.cost) (y.brace l a) := by
  have emblem : Price (-y.skin.cost) (y.emblem l a) :=
    ((p.package r u).glint ..).price ha (by
      rw [p.roll]
      exact r.receipt.well.ink.vel _ _)
  have cut (x) : Price 0 (y.kit.cut x) := by
    rw [Yard.kit, p.skin]
    exact Price.smoothTransition _
  have tint : Price (0 + 0 + 0) (y.tint l.hue a) :=
    ((Price.smoothTransition _).mul (Price.smoothTransition _)).mul (cut _)
  simpa only [zero_add] using! tint.ofK.smul emblem

theorem off (go : y.Launches i.post l I) (hx : x ∉ y.patch l.hue) (θ σ) :
    y.seed i.post l I (θ, σ, x) = 0 :=
  by_contra fun hn => hx ((p.proper.planted go).support _ _ _ hn)

theorem price (go : y.Launches i.post l I) {q : ℝ}
    (ink : x ∈ y.patch l.hue → ∃ a, y.Witness l.hue x a ∧
      ∀ v, |v| ≤ 2 → Price q (I σ a.1 v))
    (θ) : Price (q - y.skin.cost) (y.seed i.post l I (θ, σ, x)) := by
  by_cases hx : x ∈ y.patch l.hue
  · obtain ⟨a, ⟨ha, rfl⟩, pi⟩ := ink hx
    have lit := (p.coast r u _).lit ha
    rw [(p.proper.planted go).lit _ _ _ lit, sub_eq_add_neg]
    exact (Yard.flag_price pi θ).smul (p.brace_price r u lit)
  · rw [p.off r u go hx]
    exact .zero

theorem struck (go : y.Launches i.post l 1) :
    y.Struck (0 - y.skin.cost) (y.seed i.post l 1) :=
  (p.proper.planted go).struck <| by
    rintro ⟨θ, σ, x⟩
    refine p.price r u go (fun hx => ?_) θ
    obtain ⟨a, ha⟩ := hx.2.2
    exact ⟨a, ha, fun _ _ => Price.one⟩

theorem bell (he : y.skin.enjoys h) :
    y.Struck i.postage (y.bell i.post i.parity h) := by
  refine (Yard.bell_struck p.proper.law (Price.mon _) fun l hl =>
    p.struck r u (p.launches r u he l hl)).mono ?_
  rw [p.skin]
  change 0.95 * (i.y.f * Spice.leaf i.menu) ≤ _ + (0 - i.y.f * (db i.menu * c 11.9))
  have d : db i.menu ≤ 1 := by eprice []
  eprice [i.y.pos, d]

theorem bell_off (he : y.skin.enjoys h) (hx : x ∉ y.patch h) (θ σ) :
    y.bell i.post i.parity h (θ, σ, x) = 0 := by
  refine Yard.bell_off fun l hl => ?_
  exact p.off r u (p.launches r u he l hl) (by rw [(Leaf.mem_batch.mp hl).1]; exact hx) ..

/-! ## Sliding -/

variable {α β t z t' z' : K}

section
omit u p

theorem drift_time (a b) : (i.drift a b).1 * i.ann.pocketUnit * i.ann.red = a := by
  rw [drift, div_mul_cancel₀ _ r.regular.pocketUnit_pos.ne',
    div_mul_cancel₀ _ r.regular.red_pos.ne']

theorem drift_ax (a b) : (i.drift a b).2 * i.ann.pocketUnit / 3 = b := by
  rw [drift, div_mul_cancel₀ _ r.regular.pocketUnit_pos.ne',
    mul_div_cancel_right₀ _ (by norm_num)]

theorem drift_cart (a b) :
    Roll.cartSlide i.ann (i.drift a b).1 (i.drift a b).2 = Iso.az a b := by
  rw [Roll.cartSlide, drift_time r, drift_ax r]
end

include p'

theorem same_roll : y'.b = y.b := p'.roll.trans p.roll.symm

theorem patch_az :
    (Iso.az α β).pos x ∈ y'.patch h ↔ x ∈ y.patch h := by
  have f := (r.suite.piece _ u).footprint
    (φ := ⟨.az α β, false⟩) ⟨_, _, rfl⟩ h x
  change ((Iso.az α β).pos x ∈ _ ↔ _) at f
  simp only [Yard.patch, Set.mem_ofPred, p.skin, p'.skin, f, r.suite.az_shutter]

variable {a a' : Coord K}

theorem seam
    (lit : y.b.Lit h a)
    (s : y.b.Surf i.ann h (i.drift α β).1 (i.drift α β).2 a a')
    (surf : a' = y.b.surf h (i.drift α β).1 (i.drift α β).2 a)
    (ret : i.Returns α β t z t' z')
    (w : y.wind σ = i.drift t z)
    (w' : y'.wind σ' = i.drift t' z') :
    y.b.Seam h (y'.packet h σ' a') (y.packet h σ a) := by
  have key : y.b.Key h (y.packet h σ a).1 := by
    change y.b.Key h ((y.b.spindle h).center a.1)
    rw [p.roll] at lit ⊢
    exact r.receipt.well.deck.key _ _ lit
  rw [Yard.packet_delta (t := (i.drift α β).1) (z := (i.drift α β).2)
    (σ := σ) (p.same_roll r u p') (by rw [surf]; rfl) s.center s.w, w, w']
  rw [p.roll] at key ⊢
  apply r.period _ _ _ _ _ _ key
  · rw [sub_mul, add_mul, sub_mul, add_mul, drift_time r, drift_time r, drift_time r]
    exact ret.1
  · rw [mul_comm _ i.h.mz, sub_mul, add_mul, sub_div, add_div,
      drift_ax r, drift_ax r, drift_ax r]
    exact ret.2

theorem brace_slide
    (lit : y.b.Lit l.hue a)
    (s : y.b.Surf i.ann l.hue (i.drift α β).1 (i.drift α β).2 a a') :
    let φ : Rotate.Map := ⟨.az α β, false⟩
    y'.brace l a' = φ.mat (y.brace l a) := by
  intro φ
  have roll := p.same_roll r u p'
  have kit : y'.kit = y.kit := by rw [Yard.kit, Yard.kit, p'.skin, p.skin]
  have pos := s.pos
  rw [drift_cart r] at pos
  have badge : y'.emblem l a' = φ.mat (y.emblem l a) := by
    rw [Yard.emblem, roll, kit]
    exact ((p.package r u).glint ..).slide ⟨_, _, rfl⟩ lit (s.lit lit) pos
  have cut (x) : y.kit.cut ((Iso.az α β).pos x) = y.kit.cut x := by
    rw [Yard.kit, p.skin]
    exact r.suite.az_cut ..
  have tint : y'.tint l.hue a' = y.tint l.hue a := by
    rw [Yard.tint, Yard.sprout, Yard.pop, roll, kit, pos, cut, s.shine, s.canvas]
    rfl
  rw [Yard.brace, Yard.brace, Rotate.Map.mat_smul, badge, tint, Rotate.Map.scalar_apply]
  rfl

theorem slide (go : y.Launches i.post l I) (go' : y'.Launches i.post l I')
    (ret : i.Returns α β t z t' z')
    (w : y.wind σ = i.drift t z) (w' : y'.wind σ' = i.drift t' z')
    (ink : x ∈ y.patch l.hue → ∃ a, y.Witness l.hue x a ∧
      ∀ v, |v| ≤ 2 → I' σ' (i.sent α β l.hue a.1) v = I σ a.1 v) :
    let φ : Rotate.Map := ⟨.az α β, false⟩
    ∀ θ, y'.seed i.post l I' (θ, σ', φ.iso.pos x) = φ.mat (y.seed i.post l I (θ, σ, x)) := by
  intro φ θ
  by_cases hx : x ∈ y.patch l.hue
  · obtain ⟨a, ⟨ha, rfl⟩, matchInk⟩ := ink hx
    let a' := y.b.surf l.hue (i.drift α β).1 (i.drift α β).2 a
    have c := p.coast r u l.hue
    have lit := c.lit ha
    have s := c.surf lit (i.drift α β).1 (i.drift α β).2
    have roll := p.same_roll r u p'
    have lit' : y'.b.Lit l.hue a' := by rw [roll]; exact s.lit lit
    have pos : (y'.b.chart l.hue).pos a' = φ.iso.pos ((y.b.chart l.hue).pos a) := by
      rw [roll, s.pos, drift_cart r]
    have flag : y'.flag i.post l I' θ σ' a' = y.flag i.post l I θ σ a := by
      apply Yard.flag_eq_of_seam roll (p.seam r u p' lit s rfl ret w w')
      rw [show a'.1 = i.sent α β l.hue a.1 by unfold a'; rw [p.roll]; rfl]
      exact matchInk
    rw [← pos, (p'.proper.planted go').lit _ _ _ lit', (p.proper.planted go).lit _ _ _ lit,
      Yard.pixel, Yard.pixel, flag, p.brace_slide r u p' lit s, Rotate.Map.mat_smul,
      Rotate.Map.scalar_apply]
    rfl
  · have hx' : φ.iso.pos x ∉ y'.patch l.hue := mt (p.patch_az r u p').mp hx
    rw [p.off r u go hx, p'.off r u go' hx', map_zero]

end Permit
include r u

/-! ## Static guarantees -/

theorem pile_price (t z h) (he : (i.skin e).enjoys h) (a) :
    Price i.postage (i.pile e t z h a) := by
  obtain ⟨y, p, w⟩ := backyard_exists r u t z
  rw [pile_apply _ _ _ p.skin w]
  exact (p.bell r u (by rwa [p.skin])).price _

theorem pile_support (t z h) (he : (i.skin e).enjoys h) (θ x) (on : i.pile e t z h (θ, x) ≠ 0) :
    x ∈ (i.skin e).shutter ∧ x ∈ (i.skin e).footprint h := by
  obtain ⟨y, p, w⟩ := backyard_exists r u t z
  rw [pile_apply _ _ _ p.skin w] at on
  rw [← p.skin]
  have hx : x ∈ y.patch h :=
    by_contra fun hn => on (p.bell_off r u (by rwa [p.skin]) hn θ _)
  exact hx.2

theorem pile_shift (h) (he : (i.skin e).enjoys h)
    {a b t z t' z'} (ret : i.Returns a b t z t' z') (star) :
    let φ : Rotate.Map := ⟨.az a b, star⟩
    ∀ θ x, i.pile e t' z' h (θ, φ.iso.pos x) = φ.mat (i.pile e t z h (θ, x)) := by
  intro φ θ x
  obtain ⟨y, p, w⟩ := backyard_exists r u t z
  obtain ⟨y', p', w'⟩ := backyard_exists r u t' z'
  rw [pile_apply _ _ _ p.skin w, pile_apply _ _ _ p'.skin w']
  refine Yard.bell_move _ (fun l hl => ?_) _
  refine p.slide r u p' (p.launches r u (by rwa [p.skin]) _ hl)
    (p'.launches r u (by rwa [p'.skin]) _ hl) ret w w' ?_ θ
  intro hx
  obtain ⟨r, hr⟩ := hx.2.2
  exact ⟨r, hr, fun _ _ => rfl⟩

/-! ## Migration

On the cold set, read at a lit pose (both cuts full).
-/

noncomputable def full (i : Issue) {ρ : Type} (y : Yard i.menu ρ) (l : Leaf i.menu)
    (θ : Mode i.menu K) (a : Coord K) : KM :=
  y.flag i.post l 1 θ 0 a •
    (((y.sprout l.hue a.1 * y.pop l.hue a : K) : KC) • y.emblem l a)

omit r u in
theorem same_full (roll : y.b = y'.b)
    (base : y.kit.unit = y'.kit.unit)
    (tiny : y.kit.tiny = y'.kit.tiny)
    (wind : y.wind 0 = y'.wind 0)
    (l θ a) :
    full i y l θ a = full i y' l θ a := by
  unfold full Yard.flag Yard.gust Yard.psi Yard.packet Yard.displacement
    Yard.sprout Yard.pop Yard.emblem Kit.badge Kit.token
  rw [roll, base, tiny, wind]
  have b : y.kit.b = y'.kit.b := roll
  rw [b]
  rfl

noncomputable def signal (i : Issue) (t z : K) :=
  full i (depart i.base (i.drift t z))

theorem Permit.signal_eq (p : i.Permit e y) {t z}
    (go : y.Launches i.post l 1) (w : y.wind 0 = i.drift t z)
    {x} (hx : x ∈ i.cold) {a} (lit : i.roll.Lit l.hue a)
    (pos : (i.roll.chart l.hue).pos a = x) (θ) :
    y.seed i.post l 1 (θ, 0, x) = signal i t z l θ a := by
  have cut : y.kit.cut x = 1 := by
    rw [Yard.kit, p.skin]
    exact i.cold_cut e x hx
  rw [← p.roll] at lit pos
  rw [← pos, (p.proper.planted go).lit _ _ _ lit, Yard.pixel, Yard.brace, Yard.tint,
    pos, cut, mul_one]
  have base : y.kit.unit = i.ann.pocketUnit := by rw [Yard.kit, p.skin]; rfl
  have tiny : y.kit.tiny = mon (i.y.f * 100) := by rw [Yard.kit, p.skin]; rfl
  exact same_full (y' := depart _ _) p.roll base tiny w ..

variable {x : K4} {h : Hue i.menu}

theorem cold_pile (t z θ) (he : (i.skin e).enjoys h) (hx : x ∈ i.cold)
    {a} (lit : i.roll.Lit h a)
    (pos : (i.roll.chart h).pos a = x) :
    i.pile e t z h (θ, x) = ∑ l ∈ Leaf.batch h,
      let b := signal i t z l θ a
      (i.parity : KC) • (b + b.map conj) := by
  obtain ⟨y, p, w⟩ := backyard_exists r u t z
  rw [pile_apply _ _ _ p.skin w, Yard.bell_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  have go := p.launches r u (by rwa [p.skin]) l hl
  rw [← (Leaf.mem_batch.mp hl).1] at lit pos
  rw [p.signal_eq r u go w hx lit pos θ]

/-- Common footprint. -/
def window (i : Issue) (h : Hue i.menu) : Set K4 :=
  {x | ∃ a, Attached (i.roll.wing h) a ∧ (i.roll.chart h).pos a = x}

theorem off_pile (t z θ) (he : (i.skin e).enjoys h) (hx : x ∉ window i h) :
    i.pile e t z h (θ, x) = 0 :=
  by_contra fun hn => hx (pile_support r u t z h he θ x hn).2

theorem cold_equal (t z θ) (hb : h.band = 0) (hx : x ∈ i.cold) :
    i.pile e t z h (θ, x) = i.pile none t z h (θ, x) := by
  have d : i.Usage none := trivial
  by_cases hf : x ∈ window i h
  · obtain ⟨a, ha, pos⟩ := hf
    have lit := (r.ready.coast h).lit ha
    rw [cold_pile r u t z θ (.inr hb) hx lit pos, cold_pile r d t z θ (.inr hb) hx lit pos]
  · rw [off_pile r u t z θ (.inr hb) hf, off_pile r d t z θ (.inr hb) hf]

theorem migration {d} (de : e = some d) (t z θ x) (hx : x ∈ i.cold) :
    i.parade d t z (θ, x) = ∑ j, i.seat t z j (θ, x) := by
  subst e
  rw [parade, Finset.sum_apply, ← toLex.sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single 0]
  · exact Finset.sum_congr rfl fun j _ =>
      cold_equal r u (h := toLex (0, j)) t z θ rfl hx
  · intro b hb
    refine Finset.sum_eq_zero fun j _ => ?_
    apply off_pile r u t z θ (.inl rfl)
    rintro ⟨a, ha, pos⟩
    have lit := (r.ready.coast (toLex (b, j))).lit ha
    exact hb (r.suite.cold_lamp _ x hx ⟨a, Stave.Bright.pos lit, pos⟩)

theorem warranty : i.Warranty e where
  length := r.suite.length
  unit p := p.unit r u
  witness _ := fun hx => hx.2.2
  price p := fun go => fun ink => p.price r u go ink
  slide p p' := fun go go' => fun ret => fun w w' => fun ink =>
    p.slide r u p' go go' ret w w' ink
  bell p _ := p.bell r u
  pile_price := pile_price r u
  pile_support := pile_support r u
  pile_shift := pile_shift r u
  cold := migration r u

end Issue

public theorem makeMarker : Marker where
  warranty := fun r u => Issue.warranty r u

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeMarker

end

/-!
## Guest proofs at the packet level

We have a warranty for the seeds. For the guest's tools,
the vacuum operators and optical device have corresponding
recipes for motion and rendering; we can use these at the base
(long) setting.
-/

noncomputable section

open DSL D.Geo DSL.Geo
open Ultra ZoomCalc Mic Lyre Head Rotate

variable [Request] [Design] [Forecast] [E.Size] [Flute]

section
variable [Marker] [Office] [Entry] [Shell] [Iris]
variable [Maker] [Company]
variable [IntegrationTheory]
variable [Axis.Theory] [ClockTheory] [Geo.Camera] [Pen.Press] [Heads] [ArcTheory]

public theorem makeMigration : Migration where
  seed {_} {i} hi a b star t z t' z' h h' := by
    rw [Entry.single]
    intro j θ θ' hθ x _
    cases mirror_false.mp hθ
    exact (hi.warranty (e := none) trivial).pile_shift (i.east j) (.inr rfl)
      ⟨h, h'⟩ star θ x
  pilot {_} {i} hi a b star U Y c Ω Ω' := by
    intro φ _ wu hy hy' hc
    rw [Entry.pilot]
    have az : Axial φ := ⟨_, _, rfl⟩
    have pkg := hi.suite.piece none trivial
    constructor
    · have mot : i.base.Motion φ U :=
        { axial := az
          holds := i.holds (fun _ _ h hx => wu _ _ hx h)
          cut := fun _ _ => hi.suite.az_cut ..
          apron := fun _ _ _ => Iff.rfl }
      have same := pkg.same mot
      have ok := pkg.issued.calibrated
      have z := OpsMatch.of_horn ok ok same.C same.T
      exact ⟨z.C, z.T⟩
    · -- Here we don't even need the closed-region hypothesis.
      have rot := Glocal.rotation (s := i.base) (t := i.base) rfl φ Set.univ
      have legal := Glocal.legal hi rfl rfl pkg.issued (fun _ hx => hx.1)
        (fun h _ _ => pkg.pad h)
      have ready := Iris.ready hi
      refine rot.deviceMatch legal legal ready az hy hy' (fun _ _ => Set.mem_univ _) ?_
      intro z hz
      exact hc.elim Or.inl (fun h => ready.dilation h.2.1 (h.2.2 z hz))

end

/-! ## Rendering -/

open scoped ComplexConjugate

namespace Lens

section
variable (m : Menu) (h : Hall ℝ) (y : Almanac ℝ)

def scale : ℝ := feeR m y (db m * c 11.9)

def drift (t z : ℝ) : ℝ × ℝ :=
  (t / h.ann.red / h.ann.pocketUnit, z * 3 / h.ann.pocketUnit)

/-- Real seed packet, long band. -/
def bell (t z : ℝ) (j : Seat) : MPR (Fin (dim m)) :=
  fun u => ∑ l ∈ Leaf.batch (m := m) (toLex (0, j)),
    let X := (kitR m h y).seedR (scale m y) (drift h t z) ⟨cottonR m y⟩ l 1 u
    (feeR m y (Spice.leaf m) : ℂ) • (X + X.map conj)

public def film (t z : ℝ) : Crown.SingleR (dim m) seats where
  pipe := {
    ops := ((kitR m h y).harpR (scale m y)).ops (scale m y)
    device := GdeviceR m h y (scale m y)
  }
  seed := bell m h y t z
end

section
variable [Zoom] {i : Issue} (hi : i.Credible)
variable {t z : K} {tr zr : Hy ℝ}

include hi

omit [E.Size] in
theorem scale_ok : RenderCost.Scale (scale i.menu i.y₀) i.base.cost := by
  have pos : 0 < i.base.cost := by
    change 0 < i.y.f * (db i.menu * c 11.9)
    eprice [i.y.pos]
  exact ⟨_, pos, le_rfl, _, ExactPrice.mon _, hi.ready.read_fee _⟩

variable [Shell]

theorem reads_drift (ht : Reads t tr) (hz : Reads z zr) :
    Reads (i.drift t z) (drift i.h₀ tr zr) := by
  have u := hi.suite.render.unit
  have a := hi.regular.pocketUnit_pos.ne'
  exact ((ht.div hi.link.red hi.regular.red_pos.ne').div u a).pair
    ((hz.mul (Reads.ofNat 3)).div u a)

variable [TransferTheory] [FilterTheory]

theorem project :
    i.base.kit.Project (kitR i.menu i.h₀ i.y₀) (scale i.menu i.y₀) :=
  hi.suite.render.project (hi.suite.piece none trivial).focus (scale_ok hi)

theorem model_bell (ht : Reads t tr) (hz : Reads z zr) (j : Seat) :
    Models (i.seat t z j) (bell i.menu i.h₀ i.y₀ tr zr j) := by
  intro x _ _ hx
  rw [Issue.seat, Issue.pile, Yard.bell_apply]
  unfold bell
  refine Reads.sum fun l _ => ?_
  let y := Issue.depart i.base (i.drift t z)
  have g : Models (Function.uncurry ((1 : Ink Unit) 0))
      (Function.uncurry (1 : Launch ℝ → ℝ → ℂ)) :=
    fun _ _ _ _ => Reads.one
  have h := Yard.model_seed (y := y) (σ := 0)
    (project hi) hi.suite.render_post (reads_drift hi ht hz) g l trivial hx
  exact (hi.ready.read_fee (Spice.leaf i.menu)).ofK.smul
    (h.add (fun a b => (h a b).conj))
end

end Lens

@[expose, instance_reducible] public def makeMirror : Mirror :=
  ⟨Lens.film⟩

section
variable [Office] [Entry] [Iris] [Shell]
variable [Geo.Camera] [Pen.Press] [Heads] [Avg.ReadTheory]
variable [TransferTheory] [FilterTheory] [Axis.RenderTheory]

attribute [local instance] makeMirror

public theorem makeDisplay : Display where
  shows {_} {i} {_ _ _ _} hi ht hz := by
    constructor
    · intro Ω
      rw [Entry.pilot]
      have pkg := hi.suite.piece none trivial
      have sc := Lens.scale_ok hi
      have h := (Lens.project hi).harp.runs_cal sc pkg.price pkg.issued.calibrated
      have z := Glocal.runs hi (b := i.base) rfl sc pkg.price Ω
      exact ⟨⟨h.C, h.T⟩, z⟩
    · intro j
      rw [Entry.single]
      exact Lens.model_bell hi ht hz j

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.makeMigration
  SmoothBranching.ADS.Ext.D.G.makeMirror SmoothBranching.ADS.Ext.D.G.makeDisplay

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
