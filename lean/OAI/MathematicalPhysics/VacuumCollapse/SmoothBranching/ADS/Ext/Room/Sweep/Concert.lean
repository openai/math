module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSweepPlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.RoomMuffle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Brief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Panel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.MarshalCoupon
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Sweeping each year

Sweep schedules for renewal, pinned down for three runs. See ADS
`rattach` (renewal by overlap).

* Single year, to check an incoming test.
* Two years together; these are the sweeps actually used for evolving.
* Again single, to provide the outgoing test.

We include real formulas giving meaning to the test. Further, for
wave and Hamiltonian use, we give comparisons of operators themselves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc EE.Spot Radial Crew
open Raw (PriceOn)
open Zones hiding Loc radius ray

/-! ## Muffling zone masks -/

section
variable [Request] [Design]

/-- Muffle a zone mask, here with no spectator dependence. -/
def soot (X : ℝ) (v : Loc ℝ → ℝ) (a b : ℝ) (x : Loc ℝ) : ℝ :=
  let m := (a + b) / 2
  muffle ((X ^ c 99.94)⁻¹)
    (fun z => Real.smoothTransition ((a - v z.2) / (a - m))) (0, x)

/-- Small parameter in printing a sweep. -/
def tinySize (X : ℝ) := (X ^ c 100)⁻¹

variable [Zoom]

def veil (v : Pin → K) (a b : ℝ) (x : Pin) : K :=
  K.smoothTransition ((K.real a - v x) / K.real (a - (a + b) / 2))

/-- Muffle a zone mask (including spectator). -/
def sootK (X : K) (v : Pin → K) (a b : ℝ) : Pin → K :=
  muffleK ((X ^ c 99.94)⁻¹) (veil v a b)

variable [Muffle.Theory]

theorem soot_model {X : K} {v : Pin → K} {a b : ℝ} (hX : 0 < X) (h : b < a)
    {Xr : Hy ℝ} {vr : Hy (Loc ℝ → ℝ)}
    (hXr : Reads X Xr) (hvr : Models v (fun z => vr z.2)) :
    Models (slice (sootK X v a b) 0) (soot Xr vr a b) := by
  have hn : K.real (a - (a + b) / 2) ≠ 0 :=
    (map_ne_zero K.real).mpr (by linarith)
  intro x hx xr ht
  have hm : Models (veil v a b) (fun z =>
      Real.smoothTransition ((a - vr z.2) / (a - (a + b) / 2))) :=
    fun _ hz _ hr => (((Reads.real a).sub (hvr hz hr)).div (.real _) hn).smoothTransition
  exact Muffle.models (inv_pos.mpr (pow_pos hX (c 99.94)))
    ((hXr.pow _).inv (pow_pos hX _).ne')
    hm
    (Set.mem_univ _) (.pair Reads.zero ht)

omit [Muffle.Theory] in
theorem read_tinySize [Forecast] {y : Year} {X : K} (hp : 0 < X) (hw : ExactPrice (-y.x) X)
    {r : Hy ℝ} (h : Reads X r) :
    ∃ k : K, Reads k (tinySize r) ∧ 0 < k ∧ High y.sweepWidth k :=
  ⟨_, (h.pow _).inv (pow_pos hp _).ne', inv_pos.mpr (pow_pos hp _),
    (hw.pow _).inv.price.high (by eprice [y.pos])⟩

variable [GenericAPI.SizeTheory]
variable [Forecast]

theorem sootK_masked {X : K} {v : Pin → K} {y : Year} {F : Face} {group : Set Turn}
    (hX : 0 < X) (hP : ExactPrice (-y.x) X)
    (hw : F.width = y.sweepWidth)
    (hl : Lifts v)
    (hz : ∀ a x, x ∈ F.zone a ↔ capped (v x) a)
    (hs : ∀ a ∈ levels, ∀ x ∈ F.zone a, disc (y.x * c 99.92) x ⊆ F.zone a)
    (hi : ∀ h ∈ group, ∀ x, v (h.act x) = v x)
    (ha : ∀ h ∈ group, ∀ x z, h.act (x + z) = h.act x + z) :
    Part.Masked ⟨F, sootK X v⟩ group := by
  intro a A b B lt
  have h : 0 < K.real (a - (a + b) / 2) :=
    (map_zero K.real).symm.trans_lt (K.real_strictMono (by linarith only [lt]))
  have hv : Lifts (veil v a b) :=
    (((LiftsOn.const _).sub hl).div (.const _) (fun _ _ => h.ne')).smoothTransition
  let r := (X ^ c 99.94)⁻¹
  have p : 0 < r := inv_pos.mpr (pow_pos hX _)
  have l := Muffle.laws p hv
  have w : ExactPrice F.width r := by
    have g := (hP.pow (c 99.94)).inv
    rw [mul_neg, neg_neg, mul_comm] at g
    exact hw.symm ▸ g
  have localize {x y' : Pin} (le : Cart.size (y' - x) ≤ r) : High (y.x * c 99.92) (y' - x) :=
    (Cart.price_size.mp (w.price.of_le (Cart.size_nonneg _) le)).high (by
      rw [hw]; eprice [y.pos])
  refine ⟨⟨l.regular w.low, fun x => Price.one.of_le (l.range x).1 (l.range x).2, ?_, ?_⟩, ?_⟩
  · intro x hx
    by_contra nh
    apply hx (l.constant (Set.left_mem_Icc.mpr zero_le_one) ?_)
    intro z le
    apply K.smoothTransition.zero_of_nonpos
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt ?_)) h.le
    intro hl'
    have hz' := (hz a z).mpr fun t g => (hl'.trans (K.real_strictMono g)).le
    exact nh (hs a A z hz' (localize le).sub_symm)
  · intro x hx
    apply l.constant (Set.right_mem_Icc.mpr zero_le_one)
    intro z le
    have c := (hz b z).mp (hs b B x hx (localize le))
    apply K.smoothTransition.one_of_one_le
    rw [le_div_iff₀ h, one_mul, map_sub]
    exact sub_le_sub_left (c _ (by linarith only [lt])) _
  · intro g hg x
    apply l.shift hv
    intro u _
    rw [← ha g hg]
    unfold veil
    rw [hi g hg]

end

/-! ## Shifts -/

section
variable [Zoom]

def shift (u t : K) : Turn where
  O := 1
  orth := by simp
  preserve := by simp
  time _ := t
  spectator v := v + u

theorem shift_act (u t : K) (x : Pin) :
    (shift u t).act x = (x.1 + u, AxK.shiftT t x.2) := by
  simp only [Turn.act, shift, Matrix.one_mulVec]
  congr 1
  ext i
  cases i using Fin.cases
  · simp only [Pi.add_apply, Pi.single_eq_same]
    rfl
  · simp only [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero _), add_zero]
    rfl

def cadence (τ : K → K → Prop) : Set Turn :=
  {g | ∃ u t, τ u t ∧ g = shift u t}

variable {τ : K → K → Prop}

theorem cadence_shifts : shifts (cadence τ) := by
  rintro _ ⟨u, t, _, rfl⟩; rfl

theorem cadence_add {g : Turn} (h : g ∈ cadence τ) (x z : Pin) :
    g.act (x + z) = g.act x + z := by
  obtain ⟨u, t, _, rfl⟩ := h
  rw [Turn.act, Turn.act]
  exact Prod.ext (add_right_comm ..)
    (by simp only [Prod.snd_add, shift, Matrix.one_mulVec]; exact add_right_comm ..)

theorem cadence_invariant {g : Sheet} :
    invariant (cadence τ) g ↔
      ∀ u t, τ u t → ∀ v x, g (v + u, AxK.shiftT t x) = g (v, x) := by
  constructor
  · intro h u t p v x
    have a := h (shift u t) ⟨u, t, p, rfl⟩ (v, x)
    rw [shift_act] at a
    simpa only [shift, Matrix.transpose_one, one_mul, mul_one] using a
  rintro h _ ⟨u, t, p, rfl⟩ ⟨v, x⟩
  rw [shift_act, h u t p]
  simp only [shift, Matrix.transpose_one, one_mul, mul_one]

end

/-! ## Real procedure -/

open Silo Relay Station Harbor

section
variable [Request] [Design] [Forecast] [Block]
variable [Bell] [Aperture] [Vista] [AlmanacTables] [Loom] [Facia]

def setup (p : Stage.Input) (l : Ledger ℝ) (j : Panel) : Preset where
  stencil := (Facia.facetsRaw (imprint p) l j).toStencil
  muffle := soot p.almanac.X (j.read (Loom.atlasRaw (imprint p) l))

variable [Brief] [Backdrop] [DawnStock] [Ell.Respond] [Morn] [Shed]
variable [Pen.Press] [Pen.Chief] [Marshal.Display]

def openDay (p : Stage.Input) (t s : Bus) : Act where
  menu := p.almanac.page
  spin := p.ground.a
  small := tinySize p.almanac.X
  sun := p.sun
  tank := p.twinMist s
  a := setup p (Brief.hiLedger p t s) .wide
  b := setup p (Brief.hiLedger p t s) .upper
  c := setup p (Brief.loLedger p t s) .lower
  A := (Brief.reel p t s .wide).seat
  B := (Brief.reel p t s .high).seat
  C' := (Brief.reel p t s .sharp).seat

@[instance_reducible] def makeBroadside : Broadside :=
  ⟨openDay⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Sweep.makeBroadside

end

/-! ## The schedules -/

open Ext.Stage Radial.Stage Stage.Scenario
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Loom] [Facia] [Grain]
variable [Press] [T.Disk.Engine] [D.Geo.Widget] [Inset] [Pen.Press] [Pen.Chief]

section
variable [Zoom]

def castPart (P : Panel) (dw : ℝ) (μ : K) (windy : Bool) (y z : Brochure) : Part where
  face := P.face Grain.p dw μ windy y z
  muffle := sootK y.slip.X (P.value y)

def concert (p : Packet) (dw : ℝ) (μ spin : K) (τ : K → K → Prop) (tank : Cloth K) :
    Schedule where
  y := p.y.year
  ahead := p.z.year
  pair := p.pair
  lam := p.lam
  spin := spin
  sun := Function.uncurry p.sun
  tank x := tank x.2
  target := {x | p.hall.floor x.2 ≤ 0.2}
  hi := cadence τ
  lo := cadence fun _ _ => True
  a := castPart .wide dw μ p.pair p.now.hi p.next.hi
  b := castPart .upper dw μ p.pair p.now.hi p.next.hi
  c := castPart .lower dw μ p.pair p.now.lo p.next.lo
  A := (p.docket .wide).office 0
  B := (p.docket .high).office 0
  L := (p.docket .slate).office 0
  C := (p.docket .low).office 0
  C' := (p.docket .sharp).office 0

/-! ## Extra coupon statements -/

/-- Comparisons within one run. -/
structure Playbook (p : Packet) (w : Schedule) : Prop where
  coldA (v g) : (p.docket .wide).Trusted g →
    Marshal.Light (atSlice (w.a.face.cold 10 0.8) v) w.y.crewCut
      ((p.docket .wide).ticket 0 v g)
  coldB (v) : ∀ a ∈ levels, ∀ t ∈ thresholds,
    (p.docket .high).Bridges (p.docket .wide) 0 0 v v
      (atSlice (w.b.face.cold a t) v) w.y.crewCut
  coldC (v) : ∀ a ∈ levels, ∀ t ∈ thresholds,
    (p.docket .low).Bridges (p.docket .slate) 0 0 v v
      (atSlice (w.c.face.cold a t) v) w.y.crewCut
  sharpC (v) :
    (p.docket .low).Bridges (p.docket .sharp) 0 0 v v
      (atSlice (w.c.face.pocket 10) v) w.y.crewCut

/-- Comparisons between runs. -/
structure Passbook (s r : Packet) (w : Schedule) (v : K) : Prop where
  A : (s.docket .wide).Bridges (r.docket .wide) 0 0 v v
    (atSlice (w.a.face.zone 8.8) v) (20 * w.y.farPay)
  B : (s.docket .high).Bridges (r.docket .high) 0 0 v v
    (atSlice (w.b.face.zone 8.5) v) (20 * w.y.farPay)
  C : (s.docket .low).Bridges (r.docket .low) 0 0 v v
    (atSlice (w.c.face.zone 8.5) v) (20 * w.y.farPay)

end

/-! ## Three uses -/

variable [Bell] [Aperture] [Vista] [T.Glide.Early] [AlmanacTables] [RSky.Lamp]
variable [Morn] [Shed] [Backdrop] [DawnStock] [Ell.KRespond] [Script] [Cast]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

def run (p : Packet) :=
  concert p Calendar.dw scenario.slow ground.a
    (fun u t => scenario.Time (if p.y.age = 0 then u / scenario.slow + t else t))

/-- Incoming. -/
def solo [NomNow] :=
  run singlePacket twinMist

/-- With both years, with the new stationary twin. -/
def pair [NomNow] [NomNext] [NewStock] :=
  run doublePacket newMist

/-- Outgoing, with second-year ledgers and Sun frozen. -/
def encore [NomNext] [NewStock] :=
  run tomorrowPacket newMist

end

/-! ## Contracts -/

class Round [NomNow] [Broadside] : Prop where
  good [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) : solo.Good
  play [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    Playbook singlePacket solo
  duel [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main)
      (hy : (Calendar.slip 0).age = 0) :
    Duel solo.a.face solo.b.face solo.y
  prints [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main)
      (hy : (Calendar.slip 0).age ≠ 0) :
    solo.Prints 0 (Broadside.score point Cast.token Hand.old)

class Trip [NomNow] [NomNext] [NewStock] : Prop where
  good [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) : pair.Good
  play [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    Playbook doublePacket pair
  meets [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) (v : K) :
    solo.Meets pair v
  pass [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) (v : K) :
    Passbook singlePacket doublePacket pair v

class Follow [NomNow] [NomNext] [NewStock] : Prop where
  good [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) : encore.Good
  play [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    Playbook tomorrowPacket encore
  meets [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    pair.Meets encore 0
  pass [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    Passbook doublePacket tomorrowPacket encore 0

class Export [NomNext] [NewStock] [Written] [Broadside] : Prop where
  prints [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    encore.Prints 0 (Broadside.score point.next Hand.incoming Written.new)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep
