module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Facts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Palace.Hallway

/-!
# Solver claims along a row

Here we work at either exposure (upper or lower). Select an
exposure in the schedule, its solver data and results. For either,
there is a comparison available sufficiently far into the exposure
(the cold side); a second offer placed in the cold has high agreement
with the primary offer of the solver. There is also a comparison at
startup to a prescribed goal.

See ADS, "Renewal of compact equations".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Schedule

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
section
open ZoomCalc Zones Crew Radial EE.Spot Raw
variable [Request] [Design] [Forecast] [Zoom]

section
variable (w : Schedule) (i : Bool)

/-- Index by exposure. -/
def face : Face := bif i then w.b.face else w.c.face

def desk : Agency := bif i then w.B else w.C
def seed : Sheet := bif i then w.sun else w.tank
def hours : Set Turn := bif i then w.hi else w.lo

/-- Who to compare with when the exposure is cold. -/
def reserve : Agency := bif i then w.A else w.L

/-- The main zone. -/
def scope (v : K) := atSlice ((w.face i).zone 8.5) v

/-- Cold at a particular exposure. -/
def fridge (v : K) := atSlice ((w.face i).cold 8.5 0.2) v

/-- Doubly cold when upper (for comparison at startup). -/
def chill : Set Pin := bif i then duo w.a.face w.b.face else w.c.face.cold 8.5 0.2

variable [Block]

/-- Solver and reserve beds. -/
def primary : Sheet := bif i then w.upper else w.lower
def outerBed : Sheet := bif i then w.wide else w.tank

end

variable [Block] {w : Schedule}

theorem Good.exposure (h : w.Good) (i) :
    Qualified (w.face i) w.y w.target (w.hours i) := by
  cases i
  · exact h.geoC
  · exact h.geoB

theorem Good.regent (h : w.Good) (i) :
    w.Based (w.desk i) (w.seed i) := by
  cases i
  · exact h.C
  · exact h.B.toBased

theorem Good.privy (h : w.Good) (i) :
    w.Based (w.reserve i) (w.seed i) := by
  cases i
  · exact h.L
  · exact h.A.toBased

theorem Results.solved (h : w.Results) (i) :
    w.Output (w.face i) (w.hours i) (w.desk i) 8.5 (20 * w.credit)
      (w.seed i) (w.primary i) := by
  cases i
  · exact h.lower
  · exact h.upper

theorem Results.cold (h : w.Results) (i) (v) :
    Set.EqOn (slice (w.primary i) v) (slice (w.outerBed i) v) (w.fridge i v) := by
  intro x hx
  have hx' : (v,x) ∈ (w.face i).cold 8.5 0.5 :=
    ⟨hx.1,fun a ha => hx.2 _ ((show (0.2 : ℝ) < 0.5 from by norm_num).trans ha)⟩
  cases i
  · exact h.staysC hx'
  · exact h.staysB hx'

structure Stock (w : Schedule) (group : Set Turn) (desk : Agency) (g : Sheet) : Prop where
  stands : desk.Standing g
  width : UniformZ w.y.sweepWidth g
  invariant : invariant group g

theorem Results.officer (h : w.Results) (i) :
    w.Stock (w.hours i) (w.desk i) (w.primary i) :=
  ⟨(h.solved i).stands,(h.solved i).width,(h.solved i).invariant⟩

theorem Results.stocks (h : w.Results) (hw : w.Good) (i) :
    w.Stock (w.hours i) (w.reserve i) (w.outerBed i) := by
  cases i
  · exact ⟨hw.L.stands_base hw.tank,hw.tank.width,hw.tank.invariant⟩
  · exact ⟨h.wide.stands,h.wide.width,h.wide.invariant⟩

theorem Agrees.scope_price {r : Schedule} {v : K} (h : w.Agrees r v) (i) :
    PriceOn (r.scope i v) (12 * r.y.farPay)
      (slice (w.primary i) v - slice (r.primary i) v) := by
  cases i
  · exact h.lower
  · exact h.upper

/-! ## Startup targets -/

/-- Inputs for comparison to a pre-existing exposure. -/
structure Bid (w : Schedule) (i : Bool) (v : K) (g : MetricSlice K) : Prop where
  width : UniformZ w.y.sweepWidth g
  wholesome : ∀ x, Wholesome 1e-7 (g x)
  probe : ∀ b ∈ fixed ((w.face i).baseProbes 8.5) v, Arc (g ∘ b)
  gentle : Gentle (w.face i) 8.5 v g
  close : PriceOn (atSlice (w.chill i) v) (20 * w.y.farPay) (g - slice (w.seed i) v)
  gauge : PriceOn (atSlice ((w.face i).pocket 8.5) v) (20 * w.y.farPay)
    (dv (DeT.w g (slice w.bg v) - DeT.w (slice (w.seed i) v) (slice w.bg v)))

/-- Comparison using a load. If the new solve can use a different
load, clearance of its chamber is also needed for these estimates. -/
structure Analysis (w : Schedule) (i : Bool) (v : K) (g load : MetricSlice K) : Prop where
  pay : PriceOn (atSlice ((w.face i).pocket 8.5) v) (12 * w.y.farPay) (ein w.lam g + load)
  gain : ∃ win > 0, ∀ q,
    PriceOn (w.scope i v) q (g - slice (w.primary i) v) →
      PriceOn (w.scope i v) (min (12*w.y.farPay) (q+win))
        (load - slice ((w.desk i).load (w.primary i)) v)

variable {i : Bool} {v : K} {g load : MetricSlice K}

theorem Bid.lead (b : w.Bid i v g) (a : w.Analysis i v g load)
    (hw : w.Good) (solo : w.pair = false) (r : w.Results) :
    Lead w.y (w.face i) (w.seed i) (w.primary i) w.bg w.lam (w.chill i) v g := by
  obtain ⟨c,pos,gain⟩ := a.gain
  refine ⟨b.width,b.wholesome,b.probe,b.gentle,b.close,b.gauge,c,pos,?_⟩
  intro q hp x hx
  have target := (hw.exposure i).pocket
    (pocket_mono (hw.exposure i).toOK (a:=8.5) (by norm_num [levels]) (by norm_num [levels])
      (by norm_num) hx)
  have solved := (r.solved i).residual (v,x) ⟨hx.1,target⟩
  have cr : 12*w.y.farPay ≤ 20*w.credit := by
    simpa only [credit,solo,Bool.cond_false] using
      mul_le_mul_of_nonneg_right (show (12:ℝ) ≤ 20 by norm_num) (fees w.y).pay_pos.le
  have h := (((a.pay x hx).sub (solved.mono cr)).mono (min_le_left ..)).sub (gain q hp x hx.1)
  change Price _ (_ + load x - _ - (load x - (_ - ein (w.desk i).lam (slice (w.primary i) v) x))) at h
  rw [(hw.regent i).lam] at h
  convert h using 1
  rw [Pi.sub_apply]
  abel

theorem Bid.price [Theory] (b : w.Bid i v g) (a : w.Analysis i v g load)
    (hw : w.Good) (solo : w.pair = false) (duel : Duel w.a.face w.b.face w.y) :
    PriceOn (w.scope i v) (12*w.y.farPay) (g - slice (w.primary i) v) := by
  have h := b.lead a hw solo (results hw)
  cases i
  · exact lead_lower hw h
  · exact lead_upper hw duel h

theorem Results.wage [AxK.Theory] (r : w.Results) {h : Hall K} {y : Slip} (hm : h.mz = 1)
    (X : y.X = mon (-y.x)) (V : MetricSlice K)
    (fake : ∀ v x, 5 - y.X⁻¹ ≤ Hall.radius x → w.seed i (v,x) = V x)
    (cad : ∀ f : Sheet, invariant (w.hours i) f →
      ∀ s t, Round y.time.inherited y.time.slow s t →
        ∀ v x, f (v+s,AxK.shiftT t x) = f (v,x)) :
    Wash.Wage w.y.sweepWidth h y V (slice (w.primary i)) where
  width := (r.solved i).width
  symm v x := (r.solved i).symm (v,x)
  time hs := cad _ (r.solved i).invariant _ _ hs
  axial θ u x := Wash.axial_trivial hm _ _ θ
  fake v x hx := by
    refine ((r.solved i).fake (x := (v,x)) ?_).trans (fake _ _ hx)
    change 0.38 ≤ |Hall.radius x - 3|
    exact le_trans (by linarith only [hx,Palace.tiny y X]) (le_abs_self _)

end

open ZoomCalc Zones Crew Radial EE.Spot Raw
open Lantern Plate
variable [Zoom] [Request] [Design] [Forecast] [Block]

/-- Standard and cold reading devices. -/
structure Lamps where
  ordinary : Roll
  special : Roll

/-- Regular reading. -/
def single (w : Schedule) (i : Bool) (l : Lamps) (v : K) : Fare.Offer K :=
  (l.ordinary v).offer (slice (w.primary i) v)

/-- Allowing cold reading as well. -/
def use (w : Schedule) (h : Hall K) (i : Bool) (l : Lamps) (v : K) : Fare.Offer K :=
  ⟨slice (w.primary i) v,shine h i l.ordinary l.special v⟩

/-- Pairing cold and regular. -/
def CanUse (w : Schedule) (h : Hall K) (i : Bool) (l : Lamps) (v : K) : Prop :=
  Fare.Close (12*w.credit) (w.scope i v) (w.use h i l v) (w.single i l v)

/-- Reading at one exposure compared to another (at the
same horizontal position; no implicits such as a change of width or
frequency scaling). -/
def Aligned (s r : Schedule) (i : Bool) (l k : Lamps) (v : K) : Prop :=
  Fare.Close (12*r.y.farPay) (r.scope i v) (s.single i l v) (r.single i k v)

variable {w s : Schedule} {h : Hall K} {i : Bool} {l k : Lamps} {v : K}

theorem Aligned.carry (a : s.Aligned w i l k v) (u : w.CanUse h i k v) (hw : w.Good) :
    Fare.Close (12*w.y.farPay) (w.scope i v) (w.use h i k v) (s.single i l v) :=
  (u.mono (by gcongr;exact hw.budget.solo) Set.Subset.rfl).trans a.symm

omit [Block] in
theorem Meets.scope (meet : s.Meets w v) (i) :
    w.scope i v ⊆ s.scope i v := by
  cases i
  · exact meet.c.zone
  · exact meet.b.zone

theorem Aligned.advance (a : s.Aligned w i l k v) (u : s.CanUse h i l v) (hs : s.Good)
    (meet : s.Meets w v) :
    Fare.Close (12*w.y.farPay) (w.scope i v) (s.use h i l v) (w.single i k v) :=
  (u.mono (by gcongr; exact (meet.width_pay hs).2) (meet.scope i)).trans a

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]

theorem use_pair {b : ℝ}
    (hs : 0 < h.s) (m : Shutter.Grey b (Lantern.mask h i))
    (fits : ∀ x ∈ w.scope i v, strip h i x → x ∈ w.fridge i v)
    (officer : Lantern.Good (l.ordinary v)) (guard : Lantern.Good (l.special v))
    (near : ∀ x ∈ w.fridge i v, Near (12*w.credit) (l.ordinary v) (l.special v) x) :
    w.CanUse h i l v :=
  shine_close hs m _ (fun _ bz us hz => (near _ (fits _ us hz)).lamp officer guard bz)

theorem Agrees.align (a : s.Agrees w v) (src : Lantern.Good (l.ordinary v))
    (dst : Lantern.Good (k.ordinary v))
    (near : ∀ x ∈ w.scope i v, Near (12*w.y.farPay) (l.ordinary v) (k.ordinary v) x) :
    s.Aligned w i l k v :=
  Lantern.close src dst (a.scope_price i) near

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Sweep.Schedule
