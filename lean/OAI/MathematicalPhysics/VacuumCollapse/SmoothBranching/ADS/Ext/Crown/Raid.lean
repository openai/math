module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCrownPrices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkChair

/-!
# Approvals, and contract for a stage

Crown theory is the approval process. Given a license, it
certifies the use of pen devices and supplies service for each
leaf. Thus the assembly theorem can be used at any allowed veil.
This gives a complete build, for use in verification and (via the
performance contract) in pricing and evaluation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Score Pen ZoomCalc

section
variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β ρ : Type}
variable [Finite σ] [Press] [Chief] {a : Agency p σ β ρ}

namespace Agency

abbrev plus (a : Agency p σ β ρ) : a.Plus :=
  fun f book i => (a.rig f i).Bonus (a.setup book i) a.board

structure Approved (a : Agency p σ β ρ) : Prop extends a.Service a.plus where
  prepared (i b) : Prepared (i.key a.m) (a.terrain.gear a.m a.t i)
    ((a.terrain.leaflet i).mill (i.menu a.m) i.cell)
    (fun v => a.snap i (b, v)) (fun v => (a.terrain.soil i).mast (b, v))
  illum (i b) : (a.snap i b).Illum (i.key a.m) (a.Ω b)
  static (i b) : Static (i.key a.m) (a.snap i b) ((a.snap i b).device (i.key a.m))
  eligible {f book} (i) : a.Allows f → a.Booked book →
    (a.rig f i).Eligible (a.setup book i) a.board

theorem Approved.ready [Finite ρ] (h : a.Approved) (i b) :
    (a.snap i b).Ready (i.key a.m) :=
  (h.prepared i b.1).ready b.2

omit [Press] [Chief] in
theorem Basic.key_w (h : a.Basic) (i : p.Leaf) (j) : (i.key a.m).w j ≤ a.meter.w :=
  h.meter.ok.shelf_w (i.here a.m) (Year.penPage i.cell) j

theorem Basic.credible (h : a.Basic)
    (sta : ∀ (i : p.Leaf) b, Static (i.key a.m) (a.snap i b) ((a.snap i b).device (i.key a.m))) :
    a.Credible :=
  ⟨h, fun i b _ _ _ _ _ hn =>
    ⟨((sta i b).base hn _ _ _ _).mono (neg_le_neg (h.key_w ..)), (sta i b).flare hn _ _ _ _⟩⟩

theorem Approved.credible (h : a.Approved) : a.Credible :=
  h.licensed.toBasic.credible h.static

end Agency

namespace User

structure Built (u : User a) (f : a.Drapes) (G : a.board.Stack) :
    Prop extends u.Installed a.plus f G where
  approved : a.Approved

namespace Built
variable {u : User a} {f : a.Drapes} {G : a.board.Stack}

theorem eligible (h : u.Built f G) (i) :
    (a.rig f i).Eligible (a.setup u.book i) a.board :=
  h.approved.eligible i h.allows h.booking.booked

theorem bonus (h : u.Built f G) (i) :
    (a.rig f i).Bonus (a.setup u.book i) a.board
      (G (Set.Iio i.seat.packet)) (G (Set.Iic i.seat.packet)) :=
  h.pen i

theorem credible (h : u.Built f G) : a.Credible := h.approved.credible

end Built

theorem Booking.build_of_approved {u : User a} {f : a.Drapes}
    (hb : u.Booking) (ha : a.Approved) (hf : a.Allows f) :
    ∃ G, u.Built f G := by
  obtain ⟨G, hG⟩ := hb.install ha.toService hf
  exact ⟨G, hG, ha⟩

end User

end

/-- Approval of licensed agencies. -/
class Theory [Request] [Design] [Forecast] [Press] [Chief] : Prop where
  approved [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ] {a : Agency p σ β ρ} :
    a.Licensed → a.Approved

namespace Agency.Licensed
export Crown.Theory (approved)
end Agency.Licensed

theorem User.Booking.build [Request] [Design] [Forecast] [Press] [Chief] [Theory] [Zoom]
    {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ β ρ} {u : User a} {f : a.Drapes}
    (hb : u.Booking) (ha : a.Licensed) (hf : a.Allows f) :
    ∃ G, u.Built f G :=
  hb.build_of_approved ha.approved hf

/-! ## Performance of builds -/

section
variable [Request] [Design] [Forecast] [Zoom] {p : Plan} {σ β ρ : Type}
variable [Finite σ] [Press] [Chief] {a : Agency p σ β ρ}

namespace User

/-- Uniform verification benefits. -/
structure Rated (u : User a) (f : a.Drapes) : Prop where
  cost {k b D w n} : u.Use k → u.Bill k b D w → n ∈ D → n ≠ 0 →
    (u.score b).Cost (u.ink f k b) (a.Ω b) n
      (a.meter.wt w n) (a.meter.wt w n) (a.meter.wt w n)
  delta {k k' b D w d n} : u.Use k → u.Use k' → u.Bill k b D w → u.Bill k' b D w →
    a.Close k k' b D w d → n ∈ D → n ≠ 0 →
    (u.score b).Delta (u.ink f k b) (u.ink f k' b) (a.Ω b) n
      (a.meter.wt w n + d) (a.meter.wt w n + d) (a.meter.wt w n + d)
  weights {k b D w U n s} : u.Use k → u.Weights k b D w U → n ∈ D → n ≠ 0 →
    IsLowerSet s →
    Price (a.meter.wt w n) ((u.score b).h (u.ink f k b) s n) ∧
    Price (a.meter.wt w n) ((u.score b).e (u.ink f k b) s n) ∧
    Raw.Above (a.Ω b) (a.meter.wt w n) ((u.score b).ham (u.ink f k b) s n)
  mixed {k b} : u.Use k → u.Paid k b →
    a.hall.Mixed (u.lines f) b (u.ink f k b) (a.world b) a.cap a.m.y.x
  audit {k b} {r : Receipts p.tune} : u.Use k → u.Paid k b →
    r.Fit (u.lines f) b (u.ink f k b) a.cap (a.world b) →
    (u.score b).Audit (u.ink f k b) a.cap r (a.world b)

theorem Built.ordinary {u : User a} {f G k b} (h : u.Built f G) (hw : u.WellPaid k b) :
    (u.ink f k b).Ordinary (a.world b) a.cap a.m.z.spin :=
  hw.ordinary h.credible h.allows le_rfl

end User

end

class Performance [Request] [Design] [Forecast] [Press] [Chief] : Prop where
  rated [Zoom] {p : Plan} {σ β ρ : Type} [Finite σ] [Finite ρ]
    {a : Agency p σ β ρ} {u : User a} {f G} :
    u.Built f G → u.Rated f

namespace User.Built
export Performance (rated)
end User.Built

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown
