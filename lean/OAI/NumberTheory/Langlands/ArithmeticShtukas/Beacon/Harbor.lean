module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Prize
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Rekindle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-! # Connecting the beacon at an era task

Painted slots of a pair joined on a perch determine the beam rays.
We can ignite given a reader and on return we fly.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver Cache Emission
open Probe ArithmeticGeometry.Langlands.Slot
open Mountain

set_option autoImplicit false

lemma beam_due {F : Face} (b : Mountain.Beam F) :
    Due b.ray b.stencil := by
  intro z
  have e : (pt z : Unit → ℂ) = z • rc (qr (Euler.axis ())) := by
    funext ⟨⟩
    simp [pt, Euler.axis]
  rw [point, Stencil.route_apply, show b.stencil.origin = 0 from rfl, map_zero, map_zero,
    sub_zero, e, map_smul, cx_rc, rx_qr, b.mat_axis]

variable {K : Ac.{0}} [Tensor K] {ι : Type} {s : Theme ι}
variable {yrs : Years K s} {U : UFrame ι} {m : s.Records}
variable {r : Roster} {S : Wall.Shape r}
variable {x y : Pod S (yrs.machine m)}
variable [Serre.Available.{0}]
variable {h : Perch yrs U x.F y.F m} {M : Type}
variable {i j : ℕ}
variable {o : Thermo ⟨i, j, x.F, y.F⟩} {τ : Mountain.Task M} {g : Grant M yrs U m}
variable {γ : Meter} {O : Office x y h M}

namespace Office

/-- Numeric alignment of a bulletin with a release task. -/
structure Aligned (O : Office x y h M) (o : Thermo ⟨i, j, x.F, y.F⟩)
    (g : Grant M yrs U m) (τ : Mountain.Task M) (γ : Meter) : Prop where
  xray : o.X.ray = x.H
  yray : o.Y.ray = y.H
  degree : o.d = O.d
  sat : O.sat = -τ.label
  rate : O.rate τ.a = g.rate
  engine : O.engine = γ

namespace Aligned

variable (e : O.Aligned o g τ γ)
include e

lemma x_due : Due x.H o.X.stencil := e.xray ▸ beam_due _
lemma y_due : Due y.H o.Y.stencil := e.yray ▸ beam_due _

lemma x_slice (z : ℍ) : o.X.slice z = point x.H z := e.x_due z
lemma y_slice (z : ℍ) : o.Y.slice z = point y.H z := e.y_due z

lemma priceX : O.X.price = (o.dialX h).price := by
  funext z
  exact congrArg h.vX.P.price (e.x_slice z).symm

lemma priceY : O.Y.price = (o.dialY h).price := by
  funext z
  exact congrArg h.vY.P.price (e.y_slice z).symm

variable [GeneralizedBooleanAlgebra M]
variable {l : Aglet ι}
variable [MintLaw] {p : yrs.Buttons} {s' : ℕ → ℕ}

lemma light [CanvasLaw] [Shuttle.TicketLaw] [DayLaw] [CastLaw] [Price.Brody]
    [Forge.DialLaw]
    {v : Arena S (yrs.machine m)} {d : Duo x y v}
    (a : o.Permit p s' h g τ)
    (posted : O.Posted d) : O.station.Lit := by
  let k := o.kite h g τ O.ag
  have r : ∃ t : Tuner O.X h.tX k.C, t.Reads O.d k.drum := by
    have : O.X = o.dialX h := by
      change O.X = {O.X with price := (o.dialX h).price}
      rw [← e.priceX]
    rw [this, ← e.degree]
    exact ⟨k.x, (a.kite _).x⟩
  exact posted.lit a.validAt r.choose_spec

variable {cost : ℚ} {slots : Slots y h}

lemma flies [RoofLaw] [PricingAPI]
    (b : O.Bulletin (o.trolley h g τ l) cost τ.a slots)
    (r : (o.trolley h g τ l).Realizes (o.trolley h g τ l).rack)
    (ready : (o.kite h g τ l).Ready o.d) :
    (o.kite h g τ l).Flies o.d γ τ.label τ.a g.rate := by
  let k := o.kite h g τ l
  have flyAt (P Q) (xp : O.X.price = P) (yp : O.Y.price = Q)
      (tx : Tuner {O.X with price := P} h.tX k.C)
      (ty : Tuner {O.Y with price := Q} h.tY k.C)
      (left : Due x.H tx.σ) (right : Due y.H ty.σ) :
      let k' : Kite M {O.X with price := P} {O.Y with price := Q} :=
        { ι := x.F, κ := y.F, u := h.tX, v := h.tY,
          C := k.C, drum := k.drum, x := tx, y := ty, rack := k.rack }
      k'.Ready o.d → k'.Flies o.d O.engine (-O.sat) τ.a (O.rate τ.a) := by
    subst P Q
    exact b.fly r left right
  have fly := flyAt _ _ e.priceX e.priceY k.x k.y e.x_due e.y_due ready
  rw [e.engine, e.rate, e.sat, neg_neg] at fly
  exact fly

lemma tunedX {z : ℚ} {q : h.tX.Packet} :
    (o.kite h g τ l).x.Tuned q z ↔ Overt x h.billX.studio q z := by
  change (h.tX.rank q = 1 ∧ h.tX.label q = o.X.stencil.label (pt z)) ↔ _
  rw [e.x_due.label z]
  rfl

lemma tunedY {z : ℚ} {q : h.tY.Packet} :
    (o.kite h g τ l).y.Tuned q z ↔ Overt y h.billY.studio q z := by
  change (h.tY.rank q = 1 ∧ h.tY.label q = o.Y.stencil.label (pt z)) ↔ _
  rw [e.y_due.label z]
  rfl

variable (satellite : o.Satellite h τ l)
variable (b : O.Bulletin (o.trolley h g τ l) cost τ.a slots)
include satellite b

lemma ticket {z q w} (hi : o.High τ z) (seat : slots z q w) :
    ((o.trolley h g τ l).rack.T q) ∈ (o.gift h g τ).T z :=
  Thermo.mem_T hi satellite (e.tunedY.mpr (b.valid seat).1)

theorem prize (r : (o.trolley h g τ l).Realizes (o.trolley h g τ l).rack)
    (ready : (o.kite h g τ l).Ready o.d)
    (full : ∀ z, o.High τ z → ∃ q w, slots z q w) (v : h.X.Obj) :
    Prize τ (o.High τ) (o.gift h g τ) O.feeX O.feeY v (O.call.score v) := by
  have move (z : ℚ) : (↑(τ.label + z) : ℂ) + O.sat = z := by
    rw [e.sat]
    push_cast
    abel
  constructor
  · intro z hi
    obtain ⟨_, _, seat⟩ := full _ hi
    refine ⟨_, e.ticket satellite b hi seat, ?_⟩
    rw [o.gift_rate, ← e.rate, b.panelX r seat v, move]
    rfl
  · intro z
    have t := (o.kite h g τ l).x.tuned ready.x.rod.some (τ.label + z)
    refine ⟨_, Thermo.mem_S satellite t, ?_⟩
    have m := b.panelY r (e.tunedX.mp t) v
    rw [move, e.rate] at m
    exact m

end Aligned
end Office
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
