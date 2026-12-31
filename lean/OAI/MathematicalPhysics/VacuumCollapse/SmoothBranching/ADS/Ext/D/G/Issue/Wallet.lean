module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Company
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.CrownAgency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Hiring a guest

How the transition packet is used in ordinary solves.
The allowance in the color tickets for guest movements
and their ranges is built into the design of `Crown`.
Here we specify the role of the guest, and a checklist
of geometry, book entries, etc., to enable it to play.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL Crown

variable [Request] [Design] [Forecast] [Zoom]

variable (i : Issue)

abbrev entry := i.y.x * i.menu.v 220
abbrev fee := i.y.f * (db i.menu * c 12.5)
abbrev rent := i.y.x * i.menu.v 215
abbrev probe := i.y.f * (db i.menu * c 11.9)
abbrev salary := i.y.f * i.menu.v 233.80 / 2

def room (β ρ : Type) : Score.Room β ρ := ⟨i.entry, i.fee, fun _ => i.area⟩

variable {β ρ : Type}

/-- Eligibility of guest displacements, in Cartesian time and angle. -/
structure Wind (z : Score.Cases β ρ → K × K) : Prop where
  uniform (b) : UniformZ i.rent (fun p => z (b,p))
  move (b) {p q} : High i.probe (p - q) →
    High (0.1 * i.probe) (z (b,p) - z (b,q))

variable [E.Size] [Office]

abbrev house {d : Cameo} (e : d = cameo i.menu) (v : K × K) : Single d.keys d.colors :=
  e.symm ▸ Office.single i v.1 v.2

abbrev leader {d : Cameo} (e : d = cameo i.menu) : Score.Pilot (Fin d.keys) :=
  e.symm ▸ Office.pilot i

abbrev address {d : Cameo} (e : d = cameo i.menu) : Fin d.colors → Ruling :=
  e.symm ▸ Office.geo i

variable {p : Plan} {σ : Type} (a : Agency p σ β ρ)
  (e : p.cameo = cameo i.menu)

def guest (z : Score.Cases β ρ → K × K) (v : p.visits) : a.Guest v where
  single b := i.house e (z b)
  room := i.room β ρ
  part _ :=
    ⟨fun _ _ => i.leader e, fun g => ∀ b, i.warm (g b), fun s =>
      s = fun b => (i.house e (z b)).thread p v a.stamps.guest⟩
  bonus _ _ := True

/-- Hiring checklist, to go with the checks of the Crown system. -/
structure Wallet (book : Score.Gr p.tune σ β ρ) : Prop where
  year : a.m.y = i.y.year
  long : a.m.Long
  charge : i.y.x * c 69 ≤ a.t.charge
  rent : a.wA ≤ i.rent
  guest (j b t) : a.terrain.guest j b t = i.address e j
  ether : ∀ f ∈ Office.haze i, a.ether (fun _ z => f z.2)
  wax : ∀ f, Wax i f → book 0 (fun _ z => f z.2.2)
  basis (j) : MI.basis (a.stamps.guest j) ∈ a.D → book (MI.basis (a.stamps.guest j)) 1
  portrait (r : p.Leaf) (v) : r.stand = .ahead →
    Portrait.On i.priceTag i.area (Office.eye i)
      (a.terrain.palette a.t (r.seat.wing v)) a.air

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue
