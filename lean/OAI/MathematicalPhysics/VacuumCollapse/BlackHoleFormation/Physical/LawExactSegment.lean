module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalTeam
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.LawExactLine

/-!
# The measuring line at each disk point

* Parameter shift `h` relative to contact.
* The calibration uses optical time (the time coordinate on the
  settled cylinder), calibrated in instantaneous surface-gravity
  units along it.
* `kappa` is instead the **final** surface gravity, in
  physical units.
* `z` is the folded address, on section zero in chamber E.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
noncomputable section

open SmoothBranching

namespace Case
variable {a : Hearth} {b : Law.Beacon} (c : Case a b)

abbrev place : V 4 → c.sol.M := c.p.e ∘ c.s.seat.panel

def depth (n : sph 2) (u : ℝ) := c.d.K (c.deck.tau n u)
def kappa := Kerr.Model.kappa c.d.m.final / c.deck.R

end Case

namespace Team
open Set
variable (t : Team) (y : V 3)

def width := 1 - t.plan.C y

def atGap (h : ℝ) := (t.plan.C y + h, y)

abbrev sample (h : ℝ) := t.get (t.atGap y h)

def line : Law.Line where
  s h := (t.sample y h).sol
  depth h := (t.sample y h).depth
  kappa h := (t.sample y h).kappa
  place h := (t.sample y h).place
  c := t.a.c
  ρ := t.w.ρ
  z := t.a.b.addr t.a.f.G (t.plan.address t.run y)
  beacon := t.beacon

namespace OK
variable {t y} (ok : t.OK) (hy : y ∈ t.disk)
include ok hy

lemma unit : rad (t.plan.address t.run y) = 1 :=
  let s := ok.scenario.segment y hy
  ok.shape.A_unit (t.plan.C y, y)
    (ok.box ⟨⟨s.left.trans s.between, s.right⟩, hy⟩) _ s.contact

lemma width_pos : 0 < t.width y :=
  sub_pos.mpr (ok.scenario.segment y hy).right

lemma dom {h} (hh : h ∈ Ico 0 (t.width y)) :
    t.atGap y h ∈ t.dom := by
  have seg := ok.scenario.segment y hy
  exact ⟨⟨(seg.left.trans seg.between).trans_le (le_add_of_nonneg_right hh.1),
    lt_sub_iff_add_lt'.mp hh.2⟩, hy⟩

lemma sample {h} (hh : h ∈ Ico 0 (t.width y)) :
    (t.sample y h).OK (t.plan.C y + h) (t.plan.B y) (t.plan.C y) :=
  ok.each _ (ok.dom hy hh)

end OK
end Team

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
