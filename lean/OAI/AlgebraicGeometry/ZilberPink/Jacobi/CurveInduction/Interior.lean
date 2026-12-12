module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Fiber
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MarkedMap
import OAI.AlgebraicGeometry.ZilberPink.AG.ImmZ

/-!
# The interior Z\* (Q≠0).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

abbrev hut (H : Hall) : AffineChart H.E where
  A := H.A
  geometric := H.geometric
  a := H.a

abbrev portal : (hut c.B.H).Away (c.B.X none) where
  U := hut c.B.U
  loc := c.B.loc
  inlet := ⟨rfl,c.B.loc_away⟩

def q : c.Z.A := c.pi.ψ (c.B.X none)
def d : c.Z.A := c.port.loc.ψ (b.delta h)
lemma q_val : c.q = c.port.loc.ψ (b.Q h) := c.pi_X none

lemma factor : c.q = c.port.loc.ψ b.t * c.d := by
  rw [q_val, Q,map_mul]; rfl

lemma q_ne : c.q ≠ 0 := by
  intro e
  apply c.portal.inlet.ne
  apply ext_hall c.B.H
  intro x
  obtain ⟨z,rfl⟩ := c.surj x
  rw [map_zero]; change z c.q = 0; rw [e,map_zero]

def gap : AffineChart.Away c.Z c.q := Classical.choice (AffineChart.away c.q_ne)

abbrev U := c.gap.U.H

lemma units : IsUnit (c.gap.loc.ψ (c.port.loc.ψ b.t)) ∧
    IsUnit (c.gap.loc.ψ c.d) := by
  rw [← IsUnit.mul_iff, ← map_mul, ← factor]
  exact c.gap.inlet.unit

lemma below : ∃ f : Hom c.U c.B.U, c.B.loc.comp f = c.pi.comp c.gap.loc :=
  c.portal.factor _ c.gap.inlet.unit

def down : Hom c.U c.B.U := c.below.choose

lemma down_comm : c.B.loc.comp c.down = c.pi.comp c.gap.loc := c.below.choose_spec
lemma down_pt (x : c.U.Pt) :
    c.B.loc.pt (c.down.pt x) = c.pi.pt (c.gap.loc.pt x) :=
  congrArg (fun f => f.pt x) c.down_comm

lemma behind : ∃ f : Pass c.U b.star.U.H, b.star.loc.comp f.toHom =
    c.port.loc.comp c.gap.loc := by
  obtain ⟨g,e⟩ := b.star.factor (c.port.loc.comp c.gap.loc) c.units.1
  exact ⟨pass g,e⟩

def back : Pass c.U b.star.U.H := c.behind.choose

lemma back_comm : b.star.loc.comp c.back.toHom = c.port.loc.comp c.gap.loc :=
  c.behind.choose_spec
lemma back_pt (s : c.U.Mark) :
    b.star.loc.pt (b.star.U.H.loc (c.back.lift s)) =
      c.port.loc.pt (c.gap.loc.pt (c.U.loc s)) := by
  rw [c.back.loc_lift]
  exact congrArg (fun f => f.pt (c.U.loc s)) c.back_comm

open AG Set in
private lemma cancel_open {X Y Z : Type} [Var X] [Var Y] [Var Z]
    {g : Y → Z} {f : X → Y} (hg : OpenImm g) (h : OpenImm (g ∘ f)) :
    OpenImm f := by
  refine (hg.imm.comp_iff.mp h.imm).openImm ?_
  have := h.zo_range.preimage hg.morph
  rwa [range_comp, preimage_image_eq _ hg.imm.injective] at this

lemma open_back : AG.OpenImm c.back.pt := by
  apply cancel_open b.star.openImm
  change AG.OpenImm (b.star.loc.comp c.back.toHom).pt
  rw [back_comm]
  have m := AG.MorphWith.comp c.port.openImm c.gap.openImm
  exact m

lemma fill (x : c.B.U.Pt) (z : c.Z.Pt) (e : c.pi.pt z = c.B.loc.pt x) :
    ∃ w : c.U.Pt, c.gap.loc.pt w = z ∧ c.down.pt w = x := by
  have mem : z ∈ Set.range c.gap.loc.pt := by
    rw [c.gap.range_pt]
    change c.pi.pt z (c.B.X none) ≠ 0
    rw [e]
    exact (c.portal.inlet.unit.map x.toRingHom).ne_zero
  obtain ⟨w,rfl⟩ := mem
  exact ⟨w,rfl,c.portal.inj ((c.down_pt w).trans e)⟩

def enter := c.port.loc.comp c.gap.loc
lemma enter_inj : Function.Injective c.enter.pt := c.port.inj.comp c.gap.inj

lemma coordinates (w : c.U.Pt) :
    b.coord h (c.enter.pt w) = c.B.open.coord (c.down.pt w) := by
  rw [← c.B.coord_loc,down_pt,coord_slot]; rfl

lemma admit (y : b.Y.Pt) (x : c.B.U.Pt) (e : b.coord h y = c.B.open.coord x) :
    ∃ w : c.U.Pt, c.enter.pt w = y ∧ c.down.pt w = x := by
  rw [← c.B.coord_loc] at e
  obtain ⟨z,rfl⟩ := (c.port_range y).mpr (e ▸ c.B.good_coord _)
  obtain ⟨w,rfl,d⟩ := c.fill x z (c.B.injective_coord ((c.coord_slot z).trans e))
  exact ⟨w,rfl,d⟩

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
