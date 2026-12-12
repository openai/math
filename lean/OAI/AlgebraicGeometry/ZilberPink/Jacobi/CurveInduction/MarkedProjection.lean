module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Interior
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary

/-!
# A station for applying AtProjection.link.

Need δ invertible, so we work over a restriction within Z.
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

def bend : AffineChart.Away c.Z c.d :=
  Classical.choice (AffineChart.away (fun z => c.q_ne (by rw [factor,z,mul_zero])))

abbrev F := c.bend.U.H

def side : Hom c.U c.F := (c.bend.factor c.gap.loc c.units.2).choose
lemma side_comm : c.bend.loc.comp c.side = c.gap.loc :=
  (c.bend.factor c.gap.loc c.units.2).choose_spec

lemma side_away :
    letI := c.side.ψ.toAlgebra
    IsLocalization.Away (c.bend.loc.ψ c.q) c.U.A := by
  let := c.side.ψ.toAlgebra
  let := c.bend.loc.ψ.toAlgebra
  let := c.gap.loc.ψ.toAlgebra
  have : IsScalarTower c.Z.A c.F.A c.U.A :=
    .of_algebraMap_eq' (congrArg Hom.ψ c.side_comm.symm)
  have := c.bend.inlet.away
  have := c.gap.inlet.away
  have : IsLocalization.Away (c.d * c.q) c.U.A :=
    IsLocalization.Away.mul_of_isUnit' _ _ c.units.2
  exact BoundaryPair.away_aux c.F.A c.U.A c.d c.q

def facePi : Hom c.F c.B.H := c.pi.comp c.bend.loc

lemma facePi_etale : c.facePi.ψ.Etale :=
  RingHom.Etale.stableUnderComposition _ _ c.full.1 c.bend.etale

open Polynomial in
lemma side_smooth :
    (eval₂RingHom (algebraMap ℚ c.F.A) (c.bend.loc.ψ c.q)).Smooth := by
  have sf : c.facePi.ψ.Smooth := by
    let := c.facePi.ψ.toAlgebra
    have : Algebra.Etale c.B.A c.F.A := c.facePi_etale
    exact inferInstanceAs (Algebra.Smooth c.B.A c.F.A)
  convert (BoundaryPair.smooth_X c.B.toPlain).comp sf using 1
  apply ringHom_ext' (Subsingleton.elim ..)
  rw [RingHom.comp_apply,coe_eval₂RingHom,eval₂_X,coe_eval₂RingHom,eval₂_X]
  rfl

structure Station (T : Hall) where
  k : Hom T c.Z.H
  j : Hom T c.B.D
  comm : c.pi.comp k = c.B.base.comp j
  zero : k.ψ (c.port.loc.ψ b.t) = 0

namespace Station

variable {c} {T : Hall} (p : c.Station T)

def projection := b.x.comp (c.port.loc.comp p.k)

lemma one : p.k.ψ c.d = 1 := by
  rw [d,delta,map_add,map_one,map_mul,map_add,map_one,map_mul,p.zero,zero_mul,add_zero]
lemma wet : p.k.ψ c.q = 0 := by rw [factor,map_mul,p.zero,zero_mul]

def face : Hom T c.F := (c.bend.factor p.k (by rw [p.one]; exact isUnit_one)).choose
lemma face_comm : c.bend.loc.comp p.face = p.k :=
  (c.bend.factor p.k (by rw [p.one]; exact isUnit_one)).choose_spec
lemma face_apply (x) : p.face.ψ (c.bend.loc.ψ x) = p.k.ψ x :=
  congrArg (fun f => f.ψ x) p.face_comm

def coast : Coast T c.U where
  F := c.F
  base := p.face
  loc := c.side
  t := c.bend.loc.ψ c.q
  smooth := c.side_smooth
  zero := (p.face_apply _).trans p.wet
  away := c.side_away

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable [Current] {V : Panel 2 S m} {L : Coeff b.star.U.H n}

lemma prepare (hL : AtProjection V b L) (g : Pass T S) (hg : p.projection = g.toHom) :
    Nonempty (Link p.coast.edge (L.pull c.back) (Hom.id T) (V.pull g)) := by
  apply hL.link _ _ _ _ _ (c.bend.loc.ψ.comp c.port.loc.ψ)
    _ _ _ c.bend.inlet.unit ((p.face_apply _).trans p.one)
  · change c.bend.loc.ψ c.q = _
    rw [factor,map_mul]; rfl
  · change (b.star.loc.comp c.back.toHom).ψ =
      (c.port.loc.comp (c.bend.loc.comp c.side)).ψ
    rw [c.back_comm,c.side_comm]
  · change g.ψ = (b.x.comp (c.port.loc.comp (c.bend.loc.comp p.face))).ψ
    rw [p.face_comm]
    exact congrArg Hom.ψ hg.symm

end Station

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction
