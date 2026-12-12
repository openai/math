module

import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionCommutingMeridians
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMovingDifferential
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BlockShift
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.NilpotentExponential
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitMovingResidue
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnLog
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Residue of the limiting extension

The meridian discrepancy read modulo coinvariants.
Notation: residueBlock = upper right block of the extension's
meridian shift (inverse monodromy);
north = upper left block.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

variable {b : NearbyMark B}

open Filter _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

namespace MarkedSector
variable {y : B.D.Mark} (S : MarkedSector D y) (a : SlitMarking D b)

variable [Tangent.Current]

def residueBlock (T : LineCohomology.Line G n) :=
  (S.wind (a.frost T)).val.toBlocks₁₂

def residueBlockC (T : LineCohomology.Line G n) :=
  (S.residueBlock a T).map σ

variable (f : ConvolvedVariation D T W) (c : BoundaryVariation b W)
include f c

lemma wind_eq : (S.wind (a.frost T)).val =
    fromBlocks (S.north a T).val (S.residueBlock a T) 0 1 := by
  obtain ⟨k,e⟩ := (f.frost a c).shift _ _ (S.same S.init)
  rw [S.winding _ S.init,S.winding _ S.init,S.winding _ S.init,S.wind_base] at e
  rw [residueBlock,e]; rfl

lemma windC : (S.wind (a.frost T)).val.map σ =
    fromBlocks (S.northC a T) (S.residueBlockC a T) 0 1 := by
  rw [S.wind_eq a f c,fromBlocks_map,Matrix.map_zero _ (map_zero _),
    Matrix.map_one _ (map_zero _) (map_one _)]
  rfl

variable {m : Type} (L : Matrix m n ℂ) (h : L * S.northC a T = L)
include h

lemma kills : L * S.residueBlockC a T * c.nc = 0 := by
  rw [← exp_fixed_iff c.nil_nc,c.exp_nc]
  have e : (S.wind (a.frost T)) * (a.lap T.L) = (a.lap T.L) * S.wind (a.frost T) :=
    a.lap_commutes _ (S.same S.init)
  replace e := congrArg (fun x => x.val.map σ) e
  obtain ⟨k,ek⟩ := f.lap a
  simp only [Units.val_mul, Matrix.map_mul,S.windC a f c,ek,fromBlocks_map,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)] at e
  simpa using commuteMeridians (a := 1) (R := k.map σ) (g := (HodgeMetric.turn b W.toArithmeticSystem).val.map σ)
    (P := S.residueBlockC a T) (by rw [one_smul]; exact e) L h

lemma unwind (τ) (w : ‖Puiseux.q τ‖ ≤ 2 * b.rad y) :
    L * S.residueBlockC a T * (W.P (b.seat y τ)).val =
      L * S.residueBlockC a T * (c.untwist y (Puiseux.q τ)).val := by
  have e : L * S.residueBlockC a T * exp (τ • c.nc) = L * S.residueBlockC a T := by
    rw [exp_fixed_iff (c.nil_nc.smul _),Matrix.mul_smul,S.kills a f c L h,smul_zero]
  rw [c.raw y τ w,← Matrix.mul_assoc]
  rw [BoundaryVariation.nc] at e
  rw [e]

lemma step {F} (g : T.Primitive (pilot G) W F) (τ s)
    (w : (Puiseux.q τ,s) ∈ S.window b) :
    L * F (a.seat (S.μ (s+1)) τ) - L * F (a.seat (S.μ s) τ) =
      L * S.residueBlockC a T * (c.untwist y (Puiseux.q τ)).val := by
  have hot : InLogDomain D b (S.μ s) τ := w.2
  have shift :
      T.L.shift _ _ (a.same (S.same w.1) hot) = S.wind (a.frost T) :=
    (a.equal_shift T.L (S.same w.1) hot).trans (S.winding _ w.1)
  have e := g.shift _ _ (a.same (S.same w.1) hot)
  rw [shift,S.windC a f c,fromBlocks_mul_fromRows,S.window_base a w] at e
  have rad : ‖Puiseux.q τ‖ ≤ 2 * b.rad y := by
    have z := hot.radius
    rwa [S.base w.1] at z
  rw [(fromRows_inj e).1,Matrix.mul_add,← Matrix.mul_assoc,h,add_sub_cancel_left,
    ← Matrix.mul_assoc,S.unwind a f c L h τ rad]

/-- The cold meridian residue identity. -/
lemma residue [Fintype m] (K : EulerFrame S a T) :
    L * S.residueBlockC a T * (c.P y).val =
      θ • (L * K.C.val * G.R n (centerPt y)) := by
  obtain ⟨F,g⟩ := f.rise.primitive
  let A := (mulLeftLinearMap (G.Index n) ℂ L).toContinuousLinearMap
  refine crosscut (fun τ s => L * F (a.seat (S.μ s) τ))
    (fun p => L * S.train a T p)
    (fun w => L * S.residueBlockC a T * (c.untwist y w).val) (S.window b) ?_ ?_ ?_ ?_
    (S.step a f c L h g)
  · have r := (doubleFrame_continuous (n := n) f.geo.core (center_dry y)).tendsto.comp tip_q
    rw [doubleFrame_zero] at r
    refine ((converges_mul (K.frame_lim L h) r).const_smul θ).congr' ?_
    filter_upwards [tip_sector S.pos] with s hs
    rw [S.train_zero a f hs,Matrix.mul_smul,← Matrix.mul_assoc]
    rfl
  · rw [← c.zero]
    exact converges_mul tendsto_const_nhds (c.analytic _ _
      (by rw [norm_zero]; exact mul_pos zero_lt_two (b.pos y))).continuousAt
  · filter_upwards [tip_sector S.pos] with s hs
    have o := (S.open_window b).mem_nhds (S.zero_window b hs)
    exact ⟨o,A.continuous.continuousAt.comp ((S.train_cont a f).continuousAt o)⟩
  · exact fun τ s w => A.hasFDerivAt.comp_hasDerivAt s (S.train_der a g w)
