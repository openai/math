module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberConnection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.CoordinateDerivatives

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# The split periods on the total family

Evaluation of the Match data.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)

lemma stamp (x : G.H.Mark) {p z} (b : G.base.pt (G.H.loc x) = p)
    (c : G.H.loc x G.z = z) (q : Polynomial B.A) :
    G.H.eval x (G.ringMap q) = (q.map p.toRingHom).eval z := by
  subst p z; exact G.ringMap_apply ..

lemma split_P (x : G.H.Mark) {p z} (b : G.base.pt (G.H.loc x) = p)
    (c : G.H.loc x G.z = z) :
    (L.split.P x).val = (L.V.P x).val * (L.rack p).S.val.map (·.eval z) :=
  congrArg ((L.V.P x).val * ·) (Matrix.ext fun i j => stamp x b c (L.K.S.val i j))

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma split_sound : L.split.Sound := LogLattice.SplitBundle.split_sound _ _ _ h.coeff

lemma split_pol (x : G.H.Mark) {p z} (b : G.base.pt (G.H.loc x) = p)
    (c : G.H.loc x G.z = z) :
    (L.split.P x).valᵀ * L.V.B.Q * (L.split.P x).val =
      L.V.c.val • (G.eval p).eval z • (L.rack p).Q.val.map (·.eval z) := by
  refine (h.split_sound.pol x).trans (congrArg (L.V.c.val • ·) ?_)
  rw [show L.split.J.val = _ from h.fits.pair]
  ext i j
  rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_apply, map_mul, stamp x b c, stamp x b c]; rfl

lemma split_der {x : ℂ → G.H.Mark} {t i v p z} (g : CoordinateMotion G.total x t i v)
    (b : G.base.pt (G.H.loc (x t)) = p)
    (c : G.H.loc (x t) G.z = z) :
    HasDerivAt (fun s => (L.split.P (x s)).val)
      (v • ((G.eval p).eval z)⁻¹ •
        ((L.split.P (x t)).val * ((L.rack p).num i).map (·.eval z))) t := by
  have n := G.good_coord (G.H.loc (x t))
  rw [b,c] at n
  rw [← Matrix.mul_smul]
  refine (g.period h.split_sound).congr_deriv (congrArg (fun A => v • (_ * A)) ?_)
  rw [eq_inv_smul_iff₀ n]
  ext j k
  have e := congrArg (fun A => G.H.eval (x t) (A j k)) (h.fits.conn i)
  dsimp only at e
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.map_apply, map_mul, stamp _ b c,
    stamp _ b c] at e
  exact e
