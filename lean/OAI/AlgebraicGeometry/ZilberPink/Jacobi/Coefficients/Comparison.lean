module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.TwoLifts

/-!
# PairedData-to-target link

The coin projection after the liftComparison gives the rational projection in
the link. The de Rham side uses our selected columns.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)
variable {E sng k}
open Tangent Jacobi.Dyadic Period
open FlagGeneration.CurveDetection Coefficients

namespace Scene

variable (r : Scene E sng k) (b : OpenThickening r.D r.σ)

open scoped unitInterval
variable {M U : Hall} (e : Edge M.A U.A)
  (f : Pass U b.star.U.H) (g : Pass M r.X.H)

variable [HodgeRealization] (c : IntegralCoordinates sng.toScore) (t : Tune r c)

namespace PairedLifts

variable {r b e f g} (d : PairedLifts r b e f g)
  {x y : M.Mark} (a : MarkedRay U e (M.eval x)) (a' : MarkedRay U e (M.eval y))
local notation "ι" => algebraMap ℚ ℂ
local notation "η" => algebraMap ℚ ℚ_[2]

lemma row_exists : ∃ Q : Matrix _ _ ℚ, Q.map ι = c.β * (d.liftComparison a).val := by
  obtain ⟨m,h⟩ := d.liftComparison_rat a
  obtain ⟨B,j⟩ := isRationalPoint_matrix_iff_range.mp c.rat
  refine ⟨B * m.val, ?_⟩
  rw [Matrix.map_mul,j,← h]; rfl

def row := (d.row_exists c a).choose

lemma complex : (d.row c a).map ι = c.β * (d.liftComparison a).val :=
  (d.row_exists c a).choose_spec

lemma onto : Function.Surjective (d.row c a).mulVec := by
  rw [← surjective_mulVec_map_iff _ ι,d.complex]
  exact msurj_mul c.surj (msurj_gl _)

open Arith.Local

omit [DomainLaws] [PureDomainLaws] [HodgeRealization] in
lemma rat_eq {m n : Type} (A : Matrix m n ℚ) :
    (A.map η).map (stdEmb 2) = A.map ι :=
  Matrix.ext fun _ _ => dAlg.commutes _

variable [Current]

lemma ar (p : M.Route (M.loc x) (M.loc y)) :
    ((r.bat c).tr _ _ (g.sendLift _ _ p)).val * (d.row c a).map η =
      (d.row c a').map η * (((r.duet b).pull f).tr _ _ (a.up a' p)).val := by
  apply Matrix.map_injective (stdEmb 2).injective
  beta_reduce
  rw [Matrix.map_mul,Matrix.map_mul,rat_eq,rat_eq,d.complex,d.complex]
  change (dmap _).val * _ = _ * (dmap _).val
  rw [r.bat_tr,← Matrix.mul_assoc,← c.act,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Units.val_mul,← Units.val_mul,d.cmp a a' p]

omit [Current] in
lemma out :
    (r.playUnit c t (g.lift x)).val * (t.out.map g.ψ).map (M.eval x) =
      (r.post (g.lift x)).play.F c.toRateQuotient := by
  have h : (t.out.map g.ψ).map (M.eval x) = t.out.map (r.X.H.loc (g.lift x)) := by
    rw [g.loc_lift]; rfl
  rw [h,t.out_eq]
  exact (r.post (g.lift x)).play.cmp _ _ (t.good _)

lemma turn (T : Matrix _ _ ℚ)
    (h : (((r.duet b).pull f).tr _ _ a.inertia).val = T.map η) :
    d.row c a * T = d.row c a ∧
    ∀ k : ℕ, (LinearMap.ker ((T.map ι - 1)^k).mulVecLin).map
      ((d.row c a).map ι).mulVecLin ≤
      (c.toRateQuotient.fiber (r.mast (g.lift x))).W ((k : ℤ) - 1) := by
  have j : SemiconjBy (d.liftComparison a).val (T.map ι) (sng.U.f (-1)).val := by
    rw [← rat_eq,← h]; exact congrArg Units.val (d.spin a)
  constructor
  · apply Matrix.map_injective (ι).injective
    beta_reduce
    rw [Matrix.map_mul, d.complex,Matrix.mul_assoc,j.eq,← Matrix.mul_assoc,c.toRateQuotient.still]
  · rw [d.complex]
    rintro k _ ⟨v,hv,rfl⟩
    rw [mulVecLin_apply, ← mulVec_mulVec]
    refine c.toRateQuotient.light ?_ _
    rw [mulVec_mulVec, ← ((j.sub_right (SemiconjBy.one_right _)).pow_right k).eq,
      ← mulVec_mulVec, show (T.map ι - 1)^k *ᵥ v = 0 from hv,mulVec_zero]

def link : Link e ((r.duet b).pull f) (Hom.id M) ((r.panel c t).pull g) where
  dR := t.out.map g.ψ
  filt x p := by
    change ((OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration (tone k.P.grade)) p).map
      ((r.playUnit c t (g.lift x)).val * (t.out.map g.ψ).map (M.eval x)).mulVecLin ≤
        (c.toRateQuotient.fiber (r.post (g.lift x)).play.x).F p
    rw [out,Play.flag_F, show OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration (tone k.P.grade) =
      PeriodBounds.FlagInterpolation.std (tone k.P.grade) by ext; exact PeriodBounds.FlagInterpolation.mem_std.symm]
    exact le_rfl
  β _ a := d.row c a
  onto _ a := d.onto c a
  ar _ _ a a' p := by
    erw [Hom.id_send]
    exact d.ar c a a' p
  turn _ a := d.turn c a
  cmp x a := by
    change Tendsto _ _ (𝓝 ((r.playUnit c t (g.lift x)).val * _))
    erw [out,d.complex]
    refine (((continuous_const (y := c.β)).matrix_mul Units.continuous_val).tendsto _
      |>.comp (d.limit a)).congr (fun i => ?_)
    rw [Function.comp_apply]
    dsimp only
    rw [Units.val_mul,Units.val_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,c.toRateQuotient.still]

end PairedLifts
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
