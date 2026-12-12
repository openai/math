module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.Growth
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.AuxiliaryEdge

/-!
# Comparisons with the two oars

Given two ports over an edge, we get a simultaneous offset
(`liftComparison`) for a marked approach; period limit; arithmetic
compatibility and inertia formula.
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

structure PairedLifts where
  first : Port r.D r.σ r.L.openPart e g.toHom ((r.α b).comp f).toHom 1
  second : Port r.D r.σ r.L.openPart e g.toHom ((r.β b).comp f).toHom 2

namespace PairedLifts

variable {r b e f g} (d : PairedLifts r b e f g)
  {x y : M.Mark} (a : MarkedRay U e (M.eval x)) (a' : MarkedRay U e (M.eval y))

abbrev left := r.auxiliaryLift (g := g) (j := _) d.first a
abbrev right := r.auxiliaryLift (g := g) (j := _) d.second a

def liftComparison := boat ((d.left a).liftComparison.val,(d.right a).liftComparison.val)

lemma liftComparison_rat : ∃ m, GeneralLinearGroup.map (algebraMap ℚ ℂ) m = d.liftComparison a := by
  obtain ⟨_,i⟩ := B.Gamma_rat _ (d.left a).gamma
  obtain ⟨_,j⟩ := B.Gamma_rat _ (d.right a).gamma
  simp only [Subgroup.coe_subtype] at i j
  rw [liftComparison,← i,← j,← boat_map]
  exact ⟨_,rfl⟩

lemma limit :
    Tendsto (fun i => sng.U.f (-a.ray.z i) * d.liftComparison a *
      ((r.duet b).pull f).P (a.lift i)) (𝓝[>] 0)
      (𝓝 (r.post (g.lift x)).play.R) := by
  apply twine
  · have h i : a.ray.z i = ((d.left a).y i).2 := by
      change _ = ((1:ℕ):ℂ) * _; simp
    simp_rw [h]
    exact (d.left a).limit _ fun _ _ => rfl
  · have h i : 2 * a.ray.z i = ((d.right a).y i).2 := by
      change _ = ((2:ℕ):ℂ) * _; simp
    simp_rw [h]
    exact (d.right a).limit _ fun _ _ => rfl

variable [Current]

omit [Current] in
lemma tr (x y p) :
    dmap (((r.duet b).pull f).tr x y p) =
      boat ((emb _ (r.fareV _ _ (((r.α b).comp f).sendLift _ _ p))).val,
        (emb _ (r.fareV _ _ (((r.β b).comp f).sendLift _ _ p))).val) := by
  rw [Pass.comp_sendLift,Pass.comp_sendLift]
  exact boat_map ..

lemma cmp (p : M.Route (M.loc x) (M.loc y)) :
    sng.diag.rep (r.monodromyAction _ _ (g.sendLift _ _ p)) * d.liftComparison a =
      d.liftComparison a' * dmap (((r.duet b).pull f).tr _ _ (a.up a' p)) := by
  rw [Score.diag_eq,liftComparison,liftComparison,tr,← map_mul,← map_mul]
  exact congrArg _ (Prod.ext
    (congrArg Subtype.val (r.auxiliaryLift_cmp d.first a a' p))
    (congrArg Subtype.val (r.auxiliaryLift_cmp d.second a a' p)))

lemma spin :
    d.liftComparison a * dmap (((r.duet b).pull f).tr _ _ a.inertia) =
      sng.U.f (-1) * d.liftComparison a := by
  rw [liftComparison,tr,show sng.U.f (-1) = boat (sng.E.f (-1),sng.E.f (2 * -1)) from rfl,
    ← map_mul,← map_mul,mul_neg_one]
  have i := r.auxiliaryLift_inertia d.first a
  have j := r.auxiliaryLift_inertia d.second a
  rw [Nat.cast_one] at i
  rw [Nat.cast_ofNat] at j
  exact congrArg _ (Prod.ext i j)

end PairedLifts
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
