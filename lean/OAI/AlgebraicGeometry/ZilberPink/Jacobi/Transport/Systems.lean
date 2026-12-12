module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Normalizer
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Trace

/-!
# Comparing systems along threads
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

namespace Scene
variable {E sng k} (r : Scene E sng k)
open scoped unitInterval

open Tangent Jacobi.Dyadic

namespace Thread
variable {r} {x y : r.X.H.Mark} (a : r.Thread x) (d : r.Thread y)

lemma markedTransport (p : r.Star.H.Route (a.v 1) (d.v 1)) :
    emb _ (r.markedTransport a.righted.hit d.righted.hit p) * a.liftComparison =
      d.liftComparison * emb _ (r.markedTransport a.hit d.hit p) := by
  rw [← r.markedTransport_dock a.hit a.righted.hit rfl a.gamma rfl,
      ← r.markedTransport_dock d.hit d.righted.hit rfl d.gamma rfl]
  erw [Hall.dock_rfl,Hall.dock_rfl]
  rw [← map_mul,← map_mul]
  apply congrArg (emb _)
  have l := r.markedTransport_trans a.hit a.righted.hit d.righted.hit (.refl _) p
  have t := r.markedTransport_trans a.hit d.hit d.righted.hit p (.refl _)
  erw [Site.FPath.refl_trans] at l
  erw [Site.FPath.trans_refl] at t
  exact l.symm.trans t

variable [Current]

lemma cmp (p : r.Via x y) :
    sng.I (r.monodromyAction x y p) * a.liftComparison = d.liftComparison * emb _ (a.fare d p) := by
  rw [r.trace,r.ticket_eq a.correct d.correct]
  exact a.markedTransport d _

lemma inertia :
    a.liftComparison * emb _ (r.markedTransport a.hit a.hit (r.edge.inertia a.runs)) =
      (sng.I (sng.n 1))⁻¹ * a.liftComparison := by
  rw [← r.spin a.correct]
  exact (a.markedTransport a _).symm

lemma inertia_pow (n : ℕ) :
    a.liftComparison.val * (emb _ (r.markedTransport a.hit a.hit (r.edge.inertia a.runs ^ n))).val =
      sng.E.f (-n) * a.liftComparison.val := by
  have e : sng.E.f (-n) = ((sng.I (sng.n 1))⁻¹).val ^ n := by
    induction n with
    | zero => simp [sng.E.zero]
    | succ n h =>
      rw [Nat.cast_succ,neg_add, sng.E.add,h, sng.E.neg, pow_succ]; rfl
  rw [e]
  have h := SemiconjBy.pow_right a.inertia n
  erw [r.markedTransport_pow,map_pow]
  exact congrArg Subtype.val h

end Thread
end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
