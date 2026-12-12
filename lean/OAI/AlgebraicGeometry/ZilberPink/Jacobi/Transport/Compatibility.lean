module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Normalizer
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.AffineModel

/-!
# Compatibility of projected arithmetic systems

Centralizer trick as Pure.Fork. To compare two given arithmetic
transports it suffices to compare them on geometric loops, via
conjugation.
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

open Jacobi.Dyadic Curves

structure Voice where
  tr (x y : r.X.H.Mark) : r.Via x y → group S.P
  cont (x y) : Continuous (tr x y)
  trans (x y z p q) : tr x z (p.trans q) = tr y z q * tr x y p
  sail (x y) (p : Path.Homotopic.Quotient x y) :
    tr x y (r.X.H.sail (p.map r.X.H.loc)) = 1
  dock {x y} (e : r.X.H.loc x = r.X.H.loc y)
    {g} (m : g ∈ sng.Γ) (h : J.act g (r.mast x) = r.mast y) :
    emb _ (tr x y (r.X.H.dock e)) = sng.p g

namespace Voice

variable {r} (u v : r.Voice) (x : r.X.H.Mark)

private abbrev χ := Route.colorHom (Route.base r.X.H) (r.X.H.seat (r.X.H.loc x))

private def rep : r.Via x x →* S.P :=
  (emb _).comp ⟨⟨u.tr x x,by
      change u.tr x x (.refl _) = 1
      rw [← Hall.sail_refl]
      exact u.sail x x (.refl _)⟩,
    fun p q => u.trans x x x q p⟩

private lemma geom (w : r.Via x x) (h : χ x w = 1) :
    u.rep x w = v.rep x w := by
  apply congrArg (emb S.P)
  obtain ⟨p,rfl⟩ := (Route.mem_range_sail _ w).mpr h
  refine ProPath.denseRange_of.induction_on p
    (isClosed_eq ((u.cont x x).comp (Route.continuous_sail _))
      ((v.cont x x).comp (Route.continuous_sail _))) (fun q => ?_)
  -- Adapted from MarkedSystems.Polarizations.Travel map_betti
  let y := r.X.H.covering.monodromy q ⟨x,rfl⟩
  have e : r.X.H.loc y.val = r.X.H.loc x := y.property
  obtain ⟨g,m,h⟩ := (DomainLaws.proj_fiber ..).mp
    (show sng.π (r.mast y.val) = sng.π (r.mast x) by rw [r.mast_loc,r.mast_loc,e])
  let l : πpath x y.val := r.X.H.covering.liftPathQuotient q ⟨x,rfl⟩
  have eq : l.map r.X.H.loc = q.cast rfl e := r.X.H.covering.map_liftPathQuotient q ⟨x,rfl⟩
  have glue {a b c} (δ : πpath a c) (h : b = c) :
      r.X.H.sail δ = (r.X.H.sail (δ.cast rfl h)).trans (r.X.H.dock h) := by
    subst b; simp
  change u.tr x x _ = v.tr x x _
  rw [Route.sail_of,glue q e,← eq,u.trans x y.val,v.trans x y.val,u.sail,v.sail,mul_one,mul_one]
  exact injective_emb _ ((u.dock e m h).trans (v.dock e m h).symm)

attribute [local instance] etaleAnFacts

lemma loops (p : r.Via x x) : emb _ (u.tr x x p) = emb _ (v.tr x x p) := by
  change u.rep x p = v.rep x p
  rw [← inv_mul_eq_one]
  apply sng.central
  intro g m
  obtain ⟨y,e,d⟩ := r.mast_deck x m
  let a : πpath y x := .mk (PathConnectedSpace.somePath ..)
  let w : r.Via x x := (r.X.H.dock e).trans (r.X.H.sail (a.map r.X.H.loc))
  have eq (U : r.Voice) : U.rep x w = sng.p g := by
    change emb _ (U.tr x x w) = _
    unfold w
    rw [U.trans x y,U.sail,one_mul,U.dock e m d]
  have cd {a b} (e : a = b) : Route.color (Route.base r.X.H) (r.X.H.dock e) = 1 := by
    subst b
    rw [Hall.dock_rfl,Route.color_refl]
  have h : χ x w = 1 := by
    change Route.color _ w = 1
    unfold w
    rw [Route.color_trans,cd,mul_one]
    exact Route.color_arch ..
  have t := geom u v x (p * w * p⁻¹) (by simp [h])
  simp only [map_mul,map_inv,eq] at t
  unfold Commute SemiconjBy
  rw [_root_.mul_assoc,inv_mul_eq_iff_eq_mul,← _root_.mul_assoc,← _root_.mul_assoc,t]
  rw [inv_mul_cancel_right]
end Voice

def echo : r.Voice where
  tr x y := r.painted_small.ride (r.hits (r.mast_loc x)) (r.hits (r.mast_loc y))
  cont _ _ := r.painted_small.continuous_ride ..
  trans _ _ _ _ _ := r.painted_small.trans ..
  sail x y p := by
    obtain ⟨a⟩ := p
    exact r.painted_small.sail _ _ (a.map _) (a.map (sng.r.comp r.mast).continuous)
      (fun i => r.hits (r.mast_loc (a i)))
  dock e _ m h := r.painted_small.dock _ _ e (sng.p_mem m)
    ((sng.r_move m _).symm.trans (congrArg sng.r h))

variable [Tangent.Current]

def reply : r.Voice where
  tr x y p := sng.p.onPts ℚ_[2] (r.cone x y p)
  cont _ _ := sng.p.continuous_onPts.comp (r.continuous_cone ..)
  trans x y z p q := by rw [r.cone_trans x y,map_mul]
  sail _ _ _ := by rw [r.cone_sail,map_one]
  dock e _ m h := (Dyadic.natural ..).trans (congrArg _ (r.cone_dock e m h))

lemma escape (x : r.X.H.Mark) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (h : ∀ a, r.X.H.loc x a ∈ F) (u : ℂˣ →* S.P) (test : Purity.Test u) :
    ∃ τ hτ, ¬ Purity.Extends u (sng.p (r.monodromyAction x x (Purity.loop h τ hτ))) := by
  obtain ⟨τ,hτ,t⟩ := r.painted_small.escape F sng.small r.qs x (r.hits (r.mast_loc x)) h u test
  refine ⟨τ,hτ,?_⟩
  rw [monodromyAction,← Dyadic.natural]
  exact (r.echo.loops r.reply x (Purity.loop h τ hτ)) ▸ t

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
