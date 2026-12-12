module

import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Transport.Trace
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.LogLimit
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SmoothBoundary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogCoordinates

/-!
# Mild growth on the bank

The two periods after offsets are controlled by a single log
monodromy; this gives growth along arbitrary lifted paths of approach.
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

omit [DomainLaws] [PureDomainLaws] in
lemma adjust {f z : I → ℂ} (cf : ContinuousOn f (Ioi 0))
    (ne : ∀ i, f i ≠ 0) (cz : ContinuousOn z (Ioi 0))
    (rat : Tendsto (fun i => Puiseux.q (z i) / f i) (𝓝[>] 0) (𝓝 1)) :
    ∃ u, ContinuousOn u (Ioi 0) ∧ (∀ i, 0 < i → e (u i) = f i) ∧
      Tendsto (u - z) (𝓝[>] 0) (𝓝 0) := by
  let w : C(I,ℂ) := ⟨fun i => if i = 0 then 1 else Puiseux.q (z i) / f i,
    Coast.continuous_of_fill _ _ (((Puiseux.continuous_q).comp_continuousOn cz).div cf
      (fun i _ => ne i)) (fun i h => ite_eq_right h.ne') (by simpa)⟩
  obtain ⟨v,⟨h,p⟩,-⟩ := Puiseux.lift_q w (by intro i; by_cases h : i = 0 <;> simp [w,h,Puiseux.q_ne,ne]) 0 (by simp [w,Puiseux.q])
  refine ⟨_,cz.sub v.continuous.continuousOn,fun i hi => ?_,?_⟩

  · apply mul_right_cancel₀ (Puiseux.q_ne (v i))
    change Puiseux.q (z i - v i) * _ = _
    rw [← Puiseux.q_add, sub_add_cancel,p]
    simp [w,hi.ne']; field_simp [ne]
  · rw [sub_sub_cancel_left]
    simpa [h] using! ((v.continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).neg

variable (p : I → b.star.U.H.Mark)
abbrev wet (i) := b.star.loc.pt (b.star.U.H.loc (p i))
variable (cp : ContinuousOn p (Ioi 0)) {y}
  (lim : Tendsto (wet r b p) (𝓝[>] 0) (𝓝 y))
include cp lim

lemma interior_mild [GrowthCriterion] (ne : y b.t ≠ 0) (z : I → ℂ) :
    LogLimitBound z (𝓝[>] 0) ((r.duet b).P ∘ p) := by
  obtain ⟨y,rfl⟩ : y ∈ range b.star.loc.pt := by rw [b.star.range_pt]; exact ne
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I), zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => nonempty_Ioc.mpr h)
  obtain ⟨x,-,h⟩ := mark_tendsto (a := p) (by
      intro s m
      obtain ⟨t,ht,u⟩ := basis.mem_iff.mp m
      exact ⟨_,basis.mem_of_mem ht,isPreconnected_Ioc,u⟩)
    (eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp cp))
    (b.star.openImm.isOpenEmbedding.tendsto_nhds_iff.mpr lim)
  exact sotto _ (((r.duet_good b).cont.tendsto x).comp h)

lemma pot_limit (zero : y b.t = 0) (x : r.X.H.Mark) (m : r.X.H.loc x = b.x.pt y)
    (z : I → ℂ) (cz : ContinuousOn z (Ioi 0))
    (eq : ∀ i, 0 < i → e (z i) = r.wet b p i b.t)
    {n} (P : ThickeningBase r.D r.σ b.toCurveInduction n) :
    ∃ g, Tendsto (fun i => sng.E.f (-(n * z i)) * g * r.L.bell ((r.pass b P).lift (p i)))
      (𝓝[>] 0) (𝓝 (r.post x).play.P) := by
  let v i := P.branch.pt (b.star.U.H.loc (p i))
  have v_eq (i) : r.inStar (v i) = P.k.pt (r.wet b p i) :=
    congrArg (fun m => Hom.pt m (b.star.U.H.loc (p i))) P.branch_eq
  let Bmap i := r.L.mast ((r.pass b P).lift (p i))
  have foot : P.k.pt y = r.foot x := by
    rw [Scene.foot,m]
    exact Sol.ext (P.center y.toRingHom zero)
  let a := r.threadOf x v (fun i => n * z i) Bmap
    (P.branch.pt.continuous.comp_continuousOn (b.star.U.H.loc.continuous.comp_continuousOn cp))
    (continuousOn_const.mul cz)
    (r.L.mast.continuous.comp_continuousOn ((r.pass b P).lift.continuous.comp_continuousOn cp))
    (by rw [← foot,Function.comp_def]; simp_rw [v_eq]; exact (P.k.pt.continuous.tendsto y).comp lim)
    (fun i hi => by
      rw [e_nat, eq i hi, v_eq]
      change _ = r.wet b p i (P.k.ψ _)
      rw [P.time,map_pow])
    (fun i _ => by unfold Bmap; rw [r.L.mast_loc,(r.pass b P).loc_lift]; rfl)
  exact ⟨_,a.limit _ (fun i _ => rfl)⟩

omit cp lim in
lemma twine (z : I → ℂ) {A B' : I → GL B.P.n ℂ} {g h P}
    (a : Tendsto (fun i => sng.E.f (-z i) * g * A i) (𝓝[>] 0) (𝓝 P))
    (b : Tendsto (fun i => sng.E.f (-(2*z i)) * h * B' i) (𝓝[>] 0) (𝓝 P)) :
    Tendsto (fun i => sng.U.f (-z i) * boat (g,h) * boat (A i,B' i)) (𝓝[>] 0) (𝓝 (boat (P,P))) := by
  refine ((regular_boat.continuous_euclidean.tendsto _).comp (a.prodMk_nhds b)).congr (fun i => ?_)
  change _ = boat (sng.E.f _, sng.E.f (2*(-z i))) * _ * _
  rw [mul_neg, ← map_mul, ← map_mul]
  rfl

lemma mild [GrowthCriterion] (z : I → ℂ) (cz : ContinuousOn z (Ioi 0))
    (rat : y b.t = 0 → Tendsto (fun i => Puiseux.q (z i) / r.wet b p i b.t) (𝓝[>] 0) (𝓝 1)) :
    LogLimitBound z (𝓝[>] 0) ((r.duet b).P ∘ p) := by
  by_cases h : y b.t = 0
  case neg => exact r.interior_mild b p cp lim h z
  obtain ⟨u,cu,e,k⟩ := adjust
    ((Sol.continuous_apply b.t).comp_continuousOn (b.star.loc.pt.continuous.comp_continuousOn
      (b.star.U.H.loc.continuous.comp_continuousOn cp)))
    (fun i => (b.star.unit.map (b.star.U.H.eval (p i))).ne_zero) cz (rat h)
  obtain ⟨x,m⟩ := r.X.H.surjective (b.x.pt y)
  obtain ⟨g,a⟩ := r.pot_limit b p cp lim h x m u cu e b.l
  obtain ⟨g',a'⟩ := r.pot_limit b p cp lim h x m u cu e b.r
  simp only [Nat.cast_one, one_mul] at a
  simp only [Nat.cast_ofNat] at a'
  refine sng.U.sotto z (boat (g,g'))
    ((((sng.U.reg.continuous_euclidean.tendsto _).comp k).mul (twine u a a')).congr (fun i => ?_))
  rw [Function.comp_apply,Pi.sub_apply, ← _root_.mul_assoc, ← _root_.mul_assoc,
    ← sng.U.add, sub_add_eq_add_sub, add_neg_cancel,zero_sub]
  rfl

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
