module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SegmentDerivative
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitWidth
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
import OAI.NumberTheory.Transcendence.Shared.Rank
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# A rank cutoff in a pair of analytically varying spaces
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

open MatrixAnalytic Module Groups

section
variable {m k : Type} [Fintype m] [Fintype k] {A : ℂ → Matrix m k ℂ}

private lemma lower (a : AnalyticAt ℂ A 0) : ∀ᶠ z in 𝓝 0, (A 0).rank ≤ (A z).rank := by
  obtain ⟨r,c,h⟩ := ((A 0).le_rank_iff_minor _).mp le_rfl
  exact ((a.matrix_submatrix r c).matrix_det.continuousAt.eventually_ne h).mono
    fun _ g => (le_rank_iff_minor ..).mpr ⟨r,c,g⟩

private lemma cut (a : AnalyticAt ℂ A 0) (j : ℕ)
    (h : ∃ᶠ z in 𝓝[≠] 0, (A z).rank ≤ j) :
    ∀ᶠ z in 𝓝 0, (A z).rank ≤ j := by
  simp_rw [← Nat.lt_succ_iff, ← not_le, le_rank_iff_minor,not_exists,not_ne_iff] at h ⊢
  refine eventually_all.mpr fun r => eventually_all.mpr fun c => ?_
  exact (a.matrix_submatrix r c).matrix_det.frequently_zero_iff_eventually_zero.mp
    (h.mono fun _ g => g r c)

end

variable [Tangent.Current] {V : PeriodVariation B n} (c : BoundaryVariation b V)

def loses (H : Matrix n n ℂ) (i j : ℤ) (y : B.D.Mark) : Prop :=
  ((c.fiber y).F i).map H.mulVecLin ≤ bank c y j

lemma seals (H : Matrix n n ℂ) (i j : ℤ) {x : ℂ → B.D.Mark}
    (smooth : ∀ k, ∃ (A : ℂ → Matrix n n ℂ) (r : ℕ), AnalyticAt ℂ A 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (c.fiber (x z)).F k = (A z).mulVecLin.range ∧ (A z).rank = r)
    (h : ∃ᶠ z in 𝓝[≠] (0 : ℂ), loses c H i j (x z)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), loses c H i j (x z) := by
  obtain ⟨A,_,a,al⟩ := smooth i
  obtain ⟨Y,r,t,tl⟩ := smooth j
  obtain ⟨U,_,u,ul⟩ := smooth (j+1)
  let R z := c.nc.fromCols (Y z)
  let S z := c.nc * U z
  have ar : AnalyticAt ℂ R 0 := analyticAt_const.fromCols t
  have as' : AnalyticAt ℂ S 0 := analyticAt_const.matrix_mul u
  have sum : ∀ᶠ z in 𝓝 0, (R z).rank + (S z).rank = c.nc.rank + r := by
    filter_upwards [tl,ul] with z hy hu
    rw [← hy.2]
    unfold R S Matrix.rank
    rw [range_fromCols, mat_range_mul, ← hu.1, strict, ← hy.1]
    exact Submodule.finrank_sup_add_finrank_inf_eq _ _
  have sr : ∀ᶠ z in 𝓝 0, (R z).rank = (R 0).rank := by
    filter_upwards [lower ar,lower as',sum] with z
    have := sum.self_of_nhds
    omega
  let M z := (H * A z).fromCols (R z)
  have am : AnalyticAt ℂ M 0 := (analyticAt_const.matrix_mul a).fromCols ar
  have eq : ∀ᶠ z in 𝓝 0, loses c H i j (x z) ↔ (M z).rank ≤ (R 0).rank := by
    filter_upwards [al,tl,sr] with z ha hy hr
    rw [loses,bank,ha.1,hy.1, ← mat_range_mul,hem,← range_fromCols,range_le_iff_rank,
      ← hr]
  apply (eventually_congr eq).mpr
  exact cut am _ ((h.and_eventually (eq.filter_mono nhdsWithin_le_nhds)).mono
    fun _ k => k.2.mp k.1)

lemma seals_leg (good : V.Good) (H : Matrix n n ℂ) (i j : ℤ)
    (y : B.D.Mark) (a : ι → ℂ)
    (line : ∀ᶠ z in 𝓝 0, ContinuousAt (leg B y a) z ∧
      center B (leg B y a z) = center B y + z • a)
    (h : ∃ᶠ z in 𝓝[≠] 0, loses c H i j (leg B y a z)) :
    ∀ᶠ z in 𝓝 0, loses c H i j (leg B y a z) := by
  let x := leg B y a
  have sl := slice_leg _ _ _ line.self_of_nhds.1 (line.mono fun _ l => l.2)
  let p z := c.P (x z)
  have hp : AnalyticAt ℂ (fun z => (p z).val) 0 := by
    apply DifferentiableOn.analyticAt _ (s := {z | DifferentiableAt ℂ (fun z => (p z).val) z})
    · exact line.eventually_nhds.mono fun z l =>
        (c.leg_derivative _ _ _ l.self_of_nhds.1 (l.mono fun _ l => l.2)).differentiableAt
    · exact fun _ h => DifferentiableAt.differentiableWithinAt h
  let b z := B.base.pt (B.D.loc (x z))
  obtain ⟨g,e,adapt,u⟩ := good.cover (b 0)
  let m z := g.map (b z)
  have hm : AnalyticAt ℂ m 0 :=
    analyticAt_matrix_iff.mpr fun i j => sl.hol _
  have ev : ∀ᶠ z in 𝓝 0, IsUnit (m z) := by
    simp_rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at u ⊢
    exact hm.matrix_det.continuousAt.eventually_ne u
  refine seals c H i j ?_ h
  intro k
  let T : Submodule ℂ (n → ℂ) := FlagInterpolation.std e k
  obtain ⟨L,r⟩ : ∃ L : Matrix n n ℂ, LinearMap.range L.mulVecLin = T := by
    obtain ⟨S,o⟩ := T.exists_isCompl
    obtain ⟨L,l⟩ := Matrix.toLin'.surjective (T.projection S o)
    exact ⟨L,by rw [show L.mulVecLin = _ from l, Submodule.range_projection]⟩
  refine ⟨fun z => (p z).val * (m z * L),finrank ℂ T,
    hp.matrix_mul (hm.matrix_mul analyticAt_const),?_⟩
  filter_upwards [ev] with z uz
  rw [Matrix.rank, mat_range_mul, mat_range_mul, r]
  refine ⟨?_,(finrank_glSub (p z) _).trans (finrank_glSub uz.unit T)⟩
  rw [push_F,adapt _ uz]
  rfl
