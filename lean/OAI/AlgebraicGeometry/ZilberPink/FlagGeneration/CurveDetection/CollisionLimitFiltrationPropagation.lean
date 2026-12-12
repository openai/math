module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitRankBound

/-!
# Propagation of filtration bounds along a slice

Propagation as in PeriodDetection.Depth (PropagatesAlongPaths.persist there) and
OAI.NumberTheory.Transcendence.IteratedPeriods.Seed.Detection.Proof.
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

open scoped unitInterval

-- cf Cabin
lemma line_leg (y : B.D.Mark) (a : ι → ℂ) :
    ∀ᶠ z in 𝓝 0, ContinuousAt (leg B y a) z ∧ center B (leg B y a z) = center B y + z • a := by
  let f (z : ℂ) := center B y + z • a
  have o := B.face.isOpen_good.preimage (show Continuous f from
    continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨r,rpos,h⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds
    (show f 0 ∈ B.face.good by simp [f,center,B.face.good_coord]))
  let s := Metric.ball (0 : ℂ) r
  have all z (hz : z ∈ s) (i : I) : f ((i:ℝ)*z) ∈ B.face.good := by
    apply h
    rw [Metric.mem_ball,dist_zero_right,norm_mul,Complex.norm_of_nonneg i.property.1]
    apply (mul_le_of_le_one_left (norm_nonneg z) i.property.2).trans_lt
    simpa [s] using hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) rpos] with z hz
  exact ⟨(continuousOn_leg B y a all).continuousAt (Metric.isOpen_ball.mem_nhds hz),
    center_leg B y a z (all z hz)⟩

def seam (t : ι) (y : B.D.Mark) : Set B.D.Mark :=
  {x | ∀ i, i ≠ t → center B x i = center B y i}

variable [DecidableEq ι] {t : ι} {y : B.D.Mark}

lemma germ_chart {x} (hx : x ∈ seam t y) {s : ℂ → B.D.Mark}
    (zero : s 0 = x) (cont : ContinuousAt s 0)
    (line : ∀ᶠ z in 𝓝 (0 : ℂ), center B (s z) = center B x + z • Pi.single t 1) :
    Filter.map s (𝓝 0) = 𝓝[seam t y] x := by
  let d (w : B.D.Mark) := center B w t - center B x t
  have dlim : Tendsto d (𝓝[seam t y] x) (𝓝 0) := by
    rw [← show d x = 0 from sub_self _]
    exact ((continuous_pi_iff.mp (continuous_center B) t).sub continuous_const).continuousWithinAt
  have slim : Tendsto s (𝓝 0) (𝓝 x) := zero ▸ cont
  apply le_antisymm
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨slim,line.mono fun z h i hi => ?_⟩
    simpa [h,hi] using hx i hi
  obtain ⟨U,o,m,inj⟩ := B.D.covering.isLocalHomeomorph.isLocallyInjective x
  intro V hv
  have win := o.mem_nhds m
  filter_upwards [self_mem_nhdsWithin,dlim.eventually line, dlim hv,
    nhdsWithin_le_nhds win,(slim.comp dlim) win]
    with w hw eq mem hU hu
  have k : s (d w) = w := by
    apply inj hu hU
    apply B.face.injective_coord
    change center B (s (d w)) = center B w
    rw [eq]
    funext i
    by_cases e : i = t
    · simp [e,d]
    · simpa [e] using (hx i e).trans (hw i e).symm
  exact k ▸ (show s (d w) ∈ V from mem)

variable [Tangent.Current] {V : PeriodVariation B n} (c : BoundaryVariation b V)

lemma ship (good : V.Good) (H : Matrix n n ℂ) (i j : ℤ)
    (h : ∀ᶠ z in 𝓝[seam t y] y, loses c H i j z)
    {x} (p : Path y x) (m : ∀ k, p k ∈ seam t y) : loses c H i j x := by
  let P w := ∀ᶠ z in 𝓝[seam t y] w, loses c H i j z
  have l : IsLocallyConstant (P ∘ p) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    have lim := tendsto_nhdsWithin_iff.mpr ⟨p.continuousAt (x := k),.of_forall m⟩
    by_cases a : P (p k)
    · exact (lim.eventually (eventually_eventually_nhdsWithin.mpr a)).mono
        fun _ r => propext (iff_of_true r a)
    let u := leg B (p k) (Pi.single t 1)
    have e := line_leg (p k) (Pi.single t 1)
    have zero := leg_start B (p k) (Pi.single t 1)
    have eq : Filter.map u (𝓝 0) = 𝓝[seam t y] (p k) :=
      germ_chart (m k) zero e.self_of_nhds.1 (e.mono fun _ g => g.2)
    have isolated : ∀ᶠ z in 𝓝[≠] 0, ¬ loses c H i j (u z) := by
      rw [← not_frequently]
      intro g
      apply a
      unfold P
      rw [ ← eq,eventually_map]
      exact seals_leg c good H i j _ _ e g
    have ev : ∀ᶠ z in 𝓝[seam t y] (p k), z ≠ p k → ¬ loses c H i j z := by
      rw [← eq,eventually_map]
      exact (eventually_nhdsWithin_iff.mp isolated).mono fun _ r ne =>
        r (by rintro (e : _ = 0); exact ne ((congrArg u e).trans zero))
    filter_upwards [lim.eventually ev] with r hr
    change P (p r) = _
    by_cases eq : p r = p k
    · rw [eq]; rfl
    exact propext (iff_of_false (fun h => hr eq (h.self_of_nhdsWithin (m r))) a)
  have z := l.apply_eq_of_preconnectedSpace 0 1
  simp only [Function.comp_apply,p.source,p.target] at z
  exact (z.mp h).self_of_nhdsWithin (p.target ▸ m 1)
