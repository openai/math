module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Statement
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.ConsequencesStrongerPulse
public import Mathlib

/-!
# Separating black hole formation from concealment in a vacuum spacetime
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Thresholds

open Set Filter Topology SmoothBranching
open scoped ContDiff Matrix

/-! ## Round Bondi coordinates on the attached null boundary -/

open sph in
/-- Stereographic inverse as a point of the unit sphere. -/
def spherePoint {n : ℕ} (b : Bool) (y : V n) : Points n := ⟨param b y, by
  have hs : sign b * sign b = 1 := by
    cases b
    · exact (neg_one_mul (-1 : ℝ)).trans (neg_neg _)
    · exact one_mul _
  have hp : 0 < 1 + y ⬝ᵥ y :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
  have hf : factor y * (1 + y ⬝ᵥ y) = 2 := div_mul_cancel₀ _ hp.ne'
  delta param
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  change (factor y • y) ⬝ᵥ (factor y • y) + _ = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination factor y * hf + (factor y - 1)^2 * hs⟩

abbrev Cylinder := ℝ × sph.Points 2

def coords (p q : Cylinder) : V 3 :=
  vprod 1 2 ((fun _ => q.1), sph.proj (sph.side p.2) q.2.1)

def uncoords (p : Cylinder) (y : V 3) : Cylinder :=
  let u := (vprod 1 2).symm y
  (u.1 default, spherePoint (sph.side p.2) u.2)

def cylJac (M : Mfd 4) (f : Cylinder → M) (q : Cylinder) : Mat 4 3 :=
  (matCL 4 3).symm (fderiv ℝ (M.chart (f q) ∘ f ∘ uncoords q) (coords q q))

def cylCdOn (M : Mfd 4) (k : ℕ∞ω) (f : Cylinder → M) (D : Set Cylinder) : Prop :=
  ∀ x ∈ D, ContinuousWithinAt f D x ∧
    ∀ (p : Cylinder) (q : M), sph.denom (sph.side p.2) x.2.1 ≠ 0 →
      f x ∈ (M.chart q).source →
      ContDiffWithinAt ℝ k (M.chart q ∘ f ∘ uncoords p) (uncoords p ⁻¹' D) (coords p x)

def round (x : sph.Points 2) : Mat 2 2 :=
  let A := (matCL 3 2).symm (fderiv ℝ (sph.param (sph.side x)) (sph.proj (sph.side x) x.1))
  Aᵀ * A

/-- A maximal future end with round cuts and an affine Bondi clock. -/
structure EndAtInfinity {M N : Mfd 4} (a : Bridge M N) (g : Lor M) (R : Set M)
    (last : sph.Points 2 → WithTop ℝ) (e : Cylinder → N) (short : Prop) : Prop where
  valid : a.End g R
  closed : a.Closed
  maximal : ∀ {X : Mfd 4} (b : Bridge M X), b.End g R → (short ∨ b.Closed) →
    ∃ S f j r, a.Match b S f j r
  frame :
    let D := {p : Cylinder | ↑p.1 < last p.2}
    IsOpen D ∧ e '' D = a.scri ∧ IsEmbedding (D.domRestrict e) ∧ cylCdOn N 1 e D ∧
    ∃ scale : N → ℝ, CdOn N line 2 scale a.scri ∧ ∀ p ∈ D,
      let J := cylJac N e p
      0 < scale (e p) ∧ scale (e p) • J.col 0 = a.normal (e p) ∧
      ∀ v w : V 3, scale (e p) ^ 2 * bil (a.h.mat (e p)) (J *ᵥ v) (J *ᵥ w) =
        bil (round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2

/-- At every angle the earliest causal signal is realized by a complete
physical null ray. As emission approaches the singularity, first arrivals
pass every compact cut, uniformly over the sky. -/
def FirstLight {M N : Mfd 4} (a : Bridge M N) (last : sph.Points 2 → WithTop ℝ)
    (e : Cylinder → N) (start : ℝ) (γ : ℝ → Tangent M) : Prop :=
  let first := fun (x : M) (θ : sph.Points 2) (u : ℝ) =>
    IsLeast {v : ℝ | ↑v < last θ ∧ ∃ y ∈ a.P, a.map y = x ∧ a.h.Causal a.D y (e (v, θ))} u
  (∀ t ∈ Ioo start 0, (γ t).base ∈ a.visible ∧
    ∀ θ, ∃ u, first (γ t).base θ u ∧ ∃ p : Tangent N,
      a.map p.base = (γ t).base ∧ Cau.Plus.Light a.g p ∧
      Ici 0 ⊆ a.g.life a.P p ∧ Tendsto (a.g.pos a.P p) atTop (𝓝 (e (u, θ)))) ∧
  ∀ K ⊆ {p : Cylinder | ↑p.1 < last p.2}, IsCompact K →
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ p ∈ K, ∀ u, first (γ t).base p.2 u → p.1 < u

/-- One run of the experiment. The null and unit timelike geodesics in the
common source have collapsing transverse Jacobi volumes and approach
unbounded curvature in finite affine or proper time. -/
def Phase (X : Source) (news : News) (b B C : ℝ) (p : V 4) : Prop :=
  ∃ (M N : Mfd 4) (g : Lor M) (R : Set M) (a : Bridge M N)
      (last : sph.Points 2 → WithTop ℝ) (e : Cylinder → N),
    g.Retarded R news ∧ g.PastComplete R ∧
    (∃ σ, g.MG R σ ∧ ∃ F, EndChart F ∧
      let d := g.data (σ ∘ F)
      Asymp d ∧ d.HasADM p) ∧
    EndAtInfinity a g R last e (b < C) ∧
    (b ≤ B → R ⊆ a.visible) ∧
    (B < b → (interior (a.black R)).Nonempty) ∧
    (b < C → ∃ t : sph.Points 2 → ℝ, Continuous t ∧ ∀ θ, last θ = t θ) ∧
    (C ≤ b → ∀ θ, last θ = ⊤) ∧
    (C < b → ∃ K : ℝ, ∀ x ∈ a.visible, |g.kretsch x| ≤ K) ∧
    ∃ f, X.g.IsoEmb g ∞ X.U R f ∧
      ∀ d : Bool, X.a d < 0 ∧ ∃ γ : ℝ → Tangent M,
        g.GeoOn γ (Ioo (X.a d) 0) ∧
        (∀ t ∈ Ioo (X.a d) 0, X.emit d t ∈ X.U ∧ f (X.emit d t) = (γ t).base ∧
          (γ t).base ∈ R ∧ g.IsCausal (γ t) ∧ (γ t).vec ≠ 0 ∧
          g.normSq (γ t) = if d then -1 else 0) ∧
        g.JacobiCollapse d (X.a d) γ ∧
        (∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), K < g.kretsch (γ t).base) ∧
        (∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), g.kretsch (γ t).base < K) ∧
        (b ≤ C → FirstLight a last e (X.a d) γ) ∧
        (C < b → ∀ᶠ t in 𝓝[<] (0 : ℝ), (γ t).base ∈ a.black R)

open Classical in
/-- Along a line of incoming pulses, even after any sufficiently small Schwartz
perturbation, formation at B precedes concealment at C. At C null infinity is
complete and both emitters remain visible in every direction, with
first arrivals tending uniformly to infinite Bondi time. -/
theorem twoThresholds :
    ∃ (l : ℝ) (u v : News), l < 1 ∧
      (∀ b ∈ Ioo l 1, News.Schwartz (u + b • v) ∧ News.CompactTime (u + b • v)) ∧
      ∀ᶠ h in newsSmall, ∃ (B C : ℝ) (X : Source) (p : ℝ → V 4),
        l < B ∧ B < C ∧ C < 1 ∧ X.Regular ∞ ∧ IsConnected X.U ∧
        (∀ b ∈ Ioo l 1, Phase X (u + b • v + h) b B C (p b)) ∧
        ∀ a ∈ Ioo l 1, ∀ b ∈ Ioo l 1, a < b →
          let first := u + a • v + h
          let second := u + b • v + h
          restMass (p a) < restMass (p b) ∧
          (∀ n, rad n = 1 → first.energy n < second.energy n) ∧
          first.memory = second.memory := by
  obtain ⟨_, _, pulses⟩ := strongerPulse
  obtain ⟨j, k, _, _, _, hf⟩ := pulses.exists
  have frame : NP.Alt.Sphere.Frame 1 := by
    exact ⟨by simp [pull], by simp [NP.Alt.Sphere.factor, NP.Alt.Sphere.ray]⟩
  obtain ⟨F, p, valid, _, adm, strength⟩ := hf 1 frame 0 0
  have hz : (0 : V 3) ∈ F.ball := Metric.mem_ball_self valid.radius
  obtain ⟨u, v, line⟩ := (valid.chart.line rfl).affine 0
  refine ⟨F.l, u, v, valid.interval, fun b hb => ?_, ?_⟩
  · rw [← line b ⟨hb, hz⟩]
    exact ⟨(F.book.f 0 (b, 0)).schwartz, valid.chart.family.compactTime (mem_univ _)⟩
  -- Lift small perturbations to the Schwartz space used by the experiment.
  let lift : News → SNews := fun h => if h' : h.Schwartz then ⟨h, h'⟩ else 0
  have val : ∀ᶠ h in newsSmall, (lift h).val = h := by
    filter_upwards [eventually_newsSmall_schwartz] with h hh
    simp [lift, hh]
  have tends : Tendsto lift newsSmall (𝓝 0) := by
    apply SNews.tendsto_iff.mpr
    refine tendsto_id.congr' ?_
    filter_upwards [val] with h hh
    change h = (lift h).val - (0 : News)
    rw [hh, sub_zero]
  filter_upwards [tends.eventually (valid.isOpen.mem_nhds valid.zero), val] with h hu hh
  have page : lift h ∈ F.pages .line := ⟨hu, Submodule.mem_top⟩
  have waves (b : ℝ) (hb : b ∈ Ioo F.l 1) :
      (F.book.f (lift h) (b, 0)).val = u + b • v + h := by
    rw [valid.chart.translate rfl]
    exact congrArg₂ (· + ·) (line b ⟨hb, hz⟩) hh
  let E := F.series (lift h)
  have he := valid.phases (lift h) page
  obtain ⟨hl, hbc, hc⟩ := he.order 0 hz
  obtain ⟨X, common⟩ := he.common
  obtain ⟨b₀, hb₀⟩ := nonempty_Ioo.mpr valid.interval
  have hx := common (b₀, 0) ⟨hb₀, hz⟩
  refine ⟨E.B 0, E.C 0, X, fun b => p (lift h) (b, 0), hl, hbc, hc,
    hx.1, hx.2.1, fun b hb => ?_, fun a ha b hb hab => ?_⟩
  · let s := E.sol (b, 0)
    have hsol := he.solutions (b, 0) ⟨hb, hz⟩
    obtain ⟨σ, hmg, A, ha, hd, hp, _⟩ := adm (lift h) page (b, 0) ⟨hb, hz⟩
    obtain ⟨_, _, times, f, iso, carry⟩ := common (b, 0) ⟨hb, hz⟩
    rw [← waves b hb]
    refine ⟨s.M, s.N, s.g, s.R, s.sky.toBridge, s.sky.last, s.sky.e, hsol.retarded,
      hsol.past, ⟨σ, hmg, A, ha, hd, hp⟩, ?_, hsol.visible, hsol.interior_black,
      hsol.finite, hsol.complete, hsol.bounded, f, iso, fun d => ?_⟩
    · have hsky := hsol.attachment
      have hframe := hsky.frame
      refine ⟨hsky.toEnd, hsky.closed, ?_, hframe.isOpen, hframe.image, hframe.emb, ?_,
        s.sky.scale, hframe.scale_cd, fun q hq =>
          ⟨hframe.scale_pos _ hq, hframe.normalization _ hq, hframe.round _ hq⟩⟩
      · intro N B he hc
        obtain ⟨S, f, j, r, hmatch, _⟩ := hsky.comparison B he hc
        exact ⟨S, f, j, r, hmatch⟩
      · intro x hx
        obtain ⟨hc, hd⟩ := hframe.cd x hx
        exact ⟨hc, fun p q hp hq => hd p q ⟨⟨trivial, hp⟩, trivial⟩ hq⟩
    · have hem := hsol.emission.emits d
      rw [times]
      refine ⟨hem.neg, s.γ d, hem.geo, fun t ht =>
        ⟨(carry d t ht).1, (carry d t ht).2, hem.mem t ht, hem.causal t ht,
          hem.ne t ht, hem.norm t ht⟩, hem.jacobi, hsol.emission.high d, hsol.emission.low d, ?_,
        fun h => hsol.hidden h d⟩
      intro h
      refine ⟨?_, hsol.approach h d⟩
      intro t ht
      obtain ⟨vis, arrivals⟩ := hsol.exposed h d t ht _ (Lor.Causal.refl (hem.mem _ ht))
      refine ⟨vis, fun θ => ?_⟩
      obtain ⟨u, hu⟩ := arrivals θ
      exact ⟨u, hu, (hsol.first_light _ _ _ hu).2⟩
  · rw [← waves a ha, ← waves b hb]
    exact strength (lift h) page 0 hz a ha b hb hab

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Thresholds
