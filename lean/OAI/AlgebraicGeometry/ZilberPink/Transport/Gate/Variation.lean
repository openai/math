module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.FreshSteps
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ActionContinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Stub
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.UniformContinuity
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopCalibration

/-!
Reverb for fresh steps. Adapts *Arithmetic estimates* Jet.SwellProof (through Wave),
and Jet.Resonance (final step) including large edits retaining code.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights Jet VolumeComparison Puiseux Grid
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Filter Real
open scoped Matrix.Norms.L2Operator _root_.Topology Alphabet

namespace Pool

open Wakeup FourierGates

variable {K ι : Type} [Field K]
  (p : Pool) (o : Extras) (φ : K →+* qbar)
  (F : Pod ι) (L : ℕ)

structure Fit (α β R : ℝ) (d : ι → ℕ) : Prop where
  pos : 0 < R
  band : ∀ᶠ i in F.b.U, (d i : ℝ) ∈ Set.Icc (α*(R/F.b.t i)) (β*(R/F.b.t i))

def Enabled (d : ι → ℕ) (X : Reg ι) (g : Fleet Bool K X) : Prop :=
  ∀ᶠ i in F.b.U, Splice (p.bits o (d i)) L (upU φ (g i))

variable {p} {σ : qbar →+* ℂ} {ℓ : PrescribedBranch K} {α β : ℝ}
  (hl : ℓ.d = p.e) (hs : p.Aired σ ℓ.S) (ha : 0 < α) (hb : 0 < β)

include hl hs ha hb

private lemma clouded (n : ℕ) :
    ∃ c > 0, ∀ {ρ N}, 0 < ρ → 0 < N →
      ∃ δ > 0, ∀ {R d}, Fit F α β R d →
        ∀ (X : Reg ι) (g : Fleet Bool K X), p.Enabled o φ F n d X g →
          ∀ᶠ i in F.b.U,
            Clarified ℓ.e σ ℓ.S c ρ N δ (R / F.b.t i) (upU φ (g i)) := by
  obtain ⟨c, hc, h⟩ := p.clear o hs n ha hb
  refine ⟨c, hc, fun hp hn => ?_⟩
  obtain ⟨δ, hd, ev⟩ := h hp hn
  refine ⟨δ, hd, ?_⟩
  intro R d fit X g hg
  have hr := fit.pos
  have t0 : Tendsto F.b.t F.b.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨F.b.t_zero, Eventually.of_forall F.b.t_pos⟩
  have large : Tendsto (fun i => R / F.b.t i) F.b.U atTop := by
    simp only [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp t0).const_mul_atTop hr
  rw [ℓ.e_eq_mesh,hl]
  filter_upwards [large.eventually ev,hg,fit.band] with i ci hi di
  exact ci _ di.1 di.2 _ hi

private lemma through (n : ℕ) :
    ∃ c > 0, ∀ {ρ N}, 0 < ρ → 0 < N →
      ∃ δ > 0, ∀ {R d}, Fit F α β R d →
        ∀ (X : Reg ι) (s : Script (Fleet Bool K) X), s.depth ≤ n →
        s.All (p.Enabled o φ F L d) →
        ∀ u v : ι → Spin, (∀ᶠ i in F.b.U, dist (u i) (v i) ≤ δ) →
        ∀ᶠ i in F.b.U, Faint (c * R) ρ (N * R) (F.b.t i)
          ((s.eval (ℓ.play F.b (σ.comp φ) u)).back i *
            (s.eval (ℓ.play F.b (σ.comp φ) v)).mat i) := by
  obtain ⟨c, hc, h⟩ := clouded o φ F hl hs ha hb (L+n)
  refine ⟨2*c, by positivity, ?_⟩
  intro ρ N hp hn
  obtain ⟨δ, hd, h⟩ := h hp hn
  refine ⟨δ, hd, ?_⟩
  intro R d fit X s depth hs u v near
  specialize h fit
  have built : p.Enabled o φ F (L+n) d X s.fleet := by
    unfold Enabled at hs
    filter_upwards [Script.eventually_all.mpr hs] with i hi
    exact (splice_fleet s i φ hi).mono (by omega)
  have trace (w : ι → Spin) := Script.eventually_traces_pilot (s := s) (m := F.b.arch)
    (p := fun i => ℓ.port (σ.comp φ) (w i)) (c := c*R) (by
      refine hs.imp ?_
      intro Y g hg
      have bg : p.Enabled o φ F (L+n) d Y g := hg.mono fun _ i => i.mono (by omega)
      filter_upwards [h Y g bg] with i hi
      exact ratings φ ℓ hi _)
  filter_upwards [h X s.fleet built, near, trace u, trace v] with i hi di ui vi
  have f := faint φ ℓ hi di
  rw [← ui.2.2, ← vi.2.1] at f
  exact f

/-! ### Strips and clipping -/

open ShiftedLattice
attribute [local instance] clipTail

variable [OperatorBounds]

private lemma estimate (n : ℕ) {ε M : ℝ} (he : 0 < ε) (hm : 0 < M) :
    ∃ δ > 0, ∀ {R d}, Fit F α β R d →
      ∀ (X : Reg ι) (s : Script (Fleet Bool K) X), s.depth ≤ n →
      s.All (p.Enabled o φ F L d) →
      ∀ u v : ι → Spin, (∀ᶠ i in F.b.U, dist (u i) (v i) ≤ δ) →
      ∀ x : F.H X, dist (ℓ.action F (σ.comp φ) s x u) (ℓ.action F (σ.comp φ) s x v)
        ≤ ε * R + 2 * dist x (clip x (hallO F.C _) (M*R)) := by
  obtain ⟨c, hc, h⟩ := through o φ F L hl hs ha hb n
  let ρ := ε^2 / (2 * (2*M+c)^2)
  obtain ⟨δ, hd, ff⟩ := h (show 0 < ρ by unfold ρ; positivity)
    (show 0 < 2*M by positivity)
  refine ⟨δ, hd, ?_⟩
  intro R d fit X s depth b u v near x
  have hr := fit.pos
  specialize ff fit X s depth b
  rw [mul_assoc (2:ℝ) M R] at ff
  let y := clip x (hallO F.C _) (M*R)
  let g (w : ι → Spin) : Mov (F.safe X) (F.safe X) :=
    s.eval (ℓ.play F.b (σ.comp φ) w)
  have d := strip_ineq F (g u) (g v) (ff u v near)
    (ff v u (near.mono fun _ hi => (dist_comm ..).trans_le hi))
    y (clip_strip _ _ (by positivity))
  have factor : 2 * ρ * (2*(M*R)+c*R)^2 = (ε*R)^2 := by
    rw [← mul_assoc (2:ℝ), ← add_mul]
    unfold ρ
    field_simp
  rw [factor] at d
  change dist ((g u).act F.C x) ((g v).act F.C x) ≤ ε * R + 2 * dist x y
  refine (dist_triangle4 _ ((g u).act F.C y) ((g v).act F.C y) _).trans ?_
  rw [Mov.dist_act, Mov.dist_act, dist_comm y x]
  linarith only [le_of_sq_le_sq d (by positivity)]

private lemma wave (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ {R d}, Fit F α β R d →
      Wave n ε δ R ℓ (σ.comp φ) F (p.Enabled o φ F L d) := by
    let t : ℝ := n / (ε / 4)
    have ht : 0 ≤ t := by unfold t; positivity
    let M : ℝ := t*n + 1
    have hm : 0 < M := by unfold M; positivity
    obtain ⟨δ, hd, step⟩ := estimate o φ F L hl hs ha hb n (half_pos he) hm
    refine ⟨δ, hd, ?_⟩
    intro R d fit
    have hr := fit.pos
    constructor
    · intro X s b x
      refine fluid fun r rp => ?_
      have tends := (tendsto_clip x (hallO F.C _)).comp (tendsto_id.atTop_mul_const hr)
      obtain ⟨m', hm', small⟩ := ((eventually_gt_atTop 0).and
        (Metric.tendsto_nhds.mp tends (r/4) (by positivity))).exists
      obtain ⟨d, hd', mov⟩ := estimate o φ F L hl hs ha hb s.depth
        (show 0 < r / 2 / R by positivity) hm'
      refine ⟨d, hd', fun u v near =>
        (mov fit X s le_rfl b u v near x).trans_lt ?_⟩
      rw [div_mul_cancel₀ _ hr.ne', dist_comm x]
      change dist (clip x (hallO F.C _) (m'*R)) x < r/4 at small
      linarith only [small]
    · intro X s b depth x rapid u v near
      refine (step fit X s depth b u v near x).trans ?_
      rw [← tail_fee x _ (mul_nonneg hm.le hr.le)]
      have loss := rapid.strike t ht (show t * (n * R) ≤ M * R by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le)
      have : (n : ℝ) * R / (1 + t) ≤ ε / 4 * R := by
        rw [mul_div_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ hr.le
        rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ (by positivity)]
        exact le_add_of_nonneg_left (by positivity)
      linarith only [loss, this]

theorem stepVariation (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {R d}, Fit F α β R d →
      Reverb N ε δ R ℓ (σ.comp φ) F (p.Enabled o φ F L d) := by
    obtain ⟨C, -, rates⟩ := clouded o φ F hl hs ha hb L
    obtain ⟨_, -, rates⟩ := rates one_pos one_pos
    let n := max N ⌈C⌉₊
    have hN : N ≤ n := le_max_left ..
    have hc : C ≤ n := (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_right ..))
    let M := max n (EvaluationScale.tariff n n)
    have hn : n ≤ M := le_max_left ..
    have hsmall : 0 < ε / 2^N := by positivity
    have small : ε / 2^N ≤ ε :=
      div_le_self hε.le (one_le_pow₀ (by norm_num))
    obtain ⟨δ, hδ, wa⟩ := wave o φ F L hl hs ha hb M hsmall
    refine ⟨δ, hδ, ?_⟩
    intro R _ fit
    have hR := fit.pos
    specialize rates fit
    specialize wa fit
    constructor
    · constructor
      · exact wa.fluid
      · intro X s hs depth x hx t u near
        have depth' := depth.trans (hN.trans hn)
        refine (wa.bound s hs depth' x ?_ t u near).trans
          (mul_le_mul_of_nonneg_right small hR.le)
        exact hx.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN.trans hn)) hR.le) le_rfl
    · intro X x hx
      exact seed_fluid _ wa.fluid hx
    · intro X x hx k l hk crew depth tepid hl flagTemplateLaws t u near
      let d : EvaluationScale ι := ⟨k, R, hk, hR, l, F.b.step, F.b.U⟩
      have t0 : d.Trial F.C := ⟨flagTemplateLaws, Nat.zero_lt_of_lt hl, rfl, le_rfl⟩
      have offer : d.InputBounds N x := ⟨crew, tepid, depth⟩
      refine (seed_bound t0 (mul_nonneg hsmall.le hR.le) ?_ ?_ hx (offer.mono hN)).trans ?_
      · intro Y g pg
        have earn := earnings_pilot F.C (fun i => ℓ.port _ (t i))
          ((rates Y g pg).mono fun _ hi => ratings φ ℓ hi _)
        exact earn.mono (mul_le_mul_of_nonneg_right hc hR.le)
      · intro Y s hs depth' y fast
        exact wa.bound s hs (depth'.trans hn) y
          ((fast.mono (le_max_right ..)).symm.rapid) t u near
      · refine le_trans
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) depth)
            (mul_nonneg hsmall.le hR.le)) ?_
        rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
end Pool
end OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
