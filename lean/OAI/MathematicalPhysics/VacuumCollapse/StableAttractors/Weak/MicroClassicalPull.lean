module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv -- internal
import Mathlib.MeasureTheory.Integral.DominatedConvergence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Moll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Internal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalEstimates -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Pullback, oscillatory tests, and smooth readings

We work locally with the spatial wavefront set, also in families.
For pullback we check transversality on the representatives; the
pointwise composition then works, respecting weak equivalence.

The core estimate uses classical Fourier inversion and nonstationary phase.
Regular points (no wavefront) and oscillatory test estimates use the
same analysis, as special cases.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Filter Topology
open scoped Real
open Internal -- internal

-- Standard finite dimensional setting throughout

set_option linter.unusedSectionVars false

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]

section
variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {A : Type} {u v : A → 𝒲 (P × E → V)} {p : P} {x : E}
variable {r : Reading}

/-! ### Pullback of families -/

-- begin internal

private theorem exists_good (h : PWAt u p x) :
    ∃ v : A → 𝒲 (P × E → V), PWEq u v p x ∧
      (∀ ξ, PWF v p x ξ ↔ IPWF u p x ξ) := by
  obtain ⟨ε, e, H⟩ := (small_pos.and h.small_box).exists
  have g := H.mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  exact ⟨_, (g.renew_eq Metric.isOpen_ball Metric.isOpen_ball
    (Metric.mem_ball_self e) (Metric.mem_ball_self e)).symm,
    fun _ => g.pwf_renew Metric.isOpen_ball Metric.isOpen_ball
      (Metric.mem_ball_self e) (Metric.mem_ball_self e)⟩

-- Uniform recipe for either reading. For the weak reading alone, remollify
-- to obtain representatives good enough that we can do even the intrinsic
-- wavefront calculation before passage to the limit.

private theorem good_reading (r : Reading) (h : PWAt u p x) :
    ∃ v : A → 𝒲 (P × E → V), PWEq u v p x ∧ (r = .rep → u = v) ∧
      ∀ ξ, PWF v p x ξ → Front r u p x ξ ∧ PWF u p x ξ := by
  cases r with
  | rep => exact ⟨u, h.refl, fun _ => rfl, fun _ g => ⟨g, g⟩⟩
  | weak =>
    obtain ⟨v, e, f⟩ := exists_good h
    exact ⟨v, e, by simp, fun ξ g => ⟨(f ξ).mp g, ((f ξ).mp g).rep h⟩⟩

-- end internal

section
variable {F j : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FDReal F]
  [Axes F j] [Fintype j]
  [MeasureSpace F] [BorelSpace F] [IsAxesVolume F]
include j
variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]

variable {q : Q} {y η : F} {g : Q → P} {f : Q × F → E}

/-- Pointwise pullback works for families, provided the representative
wavefront avoids the normal set. Result is local: at the given point we
need validity of the input at its image, smoothness nearby of the maps,
and no representative wavefront at the image killed by the spatial transpose.
Note we can also change parameters by `g`. -/
theorem PWAt.pull (h : PWAt u (g q) (f (q, y)))
    (hg : ∀ᶠ z in 𝓝 q, CAt ⊤ g z) (hf : ∀ᶠ z in 𝓝 (q, y), CAt ⊤ f z)
    (hn : ∀ ξ, PWF u (g q) (f (q, y)) ξ →
      Axes.tr (fderiv ℝ (fun y => f (q, y)) y) ξ ≠ 0) :
    PWAt (fun a => fun z => u a (g z.1, f z)) q y := /-impl-/
  pull_same (h.reparam hg) hf (fun ξ c => hn ξ (Front.of_reparam c h hg))

/-- Preservation of weak equivalence when the transversality condition holds
for both representatives. -/
theorem PWEq.pull (h : PWEq u v (g q) (f (q, y)))
    (hg : ∀ᶠ z in 𝓝 q, CAt ⊤ g z) (hf : ∀ᶠ z in 𝓝 (q, y), CAt ⊤ f z)
    (hu : ∀ ξ, PWF u (g q) (f (q, y)) ξ →
      Axes.tr (fderiv ℝ (fun y => f (q, y)) y) ξ ≠ 0)
    (hv : ∀ ξ, PWF v (g q) (f (q, y)) ξ →
      Axes.tr (fderiv ℝ (fun y => f (q, y)) y) ξ ≠ 0) :
    PWEq (fun a => fun z => u a (g z.1, f z)) (fun a => fun z => v a (g z.1, f z)) q y := /-impl-/
  eq_pull_same (h.reparam hg) hf (fun ξ c => hu ξ (Front.of_reparam c h.left hg))
    (fun ξ c => hv ξ (Front.of_reparam c h.right hg))

-- begin internal

-- Pulled-back moment decays when its phase misses the candidate wavefront.
-- Use good representatives for the intrinsic calculation.

include τ in
private theorem phase_bound {ψ : Q × F → ℝ} (h : PWAt u (g q) (f (q, y)))
    (hg : ∀ᶠ z in 𝓝 q, CAt ⊤ g z) (hf : ∀ᶠ z in 𝓝 (q, y), CAt ⊤ f z)
    (hψ : ∀ᶠ z in 𝓝 (q, y), CAt ⊤ ψ z)
    {L : E → F} (hL : ∀ ξ, Axes.tr (fderiv ℝ (fun y => f (q, y)) y) ξ = L ξ)
    (hn : ∀ ξ, PWF u (g q) (f (q, y)) ξ → L ξ ≠ 0)
    (hd : Axes.tr (fderiv ℝ (fun y => ψ (q, y)) y) 1 = η)
    (he : η ≠ 0) (hm : ∀ ξ, Front r u (g q) (f (q, y)) ξ → η ≠ L ξ) :
    ∃ S ∈ 𝓝 q, ∃ D ∈ 𝓝 y, ∀ φ, Test D φ → ∀ m : ℕ, ∃ C,
      ∀ q ∈ S, ∀ a n (k t : ℝ),
        (1+|k|)^m * ‖response r (fun y => u a (g q, f (q, y))) n (packet ψ φ q k t)‖ ≤ C := by
  simp only [← hL] at hn hm
  obtain ⟨v, e, rep, wf⟩ := good_reading r h
  -- For the chosen representative we verify safety: if there were
  -- a stationary direction (k, ξ) with ξ in its wavefront, transversality
  -- would give k ≠ 0; then the rescaled covector would map to η.
  have safe : Safe (fun a => fun z => v a (g z.1, z.2)) f ψ True q y := by
    intro k ξ _ ne b
    rw [hd, ← Axes.trL_apply] at b
    constructor
    · rintro rfl
      rw [map_zero, add_zero] at b
      exact ne (Prod.ext ((smul_eq_zero.mp b).resolve_right he) rfl)
    · intro w
      obtain ⟨fr, fw⟩ := wf ξ (Front.of_reparam w e.right hg)
      have hk : k ≠ 0 := by
        intro z
        rw [z, zero_smul, zero_add, Axes.trL_apply] at b
        exact hn ξ fw b
      apply hm _ ((front_smul_iff h (neg_ne_zero.mpr (inv_ne_zero hk))).mpr fr)
      rw [← Axes.trL_apply, map_smul, eq_neg_of_add_eq_zero_right b, neg_smul, smul_neg,
        neg_neg, inv_smul_smul₀ hk]
  obtain ⟨S, mS, D, mD, b⟩ := packet_bound (e.right.reparam hg) hf hψ safe
  -- Transfer the estimate to the requested reading.
  have e' := e.pull hg hf hn (fun ξ w => hn ξ (wf ξ w).2)
  obtain ⟨S', mS', D', mD', c⟩ := mem_nhds_prod_iff.mp (e'.eq_near.and hψ)
  refine ⟨_, inter_mem mS mS', _, inter_mem mD mD', fun φ t m => ?_⟩
  obtain ⟨C, B⟩ := b φ (t.mono Set.inter_subset_left) m
  refine ⟨C, fun q hq a n k s => ?_⟩
  cases r with
  | rep => rw [rep rfl]; exact B a n k s q hq.1
  | weak =>
    have same : WEqOn (fun y => u a (g q, f (q, y))) (fun y => v a (g q, f (q, y))) D' :=
      fun y hy => (c (a := (q, y)) ⟨hq.2, hy⟩).1 a
    have T : Test D' (packet ψ φ q k s) :=
      (t.mono Set.inter_subset_right).mul fun y hy =>
        ((contDiffAt_const.mul (c (a := (q, y)) ⟨hq.2, hy⟩).2.right).add contDiffAt_const).cos
    change _ * ‖pair (fun y => u a (g q, f (q, y))) _‖ ≤ C
    rw [same.pair_eq T]
    exact le_of_tendsto' (tendsto_const_nhds.mul (same.right.valid.pair_tendsto T).norm)
      (fun n => B a n k s q hq.1)

-- end internal

/-- Pullback inclusion for wavefront, whether of representatives
or intrinsic. In both cases we use transversality on the representatives. -/
theorem Front.of_pull (h : Front r (fun a => fun z => u a (g z.1, f z)) q y η)
    (hu : PWAt u (g q) (f (q, y)))
    (hg : ∀ᶠ z in 𝓝 q, CAt ⊤ g z) (hf : ∀ᶠ z in 𝓝 (q, y), CAt ⊤ f z)
    (hn : ∀ ξ, PWF u (g q) (f (q, y)) ξ →
      Axes.tr (fderiv ℝ (fun y => f (q, y)) y) ξ ≠ 0) :
    ∃ ξ, Front r u (g q) (f (q, y)) ξ ∧ η = Axes.tr (fderiv ℝ (fun y => f (q, y)) y) ξ := /-impl-/ by
  by_contra! no
  -- Apply the oscillatory bound with a plane phase; use an enlarged
  -- parameter space to get the result locally uniformly in η.
  let g' (z : Q × F) := g z.1
  let f' (z : (Q × F) × F) := f (z.1.1, z.2)
  let ψ (z : (Q × F) × F) := Axes.dot z.1.2 z.2
  have hg' : ∀ᶠ z in 𝓝 (q, η), CAt ⊤ g' z :=
    (continuousAt_fst.tendsto.eventually hg).mono fun z c => c.comp z contDiffAt_fst
  have hf' : ∀ᶠ z in 𝓝 ((q, η), y), CAt ⊤ f' z := by
    have c : Continuous (fun z : (Q × F) × F => (z.1.1, z.2)) := by fun_prop
    exact (c.continuousAt.tendsto.eventually hf).mono fun z c =>
      c.comp z (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt
  have d : Axes.tr (fderiv ℝ (fun y => ψ ((q, η), y)) y) 1 = η := by
    have eq : (fun y => ψ ((q, η), y)) = ⇑(Axes.dotL F η) := (funext (Axes.dotL_apply η)).symm
    exact Axes.dot_ext fun w => by
      rw [eq, ContinuousLinearMap.fderiv, Axes.tr_dot, Axes.dot_real, one_mul, Axes.dotL_apply]
  obtain ⟨S, mS, D, mD, b⟩ := phase_bound (ψ := ψ) hu hg' hf'
    (Eventually.of_forall fun _ => ((Axes.contDiff_dot _).comp
      (contDiff_fst.snd.prodMk contDiff_snd)).contDiffAt)
    (fun _ => rfl) hn d h.ne_zero no
  obtain ⟨T, mT, Γ, mΓ, c⟩ := mem_nhds_prod_iff.mp mS
  refine not_front_of_rapid (hu.pull hg hf hn) mT mD mΓ ?_ h
  intro n φ t
  obtain ⟨C, B⟩ := b φ t n
  refine ⟨C, fun q hq η hη k hk s a i => ?_⟩
  unfold waveTest
  simp only [Axes.smul_dot]
  have le : k ≤ 1+|k| := (le_abs_self k).trans (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hk) le n)
    (norm_nonneg _)).trans (B (q, η) (c ⟨hq, hη⟩) a i k s)

end

/-! ### Oscillatory testing -/

section
variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]
include τ

/-- Rapid decay away from wavefront, quantitative in the amplitude.

The neighborhoods can be taken common for all requested decay orders.
`ψ` may depend on extra parameters (including, if desired, ones matched
to the distributional parameters on evaluation). -/
theorem rapid_phase {ψ : Q × E → ℝ} {q : Q} {ξ : E}
    (hu : PWAt u p x)
    (hs : ∀ᶠ z in 𝓝 (q, x), CAt ⊤ ψ z)
    (hg : Axes.tr (fderiv ℝ (fun y => ψ (q, y)) x) 1 = ξ)
    (hn : ξ ≠ 0) (hf : ¬Front r u p x ξ) :
    ∃ U ∈ 𝓝 p, ∃ D ∈ 𝓝 x, ∃ S ∈ 𝓝 q, ∀ n : ℕ, ∃ (m : ℕ) (C : ℝ),
      ∀ (φ : E → ℝ), Test D φ → ∀ B, CBd m φ B →
        ∀ p' ∈ U, ∀ q' ∈ S, ∀ (a : A) (k t : ℝ) (i : ℕ),
          (1 + |k|)^n * ‖seq (Coeff r (fun y => u a (p', y))
            (fun y => φ y * Real.cos (k * ψ (q', y) + t))) i‖ ≤ C * B := /-impl-/ by
  -- Pullback oscillatory estimate with identity spatial map.
  let ψ' (z : (P × Q) × E) := ψ (z.1.2, z.2)
  have s : ∀ᶠ z in 𝓝 ((p, q), x), CAt ⊤ ψ' z := by
    have c : Continuous (fun z : (P × Q) × E => (z.1.2, z.2)) := by fun_prop
    exact (c.continuousAt.tendsto.eventually hs).mono fun z h =>
      h.comp z (contDiff_fst.snd.prodMk contDiff_snd).contDiffAt
  have tr (η : E) : Axes.tr (fderiv ℝ (fun y => y) x) η = η :=
    Axes.dot_ext fun w => by rw [Axes.tr_dot, fderiv_fun_id]; rfl
  obtain ⟨T, mT, G, mG, b⟩ := phase_bound (g := Prod.fst) (f := Prod.snd)
    hu (Eventually.of_forall fun _ => contDiffAt_fst)
    (Eventually.of_forall fun _ => contDiffAt_snd) s
    (L := id) tr (fun _ h => h.ne_zero) hg hn
    (fun η (h : Front r u p x η) e => hf (e.symm ▸ h))
  obtain ⟨ε, pos, d, e, c, pw⟩ := (small_pos.and ((Internal.small_prod mT).and ((small mG).and
    ((small₂ hs).and hu.small_box)))).exists
  let U := Metric.closedBall p ε
  let S := Metric.closedBall q ε
  let D := Metric.closedBall x ε
  refine ⟨U, Metric.closedBall_mem_nhds _ pos, D, Metric.closedBall_mem_nhds _ pos,
    S, Metric.closedBall_mem_nhds _ pos, fun n => ?_⟩
  obtain ⟨m, C, -, B⟩ := quantify (R := r) (Γ := S) (H := Set.univ) pw
    (isCompact_closedBall ..) (fun q k t y => Real.cos (k * ψ (q, y) + t)) (fun k => (1+|k|)^n)
    (fun q hq _ _ _ y hy =>
      ((contDiffAt_const.mul (c q hq y hy).right).add contDiffAt_const).cos)
    (fun _ _ => pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _) (fun φ t =>
      let ⟨C, B⟩ := b φ (t.mono e) n
      ⟨C, fun p hp q hq k _ t a i => B (p, q) (d ⟨hp, hq⟩) a i k t⟩)
  exact ⟨m, C, fun _ t _ cb p hp q hq a k s i => B t cb p hp q hq k trivial s a i⟩

end

/-! ### Regular points -/

-- begin internal

private theorem regular (h : PWAt u p x) (hf : ∀ ξ, ¬PWF u p x ξ) :
    ∃ S, IsOpen S ∧ (p, x) ∈ S ∧ UniformOn S (fun i : A × ℕ => seq (u i.1) i.2) ∧
      ∀ a z, z ∈ S → Tendsto (seq (u a z)) atTop (𝓝 (wread (u a) z)) := by
  -- Pull back by a map constant in the new spatial variable.
  let v (a : A) : 𝒲 ((P × E) × ℝ → V) := fun z => u a z.1
  have j : PWAt v (p, x) 0 :=
    h.pull (g := Prod.fst) (f := fun z => z.1.2)
      (Eventually.of_forall fun _ => contDiffAt_fst)
      (Eventually.of_forall fun _ => contDiff_fst.snd.contDiffAt)
      (fun ξ g => (hf ξ g).elim)
  obtain ⟨r, e, J⟩ := (small_pos.and j.small_box).exists
  obtain ⟨φ, t, -, m⟩ := exists_test_density (Metric.closedBall_mem_nhds (0 : ℝ) e)
  have H := (J.mono Metric.ball_subset_closedBall Set.Subset.rfl).family
  have eq (c : V) : probe (fun _ => c) φ = c := by
    rw [probe, integral_smul_const, m, one_smul]
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self e,
    (H.uniform t).congr Metric.isOpen_ball (fun i z _ => eq (seq (u i.1) i.2 z)), fun a z hz => ?_⟩
  exact converges_of_tendsto (((H.valid a hz).pair_tendsto t).congr
    (fun n => eq (seq (u a) n z)))

-- end internal

/-- No wavefront of the representatives iff they are uniformly smooth nearby. -/
theorem pwf_empty_iff (h : PWAt u p x) :
    (∀ ξ, ¬PWF u p x ξ) ↔ UniformAt (fun i : A × ℕ => seq (u i.1) i.2) (p, x) := /-impl-/ by
  refine ⟨fun hf => ?_, fun f _ => not_front_uniform h f⟩
  obtain ⟨_, o, m, b, -⟩ := regular h hf
  exact ⟨_, o.mem_nhds m, b⟩

/-- Uniformly smooth reading by limit in case of no representative wavefront. -/
theorem PWAt.uniform_wread (h : PWAt u p x) (hf : ∀ ξ, ¬PWF u p x ξ) :
    UniformAt (fun a => wread (u a)) (p, x) := /-impl-/ by
  obtain ⟨_, o, m, b, c⟩ := regular h hf
  exact ⟨_, o.mem_nhds m, (b.limit o c).1⟩

theorem PWAt.tendsto (h : PWAt u p x) (hf : ∀ ξ, ¬PWF u p x ξ) (a : A) :
    Tendsto (seq (u a (p, x))) atTop (𝓝 (wread (u a) (p, x))) := /-impl-/ by
  obtain ⟨_, -, m, -, c⟩ := regular h hf
  exact c a _ m

theorem PWAt.tendsto_pds (h : PWAt u p x) (hf : ∀ ξ, ¬PWF u p x ξ)
    (a : A) (w : List (κ ⊕ ι)) :
    Tendsto (seq (StableAttractors.pds w (u a) (p, x))) atTop (𝓝 (StableAttractors.pds w (wread (u a)) (p, x))) := /-impl-/ by
  obtain ⟨_, o, m, b, c⟩ := regular h hf
  exact ((b.limit o c).2 a _ m w).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- In case of no representative wavefront the reading also gives the right distribution (locally). -/
theorem PWAt.eq_wread (h : PWAt u p x) (hf : ∀ ξ, ¬PWF u p x ξ) :
    PWEq u (fun a => wread (@u a)) p x := /-impl-/ by
  obtain ⟨S, o, m, b, c⟩ := regular h hf
  have j := (h.uniform_wread hf).pwAt
  refine ⟨h, j, ?_⟩
  obtain ⟨r, e, sub⟩ := (small_pos.and (Internal.small_prod (o.mem_nhds m))).exists
  obtain ⟨C, B⟩ := b.bd ((isCompact_closedBall ..).prod (isCompact_closedBall ..)) sub []
  filter_upwards [h.near, j.near,
    prod_mem_nhds (Metric.closedBall_mem_nhds p e)
      (eventually_eventually_nhds.mpr (Metric.closedBall_mem_nhds x e))] with z H J hz a
  refine ⟨H.slice a, J.slice a, _, hz.2, fun φ t => ?_⟩
  rw [pair_fixed]
  refine wlim_eq (tendsto_integral_of_dominated_convergence
    (F := fun n y => φ y • seq (u a) n (z.1, y))
    (f := fun y => φ y • wread (u a) (z.1, y)) _
    (fun n => ?_) (t.integrable.norm.mul_const C)
    (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_))
  · exact (t.smul_right fun y hy =>
      (b.smooth (a, n) (z.1, y) (sub ⟨hz.1, hy⟩)).right).integrable.aestronglyMeasurable
  · dsimp
    by_cases h : φ y = 0
    · simp [h]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (B (a, n) _ ⟨hz.1, t.mem h⟩) (norm_nonneg _)
  · by_cases h : φ y = 0
    · simp [h]
    exact tendsto_const_nhds.smul (c a _ (sub ⟨hz.1, t.mem h⟩))

/-- No intrinsic wavefront iff locally equivalent to a uniformly smooth family. -/
theorem ipwf_empty_iff (h : PWAt u p x) :
    (∀ ξ, ¬IPWF u p x ξ) ↔
      ∃ f, UniformAt f (p, x) ∧ PWEq u (fun a => f a) p x := /-impl-/ by
  constructor
  · intro hf
    obtain ⟨v, e, b⟩ := exists_good h
    have g ξ : ¬PWF v p x ξ := (b ξ).not.mpr (hf ξ)
    exact ⟨_, e.right.uniform_wread g, e.trans (e.right.eq_wread g)⟩
  · rintro ⟨_, f, e⟩ ξ
    exact e.ipwf.not.mpr f.not_front

end

/-! ### Single weak representatives -/

variable {u v : 𝒲 (E → V)} {x : E}

section
variable {F j : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FDReal F]
  [Axes F j] [Fintype j]
  [MeasureSpace F] [BorelSpace F] [IsAxesVolume F]
include j
variable {y η : F} {f : F → E}

-- begin internal

private theorem snd_comp (hf : ∀ᶠ z in 𝓝 y, CAt ⊤ f z) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), y), CAt ⊤ (fun z => f z.2) z :=
  (continuousAt_snd.tendsto.eventually hf).mono fun z c => c.comp z contDiffAt_snd

-- end internal

theorem WAt.pull (h : WAt u (f y)) (hf : ∀ᶠ z in 𝓝 y, CAt ⊤ f z)
    (hn : ∀ ξ, WF u (f y) ξ → Axes.tr (fderiv ℝ f y) ξ ≠ 0) :
    WAt (fun z => u (f z)) y := /-impl-/
  (pull_same h.dummy (snd_comp hf) hn).slice ()

theorem WEq.pull (h : WEq u v (f y)) (hf : ∀ᶠ z in 𝓝 y, CAt ⊤ f z)
    (hu : ∀ ξ, WF u (f y) ξ → Axes.tr (fderiv ℝ f y) ξ ≠ 0)
    (hv : ∀ ξ, WF v (f y) ξ → Axes.tr (fderiv ℝ f y) ξ ≠ 0) :
    WEq (fun z => u (f z)) (fun z => v (f z)) y := /-impl-/
  (eq_pull_same h.dummy (snd_comp hf) hu hv).slice ()

theorem WF.of_pull (h : WF (fun z => u (f z)) y η)
    (hu : WAt u (f y)) (hf : ∀ᶠ z in 𝓝 y, CAt ⊤ f z)
    (hn : ∀ ξ, WF u (f y) ξ → Axes.tr (fderiv ℝ f y) ξ ≠ 0) :
    ∃ ξ, WF u (f y) ξ ∧ η = Axes.tr (fderiv ℝ f y) ξ := /-impl-/
  Front.of_pull (g := id) (u := dummy u) (f := fun z => f z.2) h hu.dummy
    (Eventually.of_forall fun _ => contDiffAt_id) (snd_comp hf) hn

end

-- begin internal

omit ι in
private theorem comp_uniform
    {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
      [Axes P κ] [Fintype κ]
    {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
      [Axes Q τ] [Fintype τ]
    {A B : Type} {f : A → P → V} {g : Q → P} {q : Q}
    (h : UniformAt f (g q)) (hg : ContDiff ℝ ∞ g) (i : B → A) :
    UniformAt (fun b z => f (i b) (g z)) q := by
  obtain ⟨s, m, H⟩ := h
  exact ⟨_, hg.continuous.continuousAt (interior_mem_nhds.mpr m),
    ((H.mono interior_subset).reindex i).comp isOpen_interior
      (fun _ _ => hg.contDiffAt) (fun _ hz => hz)⟩

-- end internal

theorem wf_empty_iff (h : WAt u x) :
    (∀ ξ, ¬WF u x ξ) ↔ UniformAt (seq u) x := /-impl-/ by
  unfold WF
  rw [pwf_empty_iff h.dummy]
  exact ⟨fun b => comp_uniform b (contDiff_const.prodMk contDiff_id) (fun n => ((), n)),
    fun b => comp_uniform (q := ((0 : ℝ), x)) (f := seq u) b contDiff_snd Prod.snd⟩

theorem WAt.smooth_wread (h : WAt u x) (hf : ∀ ξ, ¬WF u x ξ) :
    CAt ⊤ (wread u) x := /-impl-/ by
  obtain ⟨_, m, b⟩ := h.dummy.uniform_wread hf
  exact (b.smooth () _ (mem_of_mem_nhds m)).right

theorem WAt.tendsto (h : WAt u x) (hf : ∀ ξ, ¬WF u x ξ) :
    Tendsto (seq (u x)) atTop (𝓝 (wread u x)) := /-impl-/
  h.dummy.tendsto hf ()

theorem WAt.tendsto_pds (h : WAt u x) (hf : ∀ ξ, ¬WF u x ξ) (w : List ι) :
    Tendsto (seq (StableAttractors.pds w u x)) atTop (𝓝 (StableAttractors.pds w (wread u) x)) := /-impl-/ by
  obtain ⟨_, m, b⟩ := h.dummy.uniform_wread hf
  have c := h.dummy.tendsto_pds hf () (w.map Sum.inr)
  rw [← pds_right w ((b.smooth () _ (mem_of_mem_nhds m)).lower le_top)] at c
  refine c.congr (fun n => ?_)
  let : Tick := ⟨n⟩
  exact (pds_right w ((h.dummy.smooth ()).lower le_top)).symm

theorem WAt.eq_wread (h : WAt u x) (hf : ∀ ξ, ¬WF u x ξ) :
    WEq u (wread @u) x := /-impl-/
  (h.dummy.eq_wread hf).slice ()

theorem iwf_empty_iff (h : WAt u x) :
    (∀ ξ, ¬IWF u x ξ) ↔ ∃ f : E → V, WEq u f x := /-impl-/ by
  constructor
  · intro hf
    obtain ⟨f, -, e⟩ := (ipwf_empty_iff h.dummy).mp hf
    exact ⟨fun x => f () (0, x), e.slice ()⟩
  · rintro ⟨f, e⟩ ξ
    apply e.iwf.not.mpr
    intro g
    obtain ⟨D, m, v⟩ := e.right
    have b : UniformAt (seq f) x := ⟨D, m, uniform_fixed (@v.smooth ⟨0⟩)⟩
    exact (wf_empty_iff e.right).mpr b ξ (g.rep e.right.dummy)

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FDReal V]
variable {Q τ : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FDReal Q]
  [Axes Q τ] [Fintype τ]
include τ

/-- Oscillatory test estimate for a single distribution, complex version. -/
theorem rapid_cPair {u : 𝒲 (E → V)} {x ξ : E} {ψ : Q × E → ℝ} {q : Q}
    (hu : WAt u x)
    (hs : ∀ᶠ z in 𝓝 (q, x), CAt ⊤ ψ z)
    (hg : Axes.tr (fderiv ℝ (fun y => ψ (q, y)) x) 1 = ξ)
    (hn : ξ ≠ 0) (hf : ¬IWF u x ξ) :
    ∃ D ∈ 𝓝 x, ∃ S ∈ 𝓝 q, ∀ n : ℕ, ∃ (m : ℕ) (C : ℝ),
      ∀ (φ : E → ℂ), Test D φ → ∀ B, CBd m φ B →
        ∀ q' ∈ S, ∀ k : ℝ,
          (1 + |k|)^n * ‖cPair u
            (fun y => φ y * Complex.exp (Complex.I * ↑(k * ψ (q', y))))‖ ≤ C * B := /-impl-/ by
  obtain ⟨U, p, D, mD, S, mS, b⟩ := rapid_phase hu.dummy hs hg hn hf
  obtain ⟨G, mG, v⟩ := hu
  obtain ⟨T, mT, F, mF, s⟩ := mem_nhds_prod_iff.mp hs
  refine ⟨_, inter_mem (inter_mem mD mF) mG, _, inter_mem mS mT, fun n => ?_⟩
  obtain ⟨m, C, h⟩ := b n
  refine ⟨m, 4*C, fun φ t B cb q hq k => ?_⟩
  -- Reduce complex exponential to cosine with two different shifts,
  -- and complex amplitude to real amplitudes.
  let w (r : ℝ) := modulate (fun y => ψ (q, y)) φ k r
  have tw r : Test G (w r) :=
    (t.modulate (ψ := fun y => ψ (q, y)) (fun y hy =>
      (s (a := (q, y)) ⟨hq.2, hy.1.2⟩).right) k r).mono Set.inter_subset_right
  let R := (1+|k|)^n
  have part (r : ℝ) (L : ℂ →L[ℝ] ℝ) (l : ∀ z, ‖L z‖ ≤ ‖z‖) :
      R * ‖pair u (fun y => L (w r y))‖ ≤ C * B := by
    have cb' : CBd m (fun y => L (φ y)) B := by
      refine ⟨L.contDiff.comp cb.reg, fun d hd y => ?_⟩
      rw [pds_clm L d (t.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      exact (l _).trans (cb.bound d hd y)
    simp only [w, modulate, map_smul, smul_eq_mul, mul_comm (Real.cos _)]
    exact h _ ((t.clm L).mono (fun _ hy => hy.1.1)) B cb' _ (mem_of_mem_nhds p)
      q hq.1 () k r 0
  have add {a b : V} {X : ℝ} (x : R * ‖a‖ ≤ X) (y : R * ‖b‖ ≤ X) :
      R * ‖a + Complex.I • b‖ ≤ X + X := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (show 0 ≤ R by unfold R; positivity)).trans ?_
    rw [mul_add, norm_smul, Complex.norm_I, one_mul]
    exact add_le_add x y
  have wt r : R * ‖cPair u (w r)‖ ≤ C * B + C * B := by
    rw [v.cPair_eq (tw r)]
    exact add (part r Complex.reCLM Complex.abs_re_le_norm)
      (part r Complex.imCLM Complex.abs_im_le_norm)
  have eq : (fun y => φ y * Complex.exp (Complex.I * ↑(k * ψ (q, y)))) =
      w 0 + Complex.I • w (-(π/2)) := by
    funext y
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    simp only [w, Pi.add_apply, Pi.smul_apply, modulate, add_zero, ← sub_eq_add_neg,
      Real.cos_sub_pi_div_two, Complex.real_smul, Complex.ofReal_cos,
      Complex.ofReal_sin, smul_eq_mul]
    ring
  have ti r : Test G (Complex.I • w r) :=
    (tw r).clm (Complex.I • ContinuousLinearMap.id ℝ ℂ)
  rw [eq, v.cPair_linear.add (tw _) (ti _), v.cPair_test_smul (tw _)]
  exact (add (wt _) (wt _)).trans_eq (by ring)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak
