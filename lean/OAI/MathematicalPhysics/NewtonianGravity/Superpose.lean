module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth superposition on spaces of continuous functions

* `OAI.MathematicalPhysics.NewtonianGravity.Superpose.contDiffAt`: pointwise superposition is smooth if the function being
  composed is smooth locally at the values of the input. Includes the analytic case.
  `OAI.MathematicalPhysics.NewtonianGravity.Superpose.hasFDerivAt` identifies the derivative.
* `OAI.MathematicalPhysics.NewtonianGravity.Superpose.exists_param`: parameters variant.
* `OAI.MathematicalPhysics.NewtonianGravity.exists_implicit`: convenience wrapper for implicit functions in any Banach spaces.

For finite smoothness we identify the derivative by a uniform mean value estimate
and then induct. For analyticity we lift the power series (case of constant input),
then localize a general input by continuous cutoff functions and glue.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

public section

open Filter Set
open scoped Topology ContDiff

noncomputable section

universe v w
variable {𝕜 K : Type*} {E : Type v} {F : Type w} [TopologicalSpace K]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section

variable [CompactSpace K]

namespace ContinuousMap
open _root_.ContinuousMap

/-- Pointwise application of continuous linear maps. -/
def clmApplyL : C(K, E →L[𝕜] F) →L[𝕜] C(K, E) →L[𝕜] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜
      (fun (p : C(K, E →L[𝕜] F)) (v : C(K, E)) =>
        (⟨fun x => p x (v x), p.continuous.clm_apply v.continuous⟩ : C(K, F)))
      (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp)) 1 fun p v => by
      rw [one_mul]
      exact (norm_le _ (show 0 ≤ ‖p‖ * ‖v‖ by positivity)).2 fun x =>
        ((p x).le_opNorm (v x)).trans (mul_le_mul (p.norm_coe_le_norm x) (v.norm_coe_le_norm x)
          (norm_nonneg _) (norm_nonneg p))

/-- Pointwise application of continuous linear maps. -/
@[expose]
def clmApply (p : C(K, E →L[𝕜] F)) : C(K, E) →L[𝕜] C(K, F) := clmApplyL p

@[simp]
theorem clmApply_apply (p : C(K, E →L[𝕜] F)) (v : C(K, E)) (x : K) :
    (ContinuousMap.clmApply p) v x = p x (v x) := by unfold clmApply; exact Eq.refl _

end ContinuousMap

end

section

open Classical in
/-- Pointwise superposition by a (possibly only locally continuous) function. -/
def superpose (K : Type*) [TopologicalSpace K] (f : E → F) (u : C(K, E)) : C(K, F) :=
  if h : Continuous (f ∘ u) then ⟨_, h⟩ else 0

variable {f : E → F} {u : C(K, E)}

theorem superpose_apply (h : ∀ x, ContinuousAt f (u x)) (x : K) :
    superpose K f u x = f (u x) := by
  have hc : Continuous (f ∘ u) :=
    continuous_iff_continuousAt.mpr fun x => (h x).comp u.continuous.continuousAt
  rw [superpose, dite_eq_left hc]
  rfl

namespace Superpose

variable [CompactSpace K]

open Metric

private theorem tube {P : E → E → Prop} (h : ∀ x, ∀ᶠ p in 𝓝 (u x, u x), P p.1 p.2) :
    ∃ δ > 0, ∀ x, ∀ y ∈ ball (u x) δ, P (u x) y := by
  let S := interior {p : K × E | P (u p.1) (p.2 + u p.1)}
  have hs : univ ×ˢ {(0 : E)} ⊆ S := by
    rintro ⟨x, y⟩ ⟨-, hy⟩
    obtain rfl : y = 0 := hy
    have hc : Continuous (fun p : K × E => (u p.1, p.2 + u p.1)) := by fun_prop
    refine mem_interior_iff_mem_nhds.mpr ((hc.tendsto (x, 0)).eventually
      (p := fun (p : E × E) => P p.1 p.2) ?_)
    simpa using h x
  obtain ⟨_, _, _, o, i, j, k⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior hs
  obtain ⟨δ, hδ, sub⟩ := isOpen_iff.mp o 0 (j rfl)
  refine ⟨δ, hδ, fun x y hy => ?_⟩
  have hxy : (x, y - u x) ∈ S := k ⟨i trivial, sub (by simpa [mem_ball, dist_eq_norm] using hy)⟩
  simpa using interior_subset hxy

theorem eventually {P : E → Prop} (h : ∀ x, ∀ᶠ y in 𝓝 (u x), P y) :
    ∀ᶠ v in 𝓝 u, ∀ x, P (v x) := by
  obtain ⟨δ, hδ, H⟩ := tube (u := u) (P := fun _ y => P y) fun x =>
    continuousAt_snd.eventually (h x)
  filter_upwards [ball_mem_nhds u hδ] with v hv x
  exact H x _ ((ContinuousMap.dist_lt_iff hδ).mp hv x)

theorem continuousAt (h : ∀ x, ∀ᶠ y in 𝓝 (u x), ContinuousAt f y) :
    ContinuousAt (superpose K f) u := by
  have hu := fun x => (h x).self_of_nhds
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := tube (u := u) (P := fun x y => ‖f y - f x‖ < ε) fun x =>
    (ContinuousAt.norm (ContinuousAt.sub
      ((hu x).comp (x := (u x, u x)) (f := Prod.snd) continuousAt_snd)
      ((hu x).comp (x := (u x, u x)) (f := Prod.fst) continuousAt_fst))).eventually
        (gt_mem_nhds (by simpa [Function.comp_def]))
  filter_upwards [ball_mem_nhds u hδ, eventually h] with v hv hv'
  refine (ContinuousMap.dist_lt_iff hε).mpr fun x => ?_
  rw [superpose_apply hu, superpose_apply hv', dist_eq_norm]
  exact H x _ ((ContinuousMap.dist_lt_iff hδ).mp hv x)

theorem hasFDerivAt (h : ∀ x, ContDiffAt 𝕜 1 f (u x)) :
    HasFDerivAt (superpose K f) (ContinuousMap.clmApply (superpose K (fderiv 𝕜 f) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc := fun x => (h x).continuousAt_fderiv one_ne_zero
  obtain ⟨δ, hδ, H⟩ := tube (u := u) (P := fun x y =>
    DifferentiableAt 𝕜 f y ∧ ‖fderiv 𝕜 f y - fderiv 𝕜 f x‖ < ε) fun x =>
      (continuousAt_snd.eventually (((h x).eventually (by decide)).mono fun _ hy =>
        hy.differentiableAt one_ne_zero)).and
        ((ContinuousAt.norm (ContinuousAt.sub
          ((hc x).comp (x := (u x, u x)) (f := Prod.snd) continuousAt_snd)
          ((hc x).comp (x := (u x, u x)) (f := Prod.fst) continuousAt_fst))).eventually
            (gt_mem_nhds (by simpa [Function.comp_def])))
  filter_upwards [ball_mem_nhds u hδ] with v hv
  have hv' := (ContinuousMap.dist_lt_iff hδ).mp hv
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
  simp only [ContinuousMap.sub_apply, superpose_apply (fun x => (h x).continuousAt),
    superpose_apply (fun x => (H x _ (hv' x)).1.continuousAt),
    ContinuousMap.clmApply_apply, superpose_apply hc]
  exact ((convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (H x y hy).1) (fun y hy => (H x y hy).2.le)
    (mem_ball_self hδ) (hv' x)).trans
    (mul_le_mul_of_nonneg_left ((v - u).norm_coe_le_norm x) hε.le)

private theorem base (h : ∀ x, ContDiffAt 𝕜 0 f (u x)) :
    ContDiffAt 𝕜 0 (superpose K f) u := by
  refine contDiffAt_zero.mpr ⟨_, eventually fun x => (h x).eventually (by decide),
    fun v hv => (continuousAt ?_).continuousWithinAt⟩
  exact fun x => ((hv x).eventually (by decide)).mono fun _ hy => hy.continuousAt

private theorem via {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {n : ℕ} {g : E → G} {a : E} (L : G →L[𝕜] (E →L[𝕜] F))
    (h : ∀ᶠ x in 𝓝 a, HasFDerivAt f (L (g x)) x) (hg : ContDiffAt 𝕜 n g a) :
    ContDiffAt 𝕜 (n + 1) f a :=
  contDiffAt_succ_iff_hasFDerivAt.mpr ⟨L ∘ g, ⟨_, h, fun _ => id⟩,
    L.contDiff.contDiffAt.comp a hg⟩

private theorem step {n : ℕ} (ih :
      (∀ x, ContDiffAt 𝕜 n (fderiv 𝕜 f) (u x)) →
      ContDiffAt 𝕜 n (superpose K (fderiv 𝕜 f)) u)
    (h : ∀ x, ContDiffAt 𝕜 (n + 1) f (u x)) :
    ContDiffAt 𝕜 (n + 1) (superpose K f) u := by
  have h1 (x) : ContDiffAt 𝕜 1 f (u x) := (h x).of_le le_add_self
  refine via ContinuousMap.clmApplyL ?_ (ih fun x => (h x).fderiv_right le_rfl)
  filter_upwards [eventually (u := u) fun x => (h1 x).eventually (by decide)] with v hv
  change HasFDerivAt (superpose K f) (ContinuousMap.clmApply ((superpose K (fderiv 𝕜 f)) v)) v
  exact hasFDerivAt hv

private theorem aux {G : Type (max v w)} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {g : E → G} {n : ℕ} (h : ∀ x, ContDiffAt 𝕜 n g (u x)) :
    ContDiffAt 𝕜 n (superpose K g) u := by
  induction n generalizing G with
  | zero => exact base h
  | succ n ih => exact step (fun hh => ih hh) h

theorem contDiffAt_nat {n : ℕ} (h : ∀ x, ContDiffAt 𝕜 n f (u x)) :
    ContDiffAt 𝕜 n (superpose K f) u := by
  cases n with
  | zero => exact base h
  | succ n => exact step aux h

open _root_.ContinuousMap

private def lift (p : FormalMultilinearSeries 𝕜 E F) :
    FormalMultilinearSeries 𝕜 C(K, E) C(K, F) := fun n =>
  { toFun := fun v => ⟨fun x => p n (fun i => v i x), by fun_prop⟩
    map_update_add' := by
      intro _ v i a b
      ext x
      exact ((p n).compContinuousLinearMap (fun _ => evalCLM 𝕜 x)).map_update_add v i a b
    map_update_smul' := by
      intro _ v i c a
      ext x
      exact ((p n).compContinuousLinearMap (fun _ => evalCLM 𝕜 x)).map_update_smul v i c a
    cont := by
      refine continuous_of_continuous_uncurry _ ?_
      change Continuous (fun p' : (Fin n → C(K, E)) × K => p n (fun i => p'.1 i p'.2))
      fun_prop }

private theorem norm_lift_le (p : FormalMultilinearSeries 𝕜 E F) (n : ℕ) :
    ‖lift (K := K) p n‖ ≤ ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  have hi i := norm_nonneg (v i)
  refine (norm_le _ ?_).mpr fun x => ?_
  · exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => hi i)
  · exact ((p n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) fun i _ => (v i).norm_coe_le_norm x) (norm_nonneg _))

variable [CompleteSpace F]

theorem analyticAt_constMap {a : E} (ha : AnalyticAt 𝕜 f a) :
    AnalyticAt 𝕜 (superpose K f) (const K a) := by
  obtain ⟨p, r, h⟩ := ha
  let q := lift (K := K) p
  have hr : r ≤ q.radius :=
    h.r_le.trans (FormalMultilinearSeries.radius_le_of_le (norm_lift_le p))
  refine ⟨q, r, hr, h.r_pos, fun {v} hv => ?_⟩
  have hs := q.hasSum (x := v) (lt_of_lt_of_le hv hr)
  have he (x : K) : q.sum v x = f (a + v x) := by
    have hx : v x ∈ eball 0 r := by
      simp only [mem_eball, edist_dist, dist_zero_right] at *
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (v.norm_coe_le_norm x)) hv
    exact ((evalCLM 𝕜 x).hasSum hs).unique (h.hasSum hx)
  have hc : Continuous (f ∘ ⇑(const K a + v)) :=
    (q.sum v).continuous.congr fun x => he x
  have e : q.sum v = superpose K f (const K a + v) := by
    rw [superpose, dite_eq_left hc]
    ext x
    exact he x
  rwa [← e]

omit [CompleteSpace F] in
private theorem weight {g : C(K, E) → C(K, F)} (h : AnalyticAt 𝕜 g u) (w : C(K, 𝕜)) :
    AnalyticAt 𝕜 (fun v => w • g v) u := by
  let L : C(K, F) →L[𝕜] C(K, F) :=
    ContinuousMap.clmApply ⟨fun x => w x • .id 𝕜 F, by fun_prop⟩
  exact (L.analyticAt _).comp h

omit [CompactSpace K] [NormedSpace 𝕜 E] in
private theorem cutoff (u : C(K, E)) (x : K) {r : ℝ} (hr : 0 < r) :
    ∃ w : C(K, 𝕜), (∀ y, ‖w y‖ ≤ 1) ∧
      (∀ y, w y ≠ 0 → u y ∈ ball (u x) r) ∧ (∀ y, u y ∈ ball (u x) (r / 2) → w y = 1) := by
  let w (y : K) := min 1 (max 0 ((r - dist (u y) (u x)) / (r / 2)))
  refine ⟨⟨fun y => RCLike.ofReal (w y), by unfold w; fun_prop⟩, fun y => ?_,
    fun y h => ?_, fun y h => ?_⟩
  · simp [w, abs_le]
  · by_contra! hn
    apply h
    rw [mem_ball, not_lt] at hn
    simp [w, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (half_pos hr).le)]
  · rw [mem_ball] at h
    have : w y = 1 :=
      min_eq_left (le_max_of_le_right ((le_div_iff₀ (half_pos hr)).mpr (by linarith)))
    simp [this]

-- Localize to a region where the constant-input result applies.
private theorem loc (h : ∀ y, AnalyticAt 𝕜 f (u y)) (x : K) :
    ∃ w : C(K, 𝕜), (∀ᶠ y in 𝓝 x, w y = 1) ∧
      AnalyticAt 𝕜 (fun v => w • superpose K f v) u := by
  let a := const K (u x)
  obtain ⟨r, hr, H⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ v in 𝓝 a, AnalyticAt 𝕜 (superpose K f) v ∧
      ∀ y, ContinuousAt f (v y) from
    (analyticAt_constMap (h x)).eventually_analyticAt.and
      (eventually fun _ => (h x).eventually_analyticAt.mono fun _ => AnalyticAt.continuousAt))
  obtain ⟨b, b1, b2, b3⟩ := cutoff (𝕜 := 𝕜) u x hr
  obtain ⟨w, _, w2, w3⟩ := cutoff (𝕜 := 𝕜) u x (half_pos hr)
  let d := b • (u - a) + a
  let g (v) := v - u + d
  have hu : g u ∈ ball a r := by
    rw [show g u = d by simp [g], mem_ball, ContinuousMap.dist_lt_iff hr]
    intro y
    rw [ContinuousMap.add_apply, dist_eq_norm, add_sub_cancel_right, smul_apply',
      ContinuousMap.sub_apply, norm_smul]
    by_cases hy : b y = 0
    · simpa [hy]
    · rw [← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg (b1 y)).trans_lt (b2 y hy)
  have hg : AnalyticAt 𝕜 g u :=
    (analyticAt_id.sub analyticAt_const).add analyticAt_const
  refine ⟨w, (u.continuous.continuousAt.eventually
    (ball_mem_nhds _ (half_pos (half_pos hr)))).mono w3,
    (weight (((H hu).1).comp hg) w).congr ?_⟩
  have hc := eventually (u := u) fun y =>
    (h y).eventually_analyticAt.mono fun _ => AnalyticAt.continuousAt
  filter_upwards [hg.continuousAt.eventually (isOpen_ball.mem_nhds hu), hc] with v hv hv'
  ext y
  simp only [Function.comp_apply, smul_apply', superpose_apply (H hv).2, superpose_apply hv']
  by_cases hy : w y = 0
  · simp [hy]
  simp [g, d, smul_apply', b3 y (w2 y hy)]

theorem analyticAt (h : ∀ x, AnalyticAt 𝕜 f (u x)) :
    AnalyticAt 𝕜 (superpose K f) u := by
  -- Glue weights by w ∪ w' = w + w' - w*w'.
  let P (s : Set K) := ∃ w : C(K, 𝕜), (∀ x ∈ s, w x = 1) ∧
    AnalyticAt 𝕜 (fun v => w • superpose K f v) u
  suffices P univ by
    obtain ⟨w, hw, h⟩ := this
    have : w = 1 := by ext x; exact hw x trivial
    simpa [this] using h
  refine isCompact_univ.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp, by simp only [zero_smul]; exact analyticAt_const⟩
  · rintro _ _ h ⟨w, hw, H⟩
    exact ⟨w, fun x hx => hw x (h hx), H⟩
  · rintro _ _ ⟨w, hw, H⟩ ⟨w', hw', H'⟩
    refine ⟨w + w' - w * w', ?_, ?_⟩
    · rintro x (hx | hx)
      · simp [hw x hx]
      · simp [hw' x hx]
    · simp only [sub_smul, add_smul, mul_smul]
      exact (H.add H').sub (weight H' w)
  · intro x _
    obtain ⟨w, hw, H⟩ := loc h x
    exact ⟨{y | w y = 1}, mem_nhdsWithin_of_mem_nhds hw, w, fun _ => id, H⟩

/-- Superposition preserves smoothness (and analyticity), assuming smoothness only
pointwise locally at values of the base continuous map. -/
theorem contDiffAt {n : ℕ∞ω} (h : ∀ x, ContDiffAt 𝕜 n f (u x)) :
    ContDiffAt 𝕜 n (superpose K f) u := by
  induction n with
  | top => exact (analyticAt fun x => (h x).analyticAt).contDiffAt
  | coe n =>
    induction n with
    | top => exact contDiffAt_infty.mpr fun k => contDiffAt_nat fun x =>
        contDiffAt_infty.mp (h x) k
    | coe k => exact contDiffAt_nat h

end Superpose

end

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] {n : ℕ∞ω}

section
variable [CompactSpace K]
open _root_.ContinuousMap

variable (𝕜) in
/-- Pairing of continuous maps, continuous linear in the pair of maps. -/
@[expose]
def ContinuousMap.prodMkL : C(K, E) × C(K, F) →L[𝕜] C(K, E × F) where
  toFun p := p.1.prodMk p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    refine continuous_of_continuous_uncurry _ ?_
    change Continuous (fun p : (C(K, E) × C(K, F)) × K => (p.1.1 p.2, p.1.2 p.2))
    fun_prop

@[fun_prop]
theorem ContDiffAt.cprodMk {g : G → C(K, E)} {h : G → C(K, F)} {a : G}
    (hg : ContDiffAt 𝕜 n g a) (hh : ContDiffAt 𝕜 n h a) :
    ContDiffAt 𝕜 n (fun x => (g x).prodMk (h x)) a :=
  (ContinuousMap.prodMkL 𝕜 (E := E) (F := F) (K := K)).contDiff.contDiffAt.comp a (hg.prodMk hh)

@[fun_prop]
theorem ContDiffAt.cconst {g : G → E} {a : G} (hg : ContDiffAt 𝕜 n g a) :
    ContDiffAt 𝕜 n (fun x => ContinuousMap.const K (g x)) a :=
  (ContinuousLinearMap.const 𝕜 K (M := E)).contDiff.contDiffAt.comp a hg

namespace Superpose

/-- Path lifting in parameters. -/
theorem exists_param [CompleteSpace F]
    {f : G × E → F} {u : C(K, E)} {a : G} (h : ∀ y, ContDiffAt 𝕜 n f (a, u y)) :
    ∃ g : G → C(K, F), ContDiffAt 𝕜 n g a ∧ ∀ᶠ x in 𝓝 a, ∀ y, g x y = f (x, u y) := by
  let p (x : G) := (const K x).prodMk u
  have hp : ContDiffAt 𝕜 n p a := ContDiffAt.cprodMk (ContDiffAt.cconst contDiffAt_id) contDiffAt_const
  refine ⟨superpose K f ∘ p, (contDiffAt (u := p a) h).comp a hp, ?_⟩
  have he := eventually (u := p a) fun y =>
    (((h y).of_le (show 0 ≤ n by exact bot_le)).eventually (by decide)).mono fun _ =>
      ContDiffAt.continuousAt
  filter_upwards [hp.continuousAt.eventually he] with x hx y
  exact superpose_apply hx y

end Superpose
end

/-- Local implicit function theorem, existential form. -/
theorem exists_implicit [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {f : G × E → F} {x : G} {y : E} (hf : ContDiffAt 𝕜 n f (x, y)) (hn : n ≠ 0)
    (h0 : f (x, y) = 0) (h : (fderiv 𝕜 (fun b => f (x, b)) y).IsInvertible) :
    ∃ g : G → E, g x = y ∧ ContDiffAt 𝕜 n g x ∧ (∀ᶠ a in 𝓝 x, f (a, g a) = 0) ∧
      ∀ᶠ p in 𝓝 (x, y), f p = 0 ↔ g p.1 = p.2 := by
  have hy : HasFDerivAt (fun b => f (x, b))
      (fderiv 𝕜 f (x, y) ∘L .inr 𝕜 G E) y :=
    (hf.differentiableAt hn).hasFDerivAt.comp (f := fun b => (x, b)) y
      ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))
  rw [hy.fderiv] at h
  rw [← h0]
  exact ⟨_, hf.implicitFunction_apply_self hn h, hf.contDiffAt_implicitFunction hn h,
    hf.eventually_apply_implicitFunction hn h, hf.eventually_apply_eq_iff_implicitFunction hn h⟩

end

end

end OAI.MathematicalPhysics.NewtonianGravity
