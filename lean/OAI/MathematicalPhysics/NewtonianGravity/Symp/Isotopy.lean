module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.ApproxDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Generate
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches
import OAI.MathematicalPhysics.NewtonianGravity.Poincare
import OAI.MathematicalPhysics.NewtonianGravity.IntegralConv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

noncomputable section

open ContinuousLinearMap
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed Topology

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

open Set Filter Function Metric
open scoped ContDiff

/-!
## Smooth approximation by polynomials

Approximate a smooth compactly supported function by convolution. Start with
shrinking bumps; approximate them on growing balls by polynomial kernels. For
any continuous compactly supported target this still gives convergence locally
uniformly. For a smooth target we apply this also to its derivatives.
-/

section

open MeasureTheory
open scoped Convolution

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem exists_poly (K : Set E) (hk : IsCompact K) (f : E → ℝ) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : E → ℝ, (∃ k, IsPoly k p) ∧ ∀ x ∈ K, ‖p x - f x‖ ≤ ε := by
  let A : Subalgebra ℝ C(E, ℝ) := {
    carrier := {p | ∃ k, IsPoly k (p : E → ℝ)}
    add_mem' := by
      rintro _ _ ⟨k, hp⟩ ⟨l, hq⟩
      exact ⟨_, (hp.mono (le_max_left ..)).add (hq.mono (le_max_right ..))⟩
    mul_mem' := by
      rintro _ _ ⟨_, hp⟩ ⟨_, hq⟩
      exact ⟨_, hp.mul hq⟩
    algebraMap_mem' := fun c => ⟨0, IsPoly.const c⟩
  }
  have hs : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨a, ha⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hxy
    exact ⟨a, ⟨⟨a, a.continuous⟩, ⟨1, IsPoly.linear a⟩, rfl⟩, ha⟩
  obtain ⟨p, hp, h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hs ⟨f, hf⟩ hk hε
  exact ⟨p, hp, fun _ hx => (h _ hx).le⟩

section
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

def smoothWith (p : E → ℝ) (g : E → F) : E → F :=
  p ⋆[lsmul ℝ ℝ, μ] g

omit [FiniteDimensional ℝ F] in
theorem smoothWith_eq (p : E → ℝ) (g : E → F) (x : E) :
    smoothWith μ p g x = ∫ t, p (x - t) • g t ∂μ := by
  rw [smoothWith, ← convolution_flip, convolution_def]
  rfl

omit [FiniteDimensional ℝ F] in
theorem smoothWith_integrable {p : E → ℝ} {g : E → F}
    (hp : Continuous p) (hg : Continuous g) (hs : HasCompactSupport g) (x : E) :
    Integrable (fun t => p (x - t) • g t) μ :=
  hs.convolutionExists_left (lsmul ℝ ℝ).flip hg hp.locallyIntegrable x

omit [FiniteDimensional ℝ F] in
theorem smoothWith_dist {p q : E → ℝ} {g : E → F}
    (hp : Continuous p) (hq : Continuous q) (hg : Continuous g) (hs : HasCompactSupport g)
    (x : E) (ε : ℝ)
    (h : ∀ t ∈ support g, ‖p (x - t) - q (x - t)‖ ≤ ε) :
    dist (smoothWith μ p g x) (smoothWith μ q g x) ≤ ε * ∫ t, ‖g t‖ ∂μ := by
  rw [dist_eq_norm, smoothWith_eq, smoothWith_eq,
    ← integral_sub (smoothWith_integrable μ hp hg hs x) (smoothWith_integrable μ hq hg hs x),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.integrable_of_hasCompactSupport hs).norm.const_mul _)
    (Eventually.of_forall fun t => ?_)
  rw [← sub_smul, norm_smul]
  by_cases h0 : g t = 0
  · rw [h0, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (h t h0) (norm_nonneg _)

structure Kernel (p : ℕ → E → ℝ) : Prop where
  continuous (n) : Continuous (p n)
  approx : ∃ φ : ℕ → ContDiffBump (0 : E), Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) ∧
    ∀ (n : ℕ) x, ‖x‖ ≤ n → ‖p n x - (φ n).normed μ x‖ ≤ (n + 1 : ℝ)⁻¹

variable {μ} {p : ℕ → E → ℝ}

theorem smoothWith_bump {ι : Type} {l : Filter ι} {k : ι → E}
    {φ : ι → ContDiffBump (0 : E)} {x : E}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {g : E → F} (hg : Continuous g) (hk : Tendsto k l (𝓝 x)) :
    Tendsto (fun i => smoothWith μ ((φ i).normed μ) g (k i)) l (𝓝 (g x)) := by
  unfold smoothWith
  have hc : Tendsto (uncurry (fun _ : ι => g)) (l ×ˢ 𝓝 x) (𝓝 (g x)) :=
    (hg.tendsto x).comp tendsto_snd
  have hb := ContDiffBump.convolution_tendsto_right (μ := μ) (g := fun _ => g) hφ
    (Eventually.of_forall fun _ => hg.aestronglyMeasurable) hc hk
  exact hb

theorem Kernel.tendsto (h : Kernel μ p) {g : E → F}
    (hg : Continuous g) (hs : HasCompactSupport g) (x : E) :
    Tendsto (fun z => smoothWith μ (p z.1) g z.2) (atTop ×ˢ 𝓝 x) (𝓝 (g x)) := by
  obtain ⟨φ, hφ, ha⟩ := h.approx
  let l : Filter (ℕ × E) := atTop ×ˢ 𝓝 x
  have hb : Tendsto (fun z => smoothWith μ ((φ z.1).normed μ) g z.2) l (𝓝 (g x)) :=
    smoothWith_bump (φ := fun z : ℕ × E => φ z.1) (hφ.comp tendsto_fst) hg tendsto_snd
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let C := ∫ t, ‖g t‖ ∂μ
  have he : Tendsto (fun z => (z.1 + 1 : ℝ)⁻¹ * C) l (𝓝 0) := by
    simpa only [Function.comp_apply, l, zero_mul] using ((ht.comp (tendsto_fst (g := 𝓝 x))).mul_const C)
  refine hb.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ he)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x 1).prod hs).exists_bound_of_continuousOn
    (continuous_fst.sub continuous_snd).continuousOn
  filter_upwards [tendsto_fst.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)),
    tendsto_snd.eventually (eventually_mem_set.mpr (closedBall_mem_nhds x zero_lt_one))]
    with z h1 h2
  rw [dist_comm]
  refine smoothWith_dist μ (h.continuous _) (ContDiffBump.continuous_normed ..)
    hg hs _ _ (fun t ht => ha _ _ ((hB (_, _) ⟨h2, subset_tsupport _ ht⟩).trans h1))

theorem Kernel.tendsto_iterated (h : Kernel μ p) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) (x : E) (n : ℕ) :
    Tendsto (fun z => iteratedFDeriv ℝ n (smoothWith μ (p z.1) g) z.2) (atTop ×ˢ 𝓝 x)
      (𝓝 (iteratedFDeriv ℝ n g x)) := by
  induction n generalizing F with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp
      (h.tendsto hg.continuous hs x)
  | succ n ih =>
    have hf (i : ℕ) :
        fderiv ℝ (smoothWith μ (p i) g) = smoothWith μ (p i) (fderiv ℝ g) := by
      funext y
      exact (hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
        (μ := μ) (h.continuous i).locallyIntegrable (hg.of_le (by decide)) y).fderiv
    simp_rw [iteratedFDeriv_succ_eq_comp_right, hf]
    exact ((continuousMultilinearCurryRightEquiv' ℝ n E F).symm.continuous.tendsto _).comp
      (ih (hg.fderiv_right (by simp)) (hs.fderiv ℝ))

theorem Kernel.conv (h : Kernel μ p) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    CConvOn ∞ atTop univ (fun n => smoothWith μ (p n) g) g :=
  fun _ _ => .of_pt (Eventually.of_forall fun _ => hg.contDiffAt)
    (Eventually.of_forall fun _ => (hs.contDiff_convolution_right _
      (h.continuous _).locallyIntegrable hg).contDiffAt)
    (Eventually.of_forall fun y n _ => h.tendsto_iterated hg hs y n)

end

/-- Integrating a family of polynomials. -/
theorem isPoly_integral {ι : Type} [MeasurableSpace ι] (μ : Measure ι)
    {k : ℕ} {f : ι → E → F}
    (h : ∀ i, IsPoly k (f i)) (hi : ∀ x, Integrable (fun i => f i x) μ) :
    IsPoly k (fun x => ∫ i, f i x ∂μ) := by
  let J (i) : Jet k E F := ⟨f i, h i⟩
  obtain ⟨n, s, -, A, hA⟩ := Jet.exists_samples (F := F) k zero_lt_one (0 : E)
  have hj : Integrable J μ := by
    rw [show J = fun i => A (fun a => f i (s a)) from funext fun i => (hA (J i)).symm]
    exact A.integrable_comp (integrable_pi_iff.mpr fun _ => hi _)
  rw [show (fun x => ∫ i, f i x ∂μ) = (∫ i, J i ∂μ : Jet k E F) from
    funext fun x => (Jet.evalL x).integral_comp_comm hj]
  exact Jet.poly _

section
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem poly_smoothWith {p : E → ℝ} {k : ℕ} (hp : IsPoly k p) {g : E → F}
    (hg : Continuous g) (hs : HasCompactSupport g) : IsPoly k (smoothWith μ p g) := by
  rw [funext (smoothWith_eq μ p g)]
  apply isPoly_integral μ (f := fun t x => p (x - t) • g t) _
    (smoothWith_integrable μ (hp.contDiff (m := ∞)).continuous hg hs)
  intro t
  simpa only [sub_eq_add_neg, add_comm (-t)] using (hp.translate (-t)).smul_const (g t)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem exists_kernel :
    ∃ p : ℕ → E → ℝ, (∀ n, ∃ k, IsPoly k (p n)) ∧ Kernel μ p := by
  let r (n : ℕ) := (n + 1 : ℝ)⁻¹
  have hr n : 0 < r n := by unfold r; positivity
  let φ (n) : ContDiffBump (0 : E) :=
    ⟨_, _, half_pos (hr n), half_lt_self (hr n)⟩
  choose p hp h using fun n : ℕ => exists_poly _ (isCompact_closedBall 0 n)
    ((φ n).normed μ) (ContDiffBump.continuous_normed ..) _ (hr n)
  refine ⟨p, hp, ?_, φ, ?_, ?_⟩
  · intro n
    obtain ⟨_, hn⟩ := hp n
    exact (hn.contDiff (m := ∞)).continuous
  · change Tendsto r atTop (𝓝 0)
    simpa only [r, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  · exact fun n x hx => h n x (mem_closedBall_zero_iff.mpr hx)

end

theorem exists_poly_conv {g : E → F} (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g) :
    ∃ f : ℕ → E → F, (∀ n, ∃ k, IsPoly k (f n)) ∧ CConvOn ∞ atTop univ f g := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨p, hp, h⟩ := exists_kernel μ
  refine ⟨_, ?_, h.conv hg hs⟩
  intro n
  obtain ⟨k, hk⟩ := hp n
  exact ⟨k, poly_smoothWith μ hk hg.continuous hs⟩

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem cConv_vel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ι : Type} {l : Filter ι} {a d : ι → ℝ}
    {p : ℝ → E → F} {x : E} {t : ℝ}
    (hp : ∀ᶠ z in 𝓝 (t, x), ContDiffAt ℝ ∞ (uncurry p) z)
    (ha : Tendsto a l (𝓝 t)) (hd : Tendsto d l (𝓝[≠] 0)) :
    CConv ∞ l x (fun j y => (d j)⁻¹ • (p (a j + d j) y - p (a j) y)) (vel p t) := by
  obtain ⟨hd, hn⟩ := tendsto_nhdsWithin_iff.mp hd
  refine ((cConv_fixed hp).slope (A := fun y => (t, y)) (by simp)
    ((cConv_const ha).prodMk cConv_id)
    (cConv_const (tendsto_const_nhds (x := ((1 : ℝ), (0 : E)))))
    (cConv_const hd) (tendsto_fst.eventually hn)).congr ?_ ?_
  · exact Eventually.of_forall fun _ => by
      rw [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, smul_zero, add_zero]
      rfl
  · exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hp).mono
      fun _ h => vel_eq (h.differentiableAt (by simp))

omit [FiniteDimensional ℝ E] in
theorem cConv_ham {ι : Type} {l : Filter ι} {x : E} {F : ι → E → ℝ} {H : E → ℝ}
    (Ω : Bil E) (h : CConv ∞ l x F H) :
    CConv ∞ l x (fun i => ham (fun _ => Ω) (F i)) (ham (fun _ => Ω) H) :=
  (h.fderiv (by simp)).clm Ω.inverse

theorem cConv_poisson {ι : Type} {l : Filter ι} {x : E}
    {F G : ι → E → ℝ} {H K : E → ℝ}
    (Ω : Bil E) (h : CConv ∞ l x F H) (k : CConv ∞ l x G K) :
    CConv ∞ l x (fun i => poisson (fun _ => Ω) (F i) (G i)) (poisson (fun _ => Ω) H K) :=
  (h.fderiv (by simp)).clm_apply (cConv_ham Ω k)

/-- Limit of velocities. -/
def VelocityLimit (Ω : Bil E) (S : Set (E → E)) (H : E → ℝ) : Prop :=
  ∃ F : ℕ → E → ℝ, (∀ n, Velocity Ω S (F n)) ∧ CConvOn ∞ atTop univ F H

variable {Ω : Bil E} {S : Set (E → E)} {H K : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem Velocity.toLimit (h : Velocity Ω S H) : VelocityLimit Ω S H :=
  ⟨fun _ => H, fun _ => h, fun _ _ =>
    cConv_fixed (Eventually.of_forall fun _ => h.smooth.contDiffAt)⟩

theorem Velocity.bracket_limit (h : Velocity Ω S H) (k : Velocity Ω S K)
    (ho : IsSymp Ω) (hs : ClosedComp S) :
    VelocityLimit Ω S (poisson (fun _ => Ω) H K) := by
  obtain ⟨-, f, hf, hi, hd, hr⟩ := k
  let g (t : ℝ) := H ∘ f t
  have hg : ContDiff ℝ ∞ (uncurry g) := h.smooth.comp hf
  have he : vel g 0 = poisson (fun _ => Ω) H K := by
    funext x
    have hd' := (h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ (hd x)
    refine hd'.deriv.trans ?_
    rw [hi]
    rfl
  have hv (t) : Velocity Ω S (g t) :=
    (hr t).elim fun _ hrt => h.comp hrt ho hs
  obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
  rw [← he]
  exact ⟨fun n => (u n)⁻¹ • (g (0 + u n) - g 0),
    fun n => ((hv _).sub (hv _) hs).smul _,
    fun _ _ => cConv_vel (Eventually.of_forall fun _ => hg.contDiffAt) tendsto_const_nhds hu⟩

theorem VelocityLimit.limit {F : ℕ → E → ℝ} (h : ∀ n, VelocityLimit Ω S (F n))
    (hc : CConvOn ∞ atTop univ F H) : VelocityLimit Ω S H := by
  choose G hv hg using h
  obtain ⟨a, -, ha⟩ := hc.diagonal isOpen_univ hg (P := fun _ _ => True)
    (fun _ => Eventually.of_forall fun _ => trivial)
  exact ⟨_, fun n => hv n (a n), ha⟩

theorem Available.velocityLimit (h : Available Ω S H)
    (ho : IsSymp Ω) (hs : ClosedComp S) (hi : InClosure S id) :
    VelocityLimit Ω S H := by
  induction h with
  | const => exact (velocity_const Ω hi _).toLimit
  | velocity hv => exact hv.toLimit
  | add _ _ h k =>
    obtain ⟨F, hv, hc⟩ := h
    obtain ⟨G, kv, kc⟩ := k
    exact ⟨_, fun n => (hv n).add (kv n) hs, fun x hx => (hc x hx).add (kc x hx)⟩
  | smul c _ h =>
    obtain ⟨F, hv, hc⟩ := h
    exact ⟨_, fun n => (hv n).smul c,
      fun x hx => (cConv_const tendsto_const_nhds).smul (hc x hx)⟩
  | bracket _ _ h k =>
    obtain ⟨F, hv, hc⟩ := h
    obtain ⟨G, kv, kc⟩ := k
    exact .limit (fun n => (hv n).bracket_limit (kv n) ho hs)
      (fun x hx => cConv_poisson Ω (hc x hx) (kc x hx))
  | comp _ hr h =>
    obtain ⟨F, hv, hc⟩ := h
    exact ⟨_, fun n => (hv n).comp hr ho hs,
      fun _ _ => (cConv_fixed (Eventually.of_forall fun _ => hr.smooth.contDiffAt)).post
        (hc _ trivial)⟩

variable {σ : Lin E E}

theorem Generates.sym_add (hg : Generates Ω S σ) {k : ℕ} (hp : IsPoly k H) :
    Available Ω S (H + H ∘ σ) := by
  have h := hp.mem_span_pow_dense dense_univ
  clear hp
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨j, -, a, -, c, rfl⟩ := h
    rw [show (fun x => a x ^ j • c) + (fun x => a x ^ j • c) ∘ σ =
        c • fun x => a x ^ j + a (σ x) ^ j from funext fun x => by
          rw [Pi.add_apply, Function.comp_apply, Pi.smul_apply]
          simp only [smul_eq_mul]; rw [mul_comm c, add_mul]]
    exact (hg a j).smul c
  | zero => exact .const (0 + 0)
  | add f g _ _ hf hk =>
    rw [show (f + g) ∘ σ = f ∘ σ + g ∘ σ from rfl, add_add_add_comm]
    exact hf.add hk
  | smul c f _ hf =>
    rw [show (c • f) ∘ σ = c • (f ∘ σ) from rfl, ← smul_add]
    exact hf.smul c

/-- Symmetrizations of smooth compactly supported Hamiltonians are approximated
by velocities. This will be used for cutoffs of generators of a patch isotopy. -/
theorem Generates.velocityLimit_avg
    (hg : Generates Ω S σ) (ho : IsSymp Ω) (hs : ClosedComp S) (hi : InClosure S id)
    (hh : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    VelocityLimit Ω S ((2 : ℝ)⁻¹ • (H + H ∘ σ)) := by
  obtain ⟨f, hp, hf⟩ := exists_poly_conv hh hc
  refine .limit (F := fun n => (2 : ℝ)⁻¹ • (f n + f n ∘ σ)) (fun n => ?_) (fun x hx => ?_)
  · obtain ⟨_, hp⟩ := hp n
    exact ((hg.sym_add hp).smul _).velocityLimit ho hs hi
  · exact (cConv_const tendsto_const_nhds).smul
      ((hf x hx).add ((hf _ trivial).comp_clm σ))

end

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Bil E} {σ : Lin E E} {ρ : ι → ι} {K : ι → Set E}
  {p : ι → ℝ → E → E} {t : ℝ}

/-! ### Smooth pasting -/

section
variable [FiniteDimensional ℝ E] {A U : Set E} {f : E → ℝ}

theorem exists_cutoff (hc : IsCompact A)
    (hf : ∀ᶠ x in 𝓝ˢ A, ContDiffAt ℝ ∞ f x) (hU : U ∈ 𝓝ˢ A) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝ˢ A] f ∧ g =ᶠ[𝓝ˢ Uᶜ] 0 := by
  obtain ⟨r, hr, h⟩ := (hasBasis_nhdsSet_cthickening hc).mem_iff.mp (inter_mem hf hU)
  let K := cthickening r A
  have hk : IsCompact K := hc.cthickening
  have ha : A ⊆ interior K := subset_interior_iff_mem_nhdsSet.mpr
    (cthickening_mem_nhdsSet _ hr)
  obtain ⟨b, hb, hz, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ E) hc.isClosed ha
  let g (x) := b x * f x
  have hg x (hx : x ∉ K) : g x = 0 := by unfold g; rw [hz x hx, zero_mul]
  have he x (hx : x ∉ K) : g =ᶠ[𝓝 x] 0 :=
    (hk.isClosed.isOpen_compl.eventually_mem hx).mono hg
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun x => ?_),
    .of_support_subset_isCompact hk (fun x hx => by_contra fun h => hx (hg x h)),
    hb.mono (fun x hx => by unfold g; rw [hx, one_mul]), ?_⟩
  · by_cases hx : x ∈ K
    · exact (contMDiff_iff_contDiff.mp b.contMDiff).contDiffAt.mul (h hx).1
    · exact contDiffAt_const.congr_of_eventuallyEq (he x hx)
  · exact eventually_nhdsSet_iff_forall.mpr fun x hx => he x fun hk => hx (h hk).2

/-- Simultaneous smooth extension on disjoint compacts. -/
theorem exists_smooth_pasting [Finite ι] {f : ι → E → ℝ}
    (hc : ∀ i, IsCompact (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (hf : ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ContDiffAt ℝ ∞ (f i) x) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ i, g =ᶠ[𝓝ˢ (K i)] f i := by
  let := Fintype.ofFinite ι
  let U (i) := {x | ∀ j, i ≠ j → x ∉ K j}
  have hU i : U i ∈ 𝓝ˢ (K i) :=
    eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      (hc j).isClosed.isOpen_compl.mem_nhdsSet.mpr (hd hij).subset_compl_right
  choose g hg hs he hz using fun i => exists_cutoff (hc i) (hf i) (hU i)
  refine ⟨∑ i, g i, ?_, .finset_sum (fun i _ => hs i), fun i => ?_⟩
  · simpa only [← Finset.sum_apply] using ContDiff.sum
      (s := Finset.univ) (f := g) (fun i _ => hg i)
  · have h : ∀ᶠ x in 𝓝ˢ (K i), ∀ j, j ≠ i → g j x = 0 :=
      eventually_all.mpr fun j => eventually_all.mpr fun hji =>
        (hz j).filter_mono (nhdsSet_mono (fun _ hx hu => hu i hji hx))
    filter_upwards [h, he i] with x hx he
    rw [Finset.sum_apply, Fintype.sum_eq_single i hx, he]

end

/-! ### Families -/

/-- An equivariant patch isotopy, parametrized by `[0, 1]`. -/
public structure PatchIsotopy (Ω : Bil E) (σ : Lin E E) (ρ : ι → ι)
    (K : ι → Set E) (p : ι → ℝ → E → E) : Prop where
  compact (i) : IsCompact (K i)
  convex (i) : Convex ℝ (K i)
  mapsTo (i) : MapsTo σ (K i) (K (ρ i))
  injOn {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i) : InjOn (p i t) (K i)
  disjoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Pairwise fun i j => Disjoint (p i t '' K i) (p j t '' K j)
  nice (i) : ∀ᶠ z in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ K i),
    ContDiffAt ℝ ∞ (uncurry (p i)) z ∧
    Preserves Ω Ω (fderiv ℝ (p i z.1) z.2) ∧
    p (ρ i) z.1 (σ z.2) = σ (p i z.1 z.2)

omit [NormedSpace ℝ E] in
theorem tendsto_slice {J : Set ℝ} (ht : t ∈ J) (A : Set E) :
    Tendsto (fun x => (t, x)) (𝓝ˢ A) (𝓝ˢ (J ×ˢ A)) :=
  (continuous_const.prodMk continuous_id).tendsto_nhdsSet (fun _ hx => ⟨ht, hx⟩)

namespace PatchIsotopy

variable (hp : PatchIsotopy Ω σ ρ K p)
include hp

theorem patch (ht : t ∈ Icc (0 : ℝ) 1) (i) : PatchEmb Ω (K i) (p i t) where
  compact := hp.compact i
  convex := hp.convex i
  smooth := ((tendsto_slice ht _).eventually (hp.nice i)).mono fun _ h => slice_cd h.1
  injOn := hp.injOn ht i
  preserves := ((tendsto_slice ht _).eventually (hp.nice i)).mono fun _ h => h.2.1

theorem patches (ht : t ∈ Icc (0 : ℝ) 1) : Patches Ω K (fun i => p i t) :=
  ⟨hp.patch ht, hp.disjoint ht⟩

theorem patchesSym (ht : t ∈ Icc (0 : ℝ) 1) : PatchesSym σ ρ K (fun i => p i t) :=
  ⟨hp.mapsTo, fun i => ((tendsto_slice ht _).eventually (hp.nice i)).mono fun _ h => h.2.2⟩

theorem reparam {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hm : MapsTo f (Icc (0 : ℝ) 1) (Icc 0 1)) :
    PatchIsotopy Ω σ ρ K (fun i s => p i (f s)) where
  compact := hp.compact
  convex := hp.convex
  mapsTo := hp.mapsTo
  injOn ht := hp.injOn (hm ht)
  disjoint ht := hp.disjoint (hm ht)
  nice i := by
    let g (z : ℝ × E) := (f z.1, z.2)
    have hg : ContDiff ℝ ∞ g := (hf.comp contDiff_fst).prodMk contDiff_snd
    have hm' := hg.continuous.tendsto_nhdsSet (hm.prodMap (mapsTo_id (K i)))
    exact (hm'.eventually (hp.nice i)).mono fun z h => ⟨h.1.comp z hg.contDiffAt, h.2⟩

theorem rev : PatchIsotopy Ω σ ρ K (fun i s => p i (1 - s)) :=
  hp.reparam (contDiff_const.sub contDiff_id)
    (fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)

end PatchIsotopy

/-! ### Generator -/

theorem exists_primitive {A : Set E} {α : E → Lin E ℝ}
    (hc : IsCompact A) (hv : Convex ℝ A)
    (ha : ∀ᶠ x in 𝓝ˢ A, ContDiffAt ℝ ∞ α x ∧ d1 α x = 0) :
    ∃ f : E → ℝ, ∀ᶠ x in 𝓝ˢ A, ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x = α x := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨c, hca⟩
  · exact ⟨0, eventually_nhdsSet_iff_forall.mpr (fun _ hx => hx.elim)⟩
  obtain ⟨r, hr, h⟩ := (hasBasis_nhdsSet_cthickening hc).mem_iff.mp ha
  have hA := cthickening_mem_nhdsSet A hr
  refine ⟨radial1 c α, (eventually_mem_set.mpr hA).mono fun x hx => ?_⟩
  have hm := (hv.cthickening r).mapsTo_lineMap (subset_of_mem_nhdsSet hA hca) hx
  exact ⟨contDiffAt_radial1 (fun _ ht => (h (hm ht)).1),
    (hasFDerivAt_radial1 (fun _ ht => (h (hm ht)).1.of_le (by decide))
      (fun _ ht => (h (hm ht)).2)).fderiv⟩

omit [NormedSpace ℝ E] in
/-- Time-local property restricted from a product neighborhood. -/
theorem eventually_time {A : Set E} {J : Set ℝ} {P : ℝ × E → Prop}
    (h : ∀ᶠ z in 𝓝ˢ (J ×ˢ A), P z) (ht : t ∈ J) :
    ∀ᶠ x in 𝓝ˢ A, ∀ᶠ s in 𝓝 t, P (s, x) :=
  ((tendsto_slice ht _).eventually h.eventually_nhdsSet).mono fun _ hx =>
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hx

theorem PatchEmb.exists_comp_left [FiniteDimensional ℝ E]
    {A : Set E} {f : E → E} {g : E → ℝ}
    (hf : PatchEmb Ω A f) (ho : IsSymp Ω)
    (hg : ∀ᶠ x in 𝓝ˢ A, ContDiffAt ℝ ∞ g x) :
    ∃ H, (∀ᶠ y in 𝓝ˢ (f '' A), ContDiffAt ℝ ∞ H y) ∧ H ∘ f =ᶠ[𝓝ˢ A] g := by
  obtain ⟨q, hl, -, hq, -⟩ := hf.exists_inverse ho
  refine ⟨g ∘ q, (eventually_image (by simp) (fun _ hx => hf.regularAt ho hx)).mpr ?_,
    hl.mono (fun _ he => congrArg g he)⟩
  filter_upwards [hf.tendsto.eventually hq, hl, hg] with x hq he hg
  exact (show ContDiffAt ℝ ∞ g (q (f x)) by rwa [he]).comp _ hq

namespace PatchIsotopy

variable (hp : PatchIsotopy Ω σ ρ K p)
  (ht : t ∈ Icc (0 : ℝ) 1) (ho : IsSymp Ω)
include hp ht

theorem vel_sym (i) : ∀ᶠ x in 𝓝ˢ (K i),
    vel (p (ρ i)) t (σ x) = σ (vel (p i) t x) := by
  filter_upwards [eventually_time (hp.nice i) ht] with x hx
  have hd := hasDerivAt_vel (hx.self_of_nhds.1.differentiableAt (by simp))
  exact ((σ.hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
    (hx.mono fun _ h => h.2.2)).deriv

include ho

theorem flux_closed (i) :
    ∀ᶠ x in 𝓝ˢ (K i),
      ContDiffAt ℝ ∞ (flux (fun _ => Ω) (p i) t) x ∧
      d1 (flux (fun _ => Ω) (p i) t) x = 0 := by
  filter_upwards [eventually_time (hp.nice i) ht] with x hx
  have hf := hx.self_of_nhds.1
  exact ⟨slice_cd (contDiffAt_flux contDiffAt_const hf (by simp)),
    d1_flux_eq_zero (isClosedAt_const ho.skew _) (hf.of_le (by decide))
      (hx.mono fun _ h => h.2.1.pull_eq)⟩

variable [FiniteDimensional ℝ E] [Finite ι]

/-- Primitive of the flux form on each patch, pushed forward and pasted. -/
theorem generator :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), fderiv ℝ H (p i t x) = Ω (vel (p i) t x) := by
  choose g hg using fun i =>
    exists_primitive (hp.compact i) (hp.convex i) (hp.flux_closed ht ho i)
  let patch := hp.patch ht
  choose G hG he using fun i => (patch i).exists_comp_left ho ((hg i).mono fun _ h => h.1)
  obtain ⟨H, hh, hs, he'⟩ := exists_smooth_pasting
    (fun i => (patch i).compact_image) (hp.disjoint ht) hG
  refine ⟨H, hh, hs, fun i => ?_⟩
  have he : H ∘ (p i t) =ᶠ[𝓝ˢ (K i)] g i :=
    ((he' i).comp_tendsto (patch i).tendsto).trans (he i)
  filter_upwards [he.eventually_nhdsSet, hg i, (patch i).regular ho] with x he hg hr
  have hd := ((show H ∘ _ =ᶠ[𝓝 x] g i from he).fderiv_eq (𝕜 := ℝ)).trans hg.2
  rw [fderiv_comp x (hh.differentiable (by simp) _) (hr.1.differentiableAt (by simp))] at hd
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := hr.2.surjective v
  exact DFunLike.congr_fun hd u

/-- Represent the patch velocity by a Hamiltonian in the closure of
velocities. Indeed the symmetrization of the previous Hamiltonian will
still give the patch velocity, by equivariance. -/
theorem velocity_generator (hσ : Preserves Ω Ω σ)
    {S : Set (E → E)} (hs : ClosedComp S) (hi : InClosure S id) (hg : Generates Ω S σ) :
    ∃ H, VelocityLimit Ω S H ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), ham (fun _ => Ω) H (p i t x) = vel (p i) t x := by
  obtain ⟨H, hh, hc, he⟩ := hp.generator ht ho
  refine ⟨_, hg.velocityLimit_avg ho hs hi hh hc, fun i => ?_⟩
  filter_upwards [(hp.patchesSym ht).equivariant i, hp.vel_sym ht i, he i,
    (σ.continuous.tendsto_nhdsSet (hp.mapsTo i)).eventually (he (ρ i))] with x hm hv hd hd'
  rw [hm, hv] at hd'
  have h : fderiv ℝ (H ∘ σ) (p i t x) = Ω (vel (p i) t x) := by
    rw [fderiv_comp _ (hh.differentiable (by simp) _) σ.differentiableAt, σ.fderiv, hd']
    exact ContinuousLinearMap.ext (fun _ => hσ ..)
  have h₁ := hh.differentiable (by simp) (p i t x)
  have h₂ := (hh.comp σ.contDiff).differentiable (by simp) (p i t x)
  rw [ham, fderiv_const_smul (h₁.add h₂), fderiv_add h₁ h₂, hd, h, ← two_smul ℝ,
      inv_smul_smul₀ two_ne_zero, ho.inverse_apply]

end PatchIsotopy

section
variable [FiniteDimensional ℝ E] {p q : ℝ → E → E} {x : E}

/-- Local coordinates and backwards coordinates at `(t, x)`. -/
structure CoordPair (p q : ℝ → E → E) (t : ℝ) (x : E) : Prop where
  smooth : ∀ᶠ z in 𝓝 (t, x), ContDiffAt ℝ ∞ (uncurry p) z
  smooth' : ∀ᶠ z in 𝓝 (t, p t x), ContDiffAt ℝ ∞ (uncurry q) z
  left : ∀ᶠ z in 𝓝 (t, x), q z.1 (p z.1 z.2) = z.2
  right : ∀ᶠ z in 𝓝 (t, p t x), p z.1 (q z.1 z.2) = z.2

theorem regular_spacetime
    (hp : ContDiffAt ℝ ∞ (uncurry p) (t, x))
    (hi : Injective (fderiv ℝ (p t) x)) :
    RegularAt ∞ (fun z : ℝ × E => (z.1, p z.1 z.2)) (t, x) := by
  have hd := hp.differentiableAt (by simp)
  refine ⟨contDiffAt_fst.prodMk hp, ?_⟩
  change IsInvertible (fderiv ℝ (fun z => (z.1, uncurry p z)) _)
  rw [((hasFDerivAt_fst (𝕜 := ℝ)).prodMk hd.hasFDerivAt).fderiv]
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl
  rintro ⟨r, v⟩ he
  have hr : r = 0 := congrArg Prod.fst he
  subst r
  exact Prod.ext rfl (hi (a₁ := v) (a₂ := 0) (by rw [map_zero, slice_fderiv hd]; exact congrArg Prod.snd he))

end

theorem PatchIsotopy.coordPair [FiniteDimensional ℝ E] (hp : PatchIsotopy Ω σ ρ K p)
    (ho : IsSymp Ω) (i) :
    ∃ q, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K i, CoordPair (p i) q t x := by
  let F (z : ℝ × E) := (z.1, p i z.1 z.2)
  let A := Icc (0 : ℝ) 1 ×ˢ K i
  have hd : ∀ᶠ z in 𝓝ˢ A, RegularAt ∞ F z := (hp.nice i).mono fun _ h =>
    regular_spacetime h.1 (h.2.1.injective ho)
  have hi : InjOn F A := by
    rintro ⟨t, x⟩ hx ⟨s, y⟩ hy he
    have ht : t = s := congrArg Prod.fst he
    subst s
    exact Prod.ext rfl (hp.injOn hx.1 i hx.2 hy.2 (congrArg Prod.snd he))
  obtain ⟨G, hl, hr, hg⟩ :=
    exists_inverse (isCompact_Icc.prod (hp.compact i)) hi (by simp) hd
  refine ⟨fun t y => (G (t, y)).2, fun t ht x hx => ?_⟩
  have hz := nhds_le_nhdsSet (show (t, x) ∈ A from ⟨ht, hx⟩)
  have hy := nhds_le_nhdsSet
    (show (t, p i t x) ∈ F '' A from ⟨(t, x), ⟨ht, hx⟩, rfl⟩)
  refine ⟨((hp.nice i).filter_mono hz).mono (fun _ h => h.1),
    (hg.filter_mono hy).mono (fun _ h => h.snd),
    (hl.filter_mono hz).mono (fun _ h => congrArg Prod.snd h),
    (hr.filter_mono hy).mono (fun z h => ?_)⟩
  change p i z.1 (G z).2 = z.2
  have h₁ : (G z).1 = z.1 := (congrArg Prod.fst h : (F (G z)).1 = z.1)
  rw [← h₁]
  exact congrArg Prod.snd h

/-! ### Local step error -/

/-- The coordinates at time `b` of the result of taking a step
of a candidate path `g` starting at time `a`. -/
def via (p q g : ℝ → E → E) (a b : ℝ) : E → E :=
  q b ∘ g (b - a) ∘ p a

/-- Limiting error per unit time, given candidate velocity `V`. -/
def defect (p q : ℝ → E → E) (t : ℝ) (V : E → E) (x : E) : E :=
  fderiv ℝ (q t) (p t x) (V (p t x) - vel p t x)

namespace CoordPair

variable [FiniteDimensional ℝ E] {p q g : ℝ → E → E} {x : E}
  {l : Filter ι} {a b : ι → ℝ}

theorem cConv_p (hc : CoordPair p q t x) (ha : Tendsto a l (𝓝 t)) :
    CConv ∞ l x (fun j => p (a j)) (p t) :=
  cConv_param hc.smooth ha

theorem cConv_q (hc : CoordPair p q t x) (ha : Tendsto a l (𝓝 t)) :
    CConv ∞ l (p t x) (fun j => q (a j)) (q t) :=
  cConv_param hc.smooth' ha

theorem defect_conv (hc : CoordPair p q t x) {V : ι → E → E} {W : E → E}
    (hv : CConv ∞ l (p t x) V W) (he : W ∘ p t =ᶠ[𝓝 x] vel p t) :
    CConv ∞ l x (fun j => defect p q t (V j)) 0 := by
  have hp := hc.cConv_p (l := l) tendsto_const_nhds
  have hd := hp.post ((hc.cConv_q tendsto_const_nhds).fderiv (by simp))
  have hb : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (vel p t) y :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hc.smooth).mono
      fun _ h => slice_cd (contDiffAt_vel h (by simp))
  refine (hd.clm_apply ((hp.post hv).sub (cConv_fixed hb))).congr
    (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [he] with y hy
  rw [← hy, Function.comp_apply, sub_self, map_zero]
  rfl

variable (hc : CoordPair p q t x)
  (ha : Tendsto a l (𝓝 t)) (hb : Tendsto b l (𝓝 t))
  (hlt : ∀ᶠ j in l, a j < b j)

include ha hb hlt

omit [FiniteDimensional ℝ E] in
theorem h_tendsto :
    Tendsto (fun j => b j - a j) l (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨sub_self t ▸ hb.sub ha, hlt.mono fun _ h => sub_ne_zero.mpr h.ne'⟩

include hc

variable (hg : ContDiff ℝ ∞ (uncurry g)) (hi : g 0 = id)
include hg hi

theorem discrepancy :
    CConv ∞ l x
      (fun j y => (b j - a j)⁻¹ • (g (b j - a j) (p (a j) y) - p (b j) y))
      (fun y => vel g 0 (p t y) - vel p t y) := by
  have hd := h_tendsto ha hb hlt
  have h := cConv_vel (x := p t x) (t := 0) (Eventually.of_forall fun _ => hg.contDiffAt)
    tendsto_const_nhds hd
  refine (((hc.cConv_p ha).post h).sub (cConv_vel hc.smooth ha hd)).congr
    (Eventually.of_forall fun _ => ?_) EventuallyEq.rfl
  rw [zero_add, hi, id_eq, ← smul_sub, add_sub_cancel, sub_sub_sub_cancel_right]

/-- In moving coordinates, take one short step using the path `g`. Its difference
from the identity per unit time converges smoothly to the defect (mismatch of
velocities, mapped back). -/
theorem via_conv :
    CConv ∞ l x
      (fun j y => (b j - a j)⁻¹ • (via p q g (a j) (b j) y - y))
      (defect p q t (vel g 0)) := by
  obtain ⟨hh, hn⟩ := tendsto_nhdsWithin_iff.mp (h_tendsto ha hb hlt)
  have hn' := (tendsto_fst (g := 𝓝 x)).eventually hn
  refine ((hc.cConv_q hb).slope (A := p t) (by simp) (hc.cConv_p hb)
    (hc.discrepancy ha hb hlt hg hi) (cConv_const hh) hn').congr ?_ EventuallyEq.rfl
  filter_upwards [hn', ((hb.comp tendsto_fst).prodMk_nhds tendsto_snd).eventually hc.left]
    with z hz he
  simp only [Function.comp_apply] at he
  rw [smul_inv_smul₀ hz, add_sub_cancel, he]
  rfl

theorem via_good :
    ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (via p q g (a z.1) (b z.1)) z.2 ∧
      p (b z.1) (via p q g (a z.1) (b z.1) z.2) = g (b z.1 - a z.1) (p (a z.1) z.2) := by
  have hh := (tendsto_nhdsWithin_iff.mp (h_tendsto ha hb hlt)).1
  have h : CConv ∞ l x (fun j y => g (b j - a j) (p (a j) y)) (p t) := by
    have h := (hc.cConv_p ha).post (cConv_param (Eventually.of_forall fun _ => hg.contDiffAt) hh)
    simp only [uncurry_apply_pair, hi, id_eq] at h
    exact h
  exact ((h.post (hc.cConv_q hb)).eventually_contDiffAt).and
    (((hb.comp tendsto_fst).prodMk_nhds h.tendsto).eventually hc.right)

theorem via_bound {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ᶠ y in 𝓝 x, CBound k (defect p q t (vel g 0)) y (ε / 2)) :
    ∀ᶠ z in l ×ˢ 𝓝 x,
      CBound k (via p q g (a z.1) (b z.1) - id) z.2 ((b z.1 - a z.1) * ε) := by
  have h := (hc.via_conv ha hb hlt hg hi).eventually_sub k
    (WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := k))) (half_pos hε)
  filter_upwards [h, tendsto_fst.eventually hlt, tendsto_snd.eventually hd]
    with z h hz hd
  have hb := (h.add hd).const_smul (b z.1 - a z.1)
  have hp := sub_pos.mpr hz
  simp only [abs_of_pos hp, add_halves, Pi.sub_apply, sub_add_cancel, smul_inv_smul₀ hp.ne'] at hb
  exact hb

end CoordPair

/-! ### Tracking -/

/-- Approximation context. -/
public structure ApproxContext (Ω : Bil E) (S : Set (E → E)) (σ : Lin E E) (ρ : ι → ι) : Prop where
  symp : IsSymp Ω
  preserves : Preserves Ω Ω σ
  involutive : Involutive σ
  involutive' : Involutive ρ
  closed : ClosedComp S
  one : InClosure S id
  generates : Generates Ω S σ

namespace ApproxContext

variable {S : Set (E → E)}

/-- Step with error `δ` to order `k`, measured in moving coordinates. -/
def Step (S : Set (E → E)) (p : ι → ℝ → E → E)
    (K : ι → Set E) (k : ℕ) (a b δ : ℝ) : Prop :=
  ∃ W, InClosure S W ∧ ∃ A : ι → E → E, ∀ i, ∀ᶠ x in 𝓝ˢ (K i),
    (ContDiffAt ℝ ∞ (A i) x ∧ p i b (A i x) = W (p i a x)) ∧
    CBound k (A i - id) x δ

theorem compact_eventually {X Y : Type} [TopologicalSpace Y] {l : Filter X}
    {A : Set Y} {P : X → Y → Prop} (hc : IsCompact A)
    (h : ∀ y ∈ A, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ᶠ y in 𝓝ˢ A, P x y :=
  Eventually.curry (p := fun z => P z.1 z.2) (hc.mem_prod_nhdsSet_of_forall h)

variable [FiniteDimensional ℝ E]

section
variable [Finite ι] (ca : ApproxContext Ω S σ ρ)
  (hp : PatchIsotopy Ω σ ρ K p) (ht : t ∈ Icc (0 : ℝ) 1)
include ca hp ht

theorem small_defect {q : ι → ℝ → E → E}
    (hq : ∀ i, ∀ x ∈ K i, CoordPair (p i) (q i) t x)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, Velocity Ω S V ∧ ∀ i, ∀ᶠ x in 𝓝ˢ (K i),
      CBound k (defect (p i) (q i) t (ham (fun _ => Ω) V)) x ε := by
  obtain ⟨H, ⟨V, hv, hc⟩, he⟩ :=
    hp.velocity_generator ht ca.symp ca.preserves ca.closed ca.one ca.generates
  let D i n := defect (p i) (q i) t (ham (fun _ => Ω) (V n))
  have hd : ∀ᶠ n in atTop, ∀ i, ∀ᶠ x in 𝓝ˢ (K i), CBound k (D i n) x ε := by
    refine eventually_all.mpr fun i => compact_eventually (hp.compact i) fun x hx => ?_
    have h : CConv ∞ atTop x (D i) 0 :=
      (hq i x hx).defect_conv (cConv_ham Ω (hc _ trivial))
        ((he i).filter_mono (nhds_le_nhdsSet hx))
    simpa only [sub_zero] using
      h.eventually_sub k (WithTop.coe_le_coe.mpr (le_top (α := ℕ∞) (a := k))) hε
  obtain ⟨n, hn⟩ := hd.exists
  exact ⟨V n, hv n, hn⟩

theorem local_step (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (t, t), z.1 < z.2 → Step S p K k z.1 z.2 ((z.2 - z.1) * ε) := by
  let l := 𝓝[{z : ℝ × ℝ | z.1 < z.2}] (t, t)
  have ha : Tendsto Prod.fst l (𝓝 t) := continuousAt_fst.mono_left nhdsWithin_le_nhds
  have hb : Tendsto Prod.snd l (𝓝 t) := continuousAt_snd.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ z in l, z.1 < z.2 := self_mem_nhdsWithin
  choose q hq using hp.coordPair ca.symp
  obtain ⟨V, ⟨-, g, hg, hi, hv, hr⟩, hd⟩ :=
    ca.small_defect hp ht (fun i => hq i t ht) k (half_pos hε)
  have hv : vel g 0 = ham (fun _ => Ω) V := funext fun x => (hv x).deriv
  rw [← hv] at hd
  -- Candidate step path `g` works when times are close enough.
  let A (z : ℝ × ℝ) (i) := via (p i) (q i) g z.1 z.2
  have h : ∀ᶠ z in l, ∀ i, ∀ᶠ x in 𝓝ˢ (K i),
      (ContDiffAt ℝ ∞ (A z i) x ∧ p i z.2 (A z i x) = g (z.2 - z.1) (p i z.1 x)) ∧
      CBound k (A z i - id) x ((z.2 - z.1) * ε) := by
    refine eventually_all.mpr fun i => compact_eventually (hp.compact i) fun x hx => ?_
    have hc := hq i t ht x hx
    exact (hc.via_good ha hb hlt hg hi).and (hc.via_bound ha hb hlt hg hi hε
      ((hd i).filter_mono (nhds_le_nhdsSet hx)))
  exact eventually_nhdsWithin_iff.mp (h.mono fun z hz =>
    ⟨_, (hr (z.2 - z.1)).choose_spec.forward, A z, hz⟩)

end

theorem up_to_one {P : ℝ → Prop} (h0 : P 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (t, t),
      z.1 ≤ 1 → z.1 < z.2 → P z.1 → P z.2) : P 1 := by
  let s := {a | a ≤ 1 ∧ P a}
  have hz : 0 ∈ s := ⟨zero_le_one, h0⟩
  have hu : 1 ∈ upperBounds s := fun _ ha => ha.1
  let t := sSup s
  have ht : IsLUB s t := isLUB_csSup ⟨0, hz⟩ ⟨1, hu⟩
  have ht1 := ht.2 hu
  have h := h t ⟨ht.1 hz, ht1⟩
  have hp : P t := by
    have ha := ht.frequently_mem ⟨0, hz⟩
    have he := (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h
    obtain ⟨a, ha, he⟩ := (ha.and_eventually (he.filter_mono nhdsWithin_le_nhds)).exists
    rcases (ht.1 ha).eq_or_lt with rfl | hlt
    · exact ha.2
    · exact he ha.1 hlt ha.2
  rcases ht1.eq_or_lt with he | hlt
  · exact he ▸ hp
  · have he := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h
    obtain ⟨b, hb, hb1, he⟩ := ((eventually_mem_nhdsWithin (s := Ioi t)).and
      (((eventually_lt_nhds hlt).and he).filter_mono nhdsWithin_le_nhds)).exists
    exact (not_le_of_gt hb (ht.1 ⟨hb1.le, he ht1 hb hp⟩)).elim

def loss (k : ℕ) : ℝ := k.factorial * (2 : ℝ) ^ k

theorem loss_pos (k : ℕ) : 0 < loss k :=
  mul_pos (Nat.cast_pos.mpr k.factorial_pos) (pow_pos zero_lt_two _)

variable {L : ι → Set E}

omit [FiniteDimensional ℝ E] in
theorem cost_comp {A B : E → E} {x : E} {k : ℕ} {d e : ℝ}
    (ha : CBound k (A - id) x d) (hd : d ≤ 1) (hb : CBound k (B - id) (A x) e) :
    CBound k (B ∘ A - id) x (loss k * e + d) := by
  have ha' : CBound k (fun y => A y - A x) x 2 := by
    rw [← one_add_one_eq_two]
    refine (((ha.mono hd).sub_center).add CBound.sub_id).congr
      (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, id_eq, id_eq, sub_add_cancel]
  rw [loss, mul_right_comm, ← max_eq_right (show (1 : ℝ) ≤ 2 by norm_num)]
  exact ((hb.comp' ha').add ha).congr (Eventually.of_forall fun y =>
    (sub_add_sub_cancel (B (A y)) (A y) y).symm)

theorem Step.append {a b c : ℝ} {k : ℕ} {d e : ℝ}
    (h₁ : Step S p L k a b d) (h₂ : Step S p K k b c e)
    (hs : ClosedComp S) (hd : d ≤ 1)
    (hsafe : ∀ i, ∀ x ∈ L i, closedBall x d ⊆ K i) :
    Step S p L k a c (loss k * e + d) := by
  obtain ⟨W, hw, A, ha⟩ := h₁
  obtain ⟨V, hv, B, hb⟩ := h₂
  refine ⟨_, hv.comp hw hs, fun i => B i ∘ A i, fun i => ?_⟩
  have ha' := (ha i).self_of_nhdsSet
  have hm : MapsTo (A i) (L i) (K i) := fun x hx =>
    hsafe i x hx (by rw [mem_closedBall, dist_eq_norm]; exact (ha' x hx).2.norm_le)
  have ht := tendsto_from_nhdsSet hm (fun x hx => (ha' x hx).1.1.continuousAt)
  filter_upwards [ha i, ht.eventually (hb i)] with x ha hb
  exact ⟨⟨hb.1.1.comp x ha.1.1, hb.1.2.trans (congrArg V ha.1.2)⟩, cost_comp ha.2 hd hb.2⟩

/-- Accumulate local steps over the unit interval. We work on smaller sets `L`
to ensure we do not exit. The cost of composing another step after an accumulated
step only multiplies the *new* error by a fixed factor. -/
theorem full_step [Finite ι] (ca : ApproxContext Ω S σ ρ)
    (hp : PatchIsotopy Ω σ ρ K p) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hsafe : ∀ i, ∀ x ∈ L i, closedBall x δ ⊆ K i) :
    Step S p L k 0 1 δ := by
  suffices Step S p L k 0 1 (1 * δ) from (one_mul δ) ▸ this
  refine up_to_one (P := fun a => Step S p L k 0 a (a * δ)) ?_ (fun t ht => ?_)
  · rw [zero_mul]
    refine ⟨id, ca.one, fun _ => id, fun _ => Eventually.of_forall fun _ =>
      ⟨⟨contDiffAt_id, rfl⟩, ?_⟩⟩
    rw [sub_self]
    exact CBound.zero
  · filter_upwards [ca.local_step hp ht k (div_pos hδ (loss_pos k))]
      with ⟨a, b⟩ he ha hab h
    have hd : a * δ ≤ δ := mul_le_of_le_one_left hδ.le ha
    have hc : loss k * ((b - a) * (δ / loss k)) + a * δ = b * δ := by
      rw [mul_left_comm, mul_div_cancel₀ _ (loss_pos k).ne', sub_mul, sub_add_cancel]
    exact hc ▸ h.append (he hab) ca.closed (hd.trans hδ')
      (fun i x hx => (closedBall_subset_closedBall hd).trans (hsafe i x hx))

/-- Diagonal choice of order and accuracy gives the limit on interiors. -/
theorem transport [Finite ι] (ca : ApproxContext Ω S σ ρ)
    (hp : PatchIsotopy Ω σ ρ K p) :
    ∃ W : ℕ → E → E, (∀ n : ℕ, InClosure S (W n)) ∧ ∀ i,
      CConvOn ∞ atTop (interior (K i)) (fun n => W n ∘ p i 0) (p i 1) := by
  let d (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have h0 (n) : 0 < d n := by unfold d; positivity
  have h1 (n) : d n ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (show (1 : ℝ) ≤ n + 1 from le_add_of_nonneg_left (Nat.cast_nonneg _)) |>.trans (by simp)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let L n i := {x | closedBall x (d n) ⊆ K i}
  choose W hw A ha using fun n =>
    ca.full_step hp n (h0 n) (h1 n) (L := L n) (fun _ _ hx => hx)
  refine ⟨W, hw, fun i x hx => ?_⟩
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let U := ball x (r / 2)
  have hU : U ∈ 𝓝 x := ball_mem_nhds _ (half_pos hr)
  have ha := fun n => (ha n i).self_of_nhdsSet
  have hl : ∀ᶠ n in atTop, U ⊆ L n i := by
    filter_upwards [hd.eventually (eventually_lt_nhds (half_pos hr))] with n hn y hy z hz
    exact h (mem_ball.mpr ((dist_triangle z y x).trans_lt
      ((add_lt_add ((mem_closedBall.mp hz).trans_lt hn) (mem_ball.mp hy)).trans_eq (add_halves r))))
  have hc : CConv ∞ atTop x (fun n => A n i) id := by
    refine ⟨U, hU, fun _ _ => contDiffAt_id,
      hl.mono (fun n hl y hy => (ha n y (hl hy)).1.1), fun j _ ε hε => ?_⟩
    filter_upwards [hl, eventually_ge_atTop j, hd.eventually (eventually_lt_nhds hε)]
      with n hl hj hn y hy
    exact ((ha n y (hl hy)).2.of_le hj).mono hn.le
  have hf := hp.patch (right_mem_Icc.mpr zero_le_one) i
  exact (hc.post (hf.cConvOn x (interior_subset hx))).congr
    (eventually_prod_iff.mpr
      ⟨_, hl, _, eventually_mem_set.mpr hU, fun {_} hn {_} hy => (ha _ _ (hn hy)).1.2.symm⟩)
    EventuallyEq.rfl

end ApproxContext

/-- Joined by a piecewise isotopy. -/
public inductive Joined (Ω : Bil E) (σ : Lin E E) (ρ : ι → ι) (K : ι → Set E) :
    (ι → E → E) → (ι → E → E) → Prop where
  | single {p : ι → ℝ → E → E} :
      PatchIsotopy Ω σ ρ K p → Joined Ω σ ρ K (fun i => p i 0) (fun i => p i 1)
  | trans {f g h} : Joined Ω σ ρ K f g → Joined Ω σ ρ K g h → Joined Ω σ ρ K f h

variable {f g : ι → E → E} {S : Set (E → E)}

public theorem PatchIsotopy.joined (hp : PatchIsotopy Ω σ ρ K p)
    (h0 : ∀ i, p i 0 = f i) (h1 : ∀ i, p i 1 = g i) : Joined Ω σ ρ K f g := by
  rw [← funext h0, ← funext h1]
  exact .single hp

public theorem Joined.symm (h : Joined Ω σ ρ K f g) : Joined Ω σ ρ K g f := by
  induction h with
  | single hp => exact hp.rev.joined (fun _ => by rw [sub_zero]) (fun _ => by rw [sub_self])
  | trans _ _ h₁ h₂ => exact h₂.trans h₁

theorem Joined.patches (h : Joined Ω σ ρ K f g) : Patches Ω K f := by
  induction h with
  | single hp => exact hp.patches (left_mem_Icc.mpr zero_le_one)
  | trans _ _ h₁ _ => exact h₁

variable [FiniteDimensional ℝ E]

theorem Joined.transport [Finite ι] (h : Joined Ω σ ρ K f g)
    (ca : ApproxContext Ω S σ ρ) :
    ∃ W : ℕ → E → E, (∀ n, InClosure S (W n)) ∧ ∀ i,
      CConvOn ∞ atTop (interior (K i)) (fun n => W n ∘ f i) (g i) := by
  induction h with
  | single hp => exact ca.transport hp
  | @trans f g h _ hj h₁ h₂ =>
    obtain ⟨W, hw, h₁⟩ := h₁
    obtain ⟨V, hv, h₂⟩ := h₂
    refine ⟨_, fun n => (hv n).comp (hw n) ca.closed, fun i x hx => ?_⟩
    have hg := hj.patches.patch i
    exact cConv_change (W := V) (g := fun n => W n ∘ f i)
      (hg.cConvOn _ (interior_subset hx)) (h₁ i x hx) (by decide)
      (hg.regularAt ca.symp (interior_subset hx)).2 (h₂ i x hx)

theorem exists_close {W : ℕ → E → E} (hw : ∀ n, InClosure S (W n)) :
    ∃ V : ℕ → E → E, (∀ n, V n ∈ S) ∧
      CConvOn ∞ atTop univ (fun n => V n - W n) 0 := by
  choose V hv hc using hw
  have hd n : CConvOn ∞ atTop univ (fun j => V n j - W n) 0 := by
    intro x hx
    have h := hc n x hx
    refine (h.sub (cConv_fixed (h.eventually.mono fun _ h => h.contDiffAt))).congr
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => (sub_self _).symm)
  obtain ⟨a, -, ha⟩ := CConvOn.diagonal (fun _ _ => cConv_zero) isOpen_univ hd
    (P := fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  exact ⟨_, fun n => hv n (a n), ha⟩

/-- Approximate the change between two configurations by single words. -/
public theorem Joined.approx [Finite ι] (h : Joined Ω σ ρ K f g)
    (ca : ApproxContext Ω S σ ρ) :
    ∃ W : ℕ → E → E, (∀ n, W n ∈ S) ∧ ∀ i,
      CConvOn ∞ atTop (interior (K i)) (fun n => W n ∘ f i) (g i) := by
  obtain ⟨W, hw, hc⟩ := h.transport ca
  obtain ⟨V, hv, hd⟩ := exists_close hw
  refine ⟨V, hv, fun i x hx => ?_⟩
  have he := ((h.patches.patch i).cConvOn _ (interior_subset hx)).post (hd _ trivial)
  exact (he.add (hc i x hx)).congr
    (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)
    (Eventually.of_forall fun _ => (zero_add _).symm)

end OAI.MathematicalPhysics.NewtonianGravity.Symp
