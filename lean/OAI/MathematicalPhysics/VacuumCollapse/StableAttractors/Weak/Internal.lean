module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalEstimates
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Axes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Fourier calculation for pullback

We test a candidate pullback against a compactly supported smooth amplitude times
a cosine (possibly phase zero). Smooth representatives admit Fourier inversion;
after testing the integral over frequency space now obeys uniform bounds. Decay
is furnished either by microlocal regularity of the input or by nonstationary
phase on the kernel side. This dichotomy is local in the direction of the pair
(test phase frequency, integration frequency); by compactness we find a single
patch where the calculation works for all frequencies.

The parameter regularity of the readings also holds after pullback. For this
we differentiate under the integral. We can check decay for the integrand
without parameter derivatives: for derivatives we can get away with crude
polynomial bounds, by interpolation.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Internal

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory
open scoped ContDiff

open Metric Filter Topology
open Real (cos)
open scoped Real
set_option linter.unusedSectionVars false -- standard finite-dimensional setting throughout

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FDReal E]
  [Axes E ι] [Fintype ι]
  [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
include ι
variable {P κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FDReal P]
  [Axes P κ] [Fintype κ]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FDReal V]
variable {A : Type} {u v : A → 𝒲 (P × E → V)}

variable {F j : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FDReal F]
  [Axes F j] [Fintype j]
  [MeasureSpace F] [BorelSpace F] [IsAxesVolume F]
include j
variable {p : P} {y : F}
variable {f : P × F → E} {ψ : P × F → ℝ} {active : Prop}
variable {s K : Set P} {G : Set E} {D : Set F} {χ : E → ℝ} {φ : F → ℝ}

/-! ## Finding a patch -/

/-- Safety condition: stationary interactions must use a nonzero covector
outside the wavefront set. If the test phase isn't active, this reduces to the
usual pullback condition. -/
@[expose] public def Safe (u : A → 𝒲 (P × E → V)) (f : P × F → E)
    (ψ : P × F → ℝ) (active : Prop) (p : P) (y : F) :=
  ∀ (k : ℝ) (ξ : E), (active ∨ k = 0) → (k, ξ) ≠ 0 →
    (k • Axes.tr (fderiv ℝ (fun y => ψ (p, y)) y) 1 +
      Axes.tr (fderiv ℝ (fun y => f (p, y)) y) ξ = 0) →
    ξ ≠ 0 ∧ ¬PWF u p (f (p, y)) ξ

private def directions (E : Type) [NormedAddCommGroup E] (active : Prop) :=
  {z : ℝ × E | ‖z‖ ≤ 1 ∧ 1/2 ≤ ‖z‖ ∧ (active ∨ z.1 = 0)}

omit j ι in
private theorem compact_directions : IsCompact (directions E active) :=
  (isCompact_closedBall (0 : ℝ × E) 1).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_const.union (isClosed_eq continuous_fst continuous_const))))
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.1)

private def phase (f : P × F → E) (ψ : P × F → ℝ)
    (z : ℝ × E) (p : P) (y : F) := z.1 * ψ (p, y) + Axes.dot z.2 (f (p, y))

-- Local in direction z: either microlocal regularity on the input side,
-- or nonstationarity on the kernel side.

private def Fine (u : A → 𝒲 (P × E → V)) (f : P × F → E) (ψ : P × F → ℝ)
    (s : Set P) (G : Set E) (D : Set F) (z : ℝ × E) :=
  (∃ Γ ∈ 𝓝 z.2, RapidZero .rep u s G Γ) ∨
    ∃ i : j, ∃ U, IsOpen U ∧ z ∈ U ∧
      ∀ p ∈ s, ∀ y ∈ D, ∀ z ∈ U, pd i (phase f ψ z p) y ≠ 0

-- Source domain s × D of the map, G for the original fields;
-- always localize the original fields by χ.

private structure Patch (u : A → 𝒲 (P × E → V)) (f : P × F → E) (ψ : P × F → ℝ)
    (active : Prop) (s : Set P) (G : Set E) (D : Set F) (χ : E → ℝ) : Prop where
  hs : IsOpen s
  hg : IsOpen G
  hd : IsOpen D
  pw : PWOn u s G
  hf : COn ⊤ f (s ×ˢ D)
  hψ : COn ⊤ ψ (s ×ˢ D)
  test : Test G χ
  one : ∀ p ∈ s, ∀ y ∈ D, χ (f (p, y)) = 1
  alt : ∀ z ∈ directions E active, Fine u f ψ s G D z

private theorem phase_smooth (hf : CAt ⊤ f (p, y)) (hψ : CAt ⊤ ψ (p, y)) (z : ℝ × E) :
    CAt ⊤ (fun w : (P × (ℝ × E)) × F => phase f ψ w.1.2 w.1.1 w.2) ((p, z), y) := by
  let x := ((p, z), y)
  have c := (contDiff_fst.fst.prodMk contDiff_snd).contDiffAt (𝕜 := ℝ) (n := ∞) (x := x)
  have d := (Axes.contDiff_dot _).contDiffAt.comp x
    (contDiff_fst.snd.snd.contDiffAt.prodMk (hf.comp x c))
  exact (contDiff_fst.snd.fst.contDiffAt.mul (hψ.comp x c)).add d

private theorem stationary (hf : CAt ⊤ f (p, y)) (hψ : CAt ⊤ ψ (p, y)) (z : ℝ × E)
    (h : ∀ i : j, pd i (phase f ψ z p) y = 0) :
    z.1 • Axes.tr (fderiv ℝ (fun y => ψ (p, y)) y) 1 +
      Axes.tr (fderiv ℝ (fun y => f (p, y)) y) z.2 = 0 := by
  refine Axes.ext (fun i => ?_)
  rw [map_add, map_zero, map_smul, Axes.coord_tr, Axes.coord_tr]
  have a := hf.right
  have b := hψ.right
  let L := z.1 • ContinuousLinearMap.id ℝ ℝ
  let R := Axes.dotL E z.2
  have e : phase f ψ z p = fun y => L (ψ (p, y)) + R (f (p, y)) := by
    simp only [R, Axes.dotL_apply]
    rfl
  have hi := h i
  rw [e, pd_add i ((b.clm L).diff le_top) ((a.clm R).diff le_top),
    pd_clm i L (b.diff le_top), pd_clm i R (a.diff le_top)] at hi
  rw [Axes.dot_real, one_mul, ← Axes.dotL_apply]
  exact hi

-- Finite covering of the compact direction set. Take common small radii
-- in the spatial and parameter variables.

private theorem fine_small (hn : Safe u f ψ active p y)
    (hf : CAt ⊤ f (p, y)) (hψ : CAt ⊤ ψ (p, y)) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ z ∈ directions E active,
      ∀ ⦃s⦄, s ⊆ ball p ε → ∀ ⦃D⦄, D ⊆ ball y ε →
        Fine u f ψ s (ball (f (p, y)) ε) D z := by
  apply eventually_nhdsWithin_of_eventually_nhds
  refine compact_directions.eventually_forall_of_forall_eventually (fun z hz => ?_)
  by_cases h : ∀ i : j, pd i (phase f ψ z p) y = 0
  · obtain ⟨ne, g⟩ := hn z.1 z.2 hz.2.2
      (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hz.2.1))
      (stationary hf hψ z h)
    obtain ⟨r, pos, b⟩ := (small_pos.and (rapid_small g ne)).exists
    filter_upwards [prod_mem_nhds (ge_mem_nhds pos)
      (continuousAt_snd (ball_mem_nhds z.2 pos))] with w hw s hs D hD
    exact Or.inl ⟨_, isOpen_ball.mem_nhds hw.2, b.zero_order.mono
      ((hs.trans (ball_subset_ball hw.1)).trans ball_subset_closedBall)
      ((ball_subset_ball hw.1).trans ball_subset_closedBall) ball_subset_closedBall⟩
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have c := ((phase_smooth hf hψ z).pd_snd (l := ⊤) i le_top).continuousAt
    obtain ⟨r, pos, d⟩ := Metric.mem_nhds_iff.mp (c.eventually_ne hi)
    rw [← ball_prod_same, ← ball_prod_same] at d
    filter_upwards [prod_mem_nhds (ge_mem_nhds pos) (ball_mem_nhds z pos)]
      with w hw s hs D hD
    exact Or.inr ⟨i, _, isOpen_ball, hw.2, fun p hp y hy z hz =>
      d (a := ((p, z), y))
        ⟨⟨ball_subset_ball hw.1 (hs hp), hz⟩, ball_subset_ball hw.1 (hD hy)⟩⟩

private theorem patch_exists (hn : Safe u f ψ active p y)
    (h : PWAt u p (f (p, y)))
    (hf : ∀ᶠ z in 𝓝 (p, y), CAt ⊤ f z)
    (hψ : ∀ᶠ z in 𝓝 (p, y), CAt ⊤ ψ z)
    {U} (m : U ∈ 𝓝 (p, f (p, y))) :
    ∃ s G D χ, Patch u f ψ active s G D χ ∧ p ∈ s ∧ y ∈ D ∧ s ×ˢ G ⊆ U := by
  obtain ⟨ε, pos, b, pw, d⟩ := (small_pos.and
    ((fine_small hn hf.self_of_nhds hψ.self_of_nhds).and
      (h.small_box.and (small_prod m)))).exists
  obtain ⟨χ, t, one⟩ := exists_test_one isCompact_singleton
    (Set.singleton_subset_iff.mpr
      (mem_interior_iff_mem_nhds.mpr (ball_mem_nhds (f (p, y)) pos)))
  have e := hf.self_of_nhds.continuousAt.tendsto.eventually (one _ rfl)
  -- Further shrink the map domain so χ is one there on the image.
  obtain ⟨r, hr, le, g⟩ := (small_pos.and
    ((eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds pos)).and
      (small_prod (hf.and (hψ.and e))))).exists
  have sp := (ball_subset_ball (x := p) le).trans ball_subset_closedBall
  have k := (Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans g
  exact ⟨_, _, _, _, ⟨isOpen_ball, isOpen_ball, isOpen_ball,
    pw.mono sp ball_subset_closedBall, fun _ hz => (k hz).1, fun _ hz => (k hz).2.1, t,
    fun p hp y hy => (k ⟨hp, hy⟩).2.2,
    fun z hz => b z hz (ball_subset_ball le) (ball_subset_ball le)⟩,
    mem_ball_self hr, mem_ball_self hr,
    (Set.prod_mono sp ball_subset_closedBall).trans d⟩

/-! ## Fourier inversion on the patch -/

/-- Test amplitude times cosine of the given phase up to scaling and shift. -/
@[expose] public def packet (ψ : P × F → ℝ) (φ : F → ℝ) (p : P) (k t : ℝ) (y : F) :=
  φ y * cos (k * ψ (p, y) + t)

private def echo (f : P × F → E) (ψ : P × F → ℝ) (φ : F → ℝ)
    (z : ℝ × E) (t : ℝ) (p : P) :=
  ∫ y, cos (phase f ψ z p y + t) * φ y

-- After Fourier inversion the pullback moment is assembled from two terms (for b = 0
-- and b = π/2). Each is an integral over ξ of the following integrand: the original field
-- enters only via its Fourier coefficient. The other factor is an oscillatory kernel with
-- phase k ψ + ξ·f, integrated against φ.

private def piece (u : A → 𝒲 (P × E → V)) (f : P × F → E) (ψ : P × F → ℝ)
    (χ : E → ℝ) (φ : F → ℝ)
    (a : A) (n : ℕ) (k t b : ℝ) (p : P) (ξ : E) :=
  echo f ψ φ (k, ξ) (t+b) p •
    response .rep (fun x => u a (p, x)) n (waveTest χ ξ b)

private theorem Patch.inv (h : Patch u f ψ active s G D χ)
    (g : Test D φ) (hp : p ∈ s) (a : A) (n : ℕ) (k t : ℝ) :
    (∀ b, Integrable (piece u f ψ χ φ a n k t b p)) ∧
    probe (fun y => seq (u a) n (p, f (p, y))) (packet ψ φ p k t) =
      ((2 * π) ^ Fintype.card ι)⁻¹ •
        ((∫ ξ, piece u f ψ χ φ a n k t 0 p ξ) +
          (∫ ξ, piece u f ψ χ φ a n k t (π/2) p ξ)) := by
  have := IsAxesVolume.haar E
  have := IsAxesVolume.haar F
  let v x := χ x • seq (u a) n (p, x)
  have hv : Test G v := h.test.smul_right (@(h.pw.slice a hp).smooth ⟨n⟩)
  obtain ⟨hv', rec⟩ := Axes.inversion_cos
    (hv.smooth.of_le (WithTop.coe_le_coe.mpr le_top)) hv.compact
  let m (b : ℝ) ξ y := φ y * cos (phase f ψ (k, ξ) p y + (t+b))
  -- Need measurability also as a function of the integration frequency.
  have test b : TestFamily Set.univ D (fun z => m b z.1 z.2) := by
    refine g.mul_family (fun z hz => ?_)
    have c := phase_smooth (h.hf _ ⟨hp, hz.2⟩) (h.hψ _ ⟨hp, hz.2⟩) (k, z.1)
    have s : CAt ⊤ (fun w : E × F => ((p, (k, w.1)), w.2)) z :=
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_fst)).prodMk contDiffAt_snd
    have phase' := c.comp z s
    exact (phase'.add contDiffAt_const).cos
  let w b ξ y := m b ξ y • Axes.cft v b ξ
  -- Absolute integrability for the Fubini calculation comes just from the amplitudes
  -- φ and (Fourier transform of v); no uniform estimates needed here.
  have i b : Integrable (Function.uncurry (w b)) (volume.prod volume) := by
    have c : Continuous (Function.uncurry (m b)) :=
      continuous_iff_continuousAt.mpr fun z =>
        ((test b).smooth z ⟨trivial, trivial⟩).continuousAt
    refine ((hv' b).2.norm.mul_prod g.integrable.norm).mono'
      (c.smul ((hv' b).1.comp continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    dsimp only [Function.uncurry, w, m]
    rw [norm_smul, norm_mul, mul_comm _ ‖Axes.cft v b _‖]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
      (Real.abs_cos_le_one _)) (norm_nonneg _)
  have e b : piece u f ψ χ φ a n k t b p = fun ξ => ∫ y, w b ξ y := by
    funext ξ
    have eq : Axes.cft v b ξ = response .rep (fun x => u a (p, x)) n (waveTest χ ξ b) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp [v, waveTest]
        rw [← mul_smul, mul_comm _ (χ _)]; rfl)
    unfold w
    rw [integral_smul_const, eq]
    simp only [piece, m, echo, mul_comm (φ _)]
  simp_rw [e]
  refine ⟨fun b => (i b).integral_prod_left, ?_⟩
  -- Swap back and reassemble at the image point, by cosine inversion.
  have j' b : Integrable (fun y => ∫ ξ, w b ξ y) := (i b).integral_prod_right
  rw [integral_integral_swap (i _), integral_integral_swap (i (π/2)),
    ← integral_add (j' _) (j' _), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [packet]
  have d b : (∫ ξ, w b ξ y) =
      φ y • ∫ ξ, cos (k * ψ (p, y) + t + Axes.dot ξ (f (p, y)) + b) • Axes.cft v b ξ := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [w, m, phase]
    rw [mul_smul, ← add_assoc, add_right_comm _ _ t]
  rw [d, d, ← smul_add, smul_comm _ (φ y), ← rec]
  rw [mul_smul]
  by_cases z : φ y = 0
  · simp [z]
  · simp [v, h.one p hp y (g.mem z)]

/-! ## Decay on the patch -/

section
omit ι j

variable {I Z : Type} [TopologicalSpace Z]

private def Decay (r : I → ℝ) (K : Set P) (a : I → P → V) (S : Set I) :=
  ∀ n : ℕ, ∃ C, ∀ i ∈ S, ∀ p ∈ K, r i ^ n * ‖a i p‖ ≤ C

private theorem poly_decay_mul {r x y B C : ℝ} {m n : ℕ}
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hy : 0 ≤ y)
    (a : x ≤ B * r^m) (b : r^(n+m) * y ≤ C) :
    r^n * (x * y) ≤ B * C := by
  calc
    _ ≤ r^n * ((B * r^m) * y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a hy)
        (pow_nonneg (zero_le_one.trans hr) _)
    _ = B * (r^(n+m) * y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b hB

-- Both factors grow at most polynomially in r. When r is large, near
-- each direction in a compact set, at least one factor decays rapidly.

private theorem paired {r : I → ℝ} {a : I → P → ℝ} {b : I → P → V}
    (ha : PolyJet s r a) (hb : PolyJet s r b) (hs : IsOpen s)
    (c : IsCompact K) (d : K ⊆ s)
    (z : I → Z) {T} (k : IsCompact T) (low : ∀ i, z i ∉ T → r i ≤ 2)
    (alt : ∀ x ∈ T, ∃ U ∈ 𝓝 x, Decay r K a (z ⁻¹' U) ∨ Decay r K b (z ⁻¹' U))
    (n : ℕ) :
    ∃ C, ∀ i, ∀ p ∈ K, r i ^ n * ‖a i p • b i p‖ ≤ C := by
  have hi : ∀ᶠ w in atTop ×ˢ 𝓝ˢ T, ∀ i, z i = w.2 → ∀ p ∈ K,
      r i ^ n * ‖a i p • b i p‖ ≤ w.1 := by
    refine k.mem_prod_nhdsSet_of_forall (fun x hx => ?_)
    obtain ⟨U, m, e⟩ := alt x hx
    suffices ∃ C, ∀ i, z i ∈ U → ∀ p ∈ K, r i ^ n * ‖a i p • b i p‖ ≤ C by
      obtain ⟨C, f⟩ := this
      filter_upwards [prod_mem_prod (mem_atTop C) m] with w hw i hi p hp
      exact (f i (hi.symm ▸ hw.2) p hp).trans hw.1
    rcases e with e | e
    · obtain ⟨l, B, hB, f⟩ := hb.bd c d []
      obtain ⟨C, g⟩ := e (n+l)
      refine ⟨B*C, fun i h p hp => ?_⟩
      rw [norm_smul, mul_comm _ ‖b i p‖]
      exact poly_decay_mul (ha.ge i) hB (norm_nonneg _) (f i p hp) (g i h p hp)
    · obtain ⟨l, B, hB, f⟩ := ha.bd c d []
      obtain ⟨C, g⟩ := e (n+l)
      refine ⟨B*C, fun i h p hp => ?_⟩
      rw [norm_smul]
      exact poly_decay_mul (ha.ge i) hB (norm_nonneg _) (f i p hp) (g i h p hp)
  obtain ⟨C, g⟩ := hi.curry.exists
  obtain ⟨l, B, hB, f⟩ := (ha.smul hb hs).bd c d []
  refine ⟨max C (2^n * (B * 2^l)), fun i p hp => ?_⟩
  by_cases h : z i ∈ T
  · exact le_max_of_le_left (g.self_of_nhdsSet _ h i rfl p hp)
  · have pw j := pow_le_pow_left₀ (zero_le_one.trans (ha.ge i)) (low i h) j
    exact le_max_of_le_right (mul_le_mul (pw _) ((f i p hp).trans
      (mul_le_mul_of_nonneg_left (pw _) hB)) (norm_nonneg _) (by positivity))

end

-- Bundle the indices of the integrand together for the duration of
-- the decay calculation. r is frequency size plus one; z the corresponding
-- "direction," in our compact annulus when r > 2.

private structure Index (A E : Type) (active : Prop) where
  a : A
  n : ℕ
  k : ℝ
  ok : active ∨ k = 0
  ξ : E
  t : ℝ
  b : ℝ

namespace Index

omit j ι
variable (i : Index A E active)

private def r := 1 + ‖(i.k, i.ξ)‖
private def z := i.r⁻¹ • (i.k, i.ξ)
private theorem ge : 1 ≤ i.r := le_add_of_nonneg_right (norm_nonneg _)
private theorem pos : 0 < i.r := zero_lt_one.trans_le i.ge
private theorem rz : i.r • i.z = (i.k, i.ξ) := smul_inv_smul₀ i.pos.ne' _

private theorem rn : i.r = 1 + i.r * ‖i.z‖ := by
  have h : i.r * ‖i.z‖ = ‖(i.k, i.ξ)‖ := by
    rw [← i.rz, norm_smul, Real.norm_of_nonneg i.pos.le]
  rw [h]; rfl

private theorem bound : ‖i.z‖ ≤ 1 := by
  apply le_of_mul_le_mul_left _ i.pos
  linarith only [i.rn]

private theorem low (h : i.z ∉ directions E active) : i.r ≤ 2 := by
  by_contra! b
  refine h ⟨i.bound, ?_, i.ok.imp_right ?_⟩
  · apply le_of_mul_le_mul_left _ i.pos
    linarith only [b, i.rn]
  · intro e
    simp [z, e]

private theorem snd : i.r • i.z.2 = i.ξ := congrArg Prod.snd i.rz

end Index

namespace Patch

-- The two factors, so `piece` is kernel (`ker`) times Fourier amplitude (`amp`).

private def amp (u : A → 𝒲 (P × E → V)) (χ : E → ℝ)
    (i : Index A E active) (p : P) :=
  response .rep (fun x => u i.a (p, x)) i.n (waveTest χ i.ξ i.b)

private def ker (f : P × F → E) (ψ : P × F → ℝ) (φ : F → ℝ)
    (i : Index A E active) (p : P) :=
  echo f ψ φ (i.k, i.ξ) (i.t+i.b) p

private theorem ker_eq (i : Index A E active) (p : P) :
    ker f ψ φ i p = probe (fun _ => 1)
      (fun y => cos (i.r * phase f ψ i.z p y + (i.t+i.b)) * φ y) := by
  unfold ker echo probe
  rw [← i.rz]
  simp [phase, Axes.smul_dot, mul_add, mul_assoc]

variable (h : Patch u f ψ active s G D χ)
include h

private theorem amp_poly :
    PolyJet s Index.r (amp (active := active) u χ) := by
  have k : ∀ i : Index A E active, i.z.2 ∈ closedBall 0 1 := fun i =>
    mem_closedBall_zero_iff.mpr ((norm_snd_le _).trans i.bound)
  unfold amp
  simp_rw [← Index.snd]
  exact plane_poly h.pw h.hs h.hg .rep h.test Index.a Index.n Index.r Index.b
    (isCompact_closedBall ..) k Index.ge (fun i => (abs_of_pos i.pos).le)

private theorem phase_on (T : Set (ℝ × E)) :
    COn ⊤ (fun w : (P × (ℝ × E)) × F => phase f ψ w.1.2 w.1.1 w.2) ((s ×ˢ T) ×ˢ D) :=
  fun _ hw => phase_smooth (h.hf _ ⟨hw.1.1, hw.2⟩) (h.hψ _ ⟨hw.1.1, hw.2⟩) _

private theorem ker_poly (g : Test D φ) :
    PolyJet s Index.r (ker (active := active) (A := A) f ψ φ) := by
  have a : Action D (probe (fun _ => (1:ℝ))) :=
    action_probe fun _ _ => CAt.const _
  have b := a.constFamily (A := Unit) |>.modulate_poly (h.hs.prod isOpen_univ) h.hd
    (h.phase_on _) g.fixed_family (fun _ : Index A E active => ()) Index.r
    (fun i => i.t+i.b) Index.ge (fun i => (abs_of_pos i.pos).le)
  rw [funext fun i => funext (ker_eq (f := f) (ψ := ψ) (φ := φ) i)]
  exact b.slice (isCompact_closedBall ..) (fun i => mem_closedBall_zero_iff.mpr i.bound)

private theorem rapid (g : Test D φ) (c : IsCompact K) (d : K ⊆ s) (n : ℕ) :
    ∃ C, ∀ i : Index A E active, ∀ p ∈ K,
      i.r ^ n * ‖ker f ψ φ i p • amp u χ i p‖ ≤ C := by
  refine paired (h.ker_poly g) h.amp_poly h.hs c d Index.z compact_directions Index.low ?_ n
  intro z hz
  rcases h.alt z hz with ⟨Γ, m, b⟩ | ⟨j, U, o, m, b⟩
  · refine ⟨_, continuousAt_snd m, Or.inr (fun n => ?_)⟩
    obtain ⟨C, e⟩ := b n χ h.test
    refine ⟨C, fun i hi p hp => ?_⟩
    unfold amp
    rw [← i.snd]
    exact e p (d hp) _ hi _ i.ge _ _ _
  · obtain ⟨T, k, t, l⟩ := exists_compact_subset o m
    refine ⟨T, mem_interior_iff_mem_nhds.mp t, Or.inl (fun n => ?_)⟩
    obtain ⟨C, e⟩ := nonstationary (h.hs.prod o) h.hd (c.prod k)
      (Set.prod_mono d l) (h.phase_on U) j
      (fun _ hw y hy => b _ hw.1 y hy _ hw.2)
      (u := fun _ : Unit => fun _ => (1:ℝ)) (uniform_fixed (fun _ _ => CAt.const _))
      g.fixed_family n
    refine ⟨C, fun i hi p hp => ?_⟩
    rw [ker_eq]
    exact e () (p, i.z) ⟨hp, hi⟩ _ i.ge _

private theorem product_poly (g : Test D φ) :
    PolyJet s Index.r (fun i : Index A E active => fun p => ker f ψ φ i p • amp u χ i p) :=
  (h.ker_poly g).smul h.amp_poly h.hs

-- Have rapid decay in joint frequency for the integrand, using the two-case alternative;
-- now interpolate with the polynomial bounds for all derivatives. In particular
-- we get an integrable majorant in ξ, even requesting decay in k, for each derivative.

private theorem majorant (g : Test D φ) (c : IsCompact K) (d : K ⊆ s)
    (w : List κ) (m : ℕ) :
    ∃ B : E → ℝ, Integrable B ∧ ∀ a n (k : ℝ), (active ∨ k = 0) → ∀ t b, ∀ p ∈ K, ∀ ξ,
      (1+|k|)^m * ‖pds w (fun p => piece u f ψ χ φ a n k t b p ξ) p‖ ≤ B ξ := by
  let l := Fintype.card ι + 1
  obtain ⟨C, e⟩ := (h.product_poly g).interpolate h.hs (fun _ => h.rapid g) c d w (m+l)
  refine ⟨_, (Axes.integrable_weight E).const_mul C, fun a n k ok t b p hp ξ => ?_⟩
  have hξ : 0 < 1 + ‖ξ‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hξ _), mul_right_comm]
  let i : Index A E active := ⟨a, n, k, ok, ξ, t, b⟩
  have le : (1+|k|)^m * (1+‖ξ‖)^l ≤ i.r^(m+l) := by
    rw [pow_add _ m]
    have hk : 0 ≤ 1 + |k| := add_nonneg zero_le_one (abs_nonneg _)
    exact mul_le_mul
      (pow_le_pow_left₀ hk (add_le_add_right (le_max_left ..) _) _)
      (pow_le_pow_left₀ hξ.le (add_le_add_right (le_max_right ..) _) _)
      (pow_nonneg hξ.le _) (pow_nonneg i.pos.le _)
  exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans (e i p hp)

private theorem dom (g : Test D φ) (c : IsCompact K) (d : K ⊆ s)
    (w : List κ) (b : ℝ) :
    ∃ B : E → ℝ, Integrable B ∧ ∀ a n, ∀ p ∈ K, ∀ ξ,
      ‖pds w (fun p => piece u f ψ χ φ a n 0 0 b p ξ) p‖ ≤ B ξ := by
  obtain ⟨B, i, e⟩ := h.majorant g c d w 0
  simp only [pow_zero, one_mul] at e
  exact ⟨B, i, fun a n => e a n 0 (Or.inr rfl) 0 b⟩

/-! ## Convergence and bounds of pullback -/

-- Uniform smoothness of the integrals in the parameter follows by differentiation.

private theorem piece_uniform (g : Test D φ) (b : ℝ) :
    UniformOn s (fun i : A × ℕ => fun p => ∫ ξ, piece u f ψ χ φ i.1 i.2 0 0 b p ξ) := by
  have jet a n p (hp : p ∈ s) : IntJet ⊤ volume (piece u f ψ χ φ a n 0 0 b) p := by
    obtain ⟨K, c, m, d⟩ := exists_compact_subset h.hs hp
    refine intJet_dominated (mem_interior_iff_mem_nhds.mp m)
      (fun _ hq => ((h.inv g (d hq) ..).1 b).aestronglyMeasurable)
      (Eventually.of_forall fun ξ q hq => ?_) (fun w _ => ?_)
    · exact (h.product_poly g).smooth ⟨a, n, 0, Or.inr rfl, ξ, 0, b⟩ q (d hq)
    · obtain ⟨B, i, e⟩ := h.dom g c d w b
      exact ⟨B, i, Eventually.of_forall fun ξ q hq => e a n q hq ξ⟩
  refine ⟨fun i p hp => (jet i.1 i.2 p hp).reg, fun c d w => ?_⟩
  obtain ⟨B, i, e⟩ := h.dom g c d w b
  refine ⟨∫ ξ, B ξ, fun j p hp => ?_⟩
  rw [(jet _ _ p (d hp)).pds w le_top]
  exact norm_integral_le_of_norm_le i (Eventually.of_forall (e _ _ p hp))

-- Pass to the limit using ordinary dominated convergence. Rather than recording
-- the limit formula we record that it's zero if the input distribution is zero.

private theorem limit (g : Test D φ) (a : A) (hp : p ∈ s) :
    ∃ l, Tendsto (seq (probe (fun y => u a (p, f (p, y))) φ)) atTop (𝓝 l) ∧
      ((∀ θ, Test G θ → pair (fun x => u a (p, x)) θ = 0) → l = 0) := by
  let v b ξ := echo f ψ φ (0, ξ) (0+b) p • pair (fun x => u a (p, x)) (waveTest χ ξ b)
  have cv b : Tendsto (fun n => ∫ ξ, piece u f ψ χ φ a n 0 0 b p ξ)
      atTop (𝓝 (∫ ξ, v b ξ)) := by
    obtain ⟨B, i, e⟩ := h.dom g isCompact_singleton (Set.singleton_subset_iff.mpr hp) [] b
    exact tendsto_integral_of_dominated_convergence B
      (fun n => ((h.inv g hp a n ..).1 b).aestronglyMeasurable)
      i (fun n => Eventually.of_forall (e a n p rfl))
      (Eventually.of_forall fun ξ => tendsto_const_nhds.smul
        ((h.pw.slice a hp).pair_tendsto (h.test.wave ξ b)))
  let c := ((2 * π) ^ Fintype.card ι)⁻¹
  refine ⟨_, (((cv 0).add (cv (π/2))).const_smul c).congr (fun n => ?_), ?_⟩
  · have eq := (h.inv g hp a n 0 0).2
    rw [show packet ψ φ p 0 0 = φ by funext y; simp [packet]] at eq
    exact eq.symm
  · intro z
    simp [v, z _ (h.test.wave _ _)]

private theorem family :
    Family s D (fun a => fun z => u a (z.1, f z)) := by
  have sm a [Tick] : COn ⊤ (fun z => u a (z.1, f z)) (s ×ˢ D) := by
    intro z hz
    have e := h.one _ hz.1 _ hz.2
    have m := h.test.mem (e.trans_ne one_ne_zero)
    exact ((h.pw _ hz.1 _ m).smooth a).comp z (contDiffAt_fst.prodMk (h.hf z hz))
  refine ⟨sm, fun a p hp => ⟨slice_smooth (sm a) hp, fun g => ?_⟩, ?_⟩
  · obtain ⟨l, c, -⟩ := h.limit g a hp
    exact converges_of_tendsto c
  · intro φ g
    let c := ((2 * π) ^ Fintype.card ι)⁻¹
    refine (((h.piece_uniform g 0).add (h.piece_uniform g (π/2))).clm
      (c • ContinuousLinearMap.id ℝ V)).congr h.hs (fun i p hp => ?_)
    have eq := (h.inv g hp i.1 i.2 0 0).2
    rw [show packet ψ φ p 0 0 = φ by funext y; simp [packet]] at eq
    exact eq.symm

private theorem packet_bound (on : active) (g : Test D φ)
    (c : IsCompact K) (d : K ⊆ s) (m : ℕ) :
    ∃ C, ∀ a n (k t : ℝ), ∀ p ∈ K,
      (1+|k|)^m * ‖probe (fun y => seq (u a) n (p, f (p, y))) (packet ψ φ p k t)‖ ≤ C := by
  obtain ⟨B, i, e⟩ := h.majorant g c d [] m
  let l := ∫ ξ, B ξ
  refine ⟨‖((2 * π) ^ Fintype.card ι)⁻¹‖ * (l+l), fun a n k t p hp => ?_⟩
  have pos : 0 ≤ (1+|k|)^m := pow_nonneg (add_nonneg zero_le_one (abs_nonneg _)) _
  have le (b : ℝ) : (1+|k|)^m * ‖∫ ξ, piece u f ψ χ φ a n k t b p ξ‖ ≤ l := by
    rw [← Real.norm_of_nonneg pos, ← norm_smul, ← integral_smul]
    apply norm_integral_le_of_norm_le i
    refine Eventually.of_forall fun ξ => ?_
    rw [norm_smul, Real.norm_of_nonneg pos]
    exact e a n k (Or.inl on) t b p hp ξ
  rw [(h.inv g (d hp) a n k t).2, norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (norm_add_le ..) pos).trans ?_) (norm_nonneg _)
  rw [mul_add]; exact add_le_add (le _) (le _)

end Patch

/-! ## Results of the calculation -/

/-- Oscillatory test estimates for the pullback (under the safety condition). -/
public theorem packet_bound
    (h : PWAt u p (f (p, y)))
    (hf : ∀ᶠ z in 𝓝 (p, y), CAt ⊤ f z)
    (hψ : ∀ᶠ z in 𝓝 (p, y), CAt ⊤ ψ z)
    (hn : Safe u f ψ True p y) :
    ∃ K ∈ 𝓝 p, ∃ D ∈ 𝓝 y, ∀ φ, Test D φ → ∀ m : ℕ,
      ∃ C, ∀ a n (k t : ℝ), ∀ p ∈ K,
        (1+|k|)^m * ‖probe (fun y => seq (u a) n (p, f (p, y))) (packet ψ φ p k t)‖ ≤ C := by
  obtain ⟨s, G, D, χ, H, hp, hy, -⟩ := patch_exists hn h hf hψ univ_mem
  obtain ⟨K, c, m, d⟩ := exists_compact_subset H.hs hp
  exact ⟨K, mem_interior_iff_mem_nhds.mp m, D, H.hd.mem_nhds hy,
    fun φ g => H.packet_bound trivial g c d⟩

/-- Pullback condition for the representatives: representative wavefront
avoids the normal set. -/
@[expose] public def Transverse (u : A → 𝒲 (P × E → V)) (f : P × F → E) (p : P) (y : F) :=
  ∀ ξ, PWF u p (f (p, y)) ξ →
    Axes.tr (fderiv ℝ (fun y => f (p, y)) y) ξ ≠ 0

private theorem Transverse.safe (hn : Transverse u f p y) :
    Safe u f (fun _ => 0) False p y := by
  rintro k ξ (h | rfl) ne g
  · contradiction
  · rw [zero_smul, zero_add] at g
    exact ⟨fun h => ne (by rw [h]; rfl), fun h => hn ξ h g⟩

/-- Pullback of families, using unchanged parameters. -/
public theorem pull_same (h : PWAt u p (f (p, y)))
    (hf : ∀ᶠ z in 𝓝 (p, y), CAt ⊤ f z) (hn : Transverse u f p y) :
    PWAt (fun a => fun z => u a (z.1, f z)) p y := by
  obtain ⟨s, G, D, χ, H, hp, hy, -⟩ :=
    patch_exists hn.safe h hf (Eventually.of_forall fun _ => CAt.const _) univ_mem
  exact H.family.pwAt H.hs hp (H.hd.mem_nhds hy)

private theorem pull_zero (h : PWEq u (fun _ _ => 0) p (f (p, y)))
    (hf : ∀ᶠ z in 𝓝 (p, y), CAt ⊤ f z) (hn : Transverse u f p y) :
    PWEq (fun a => fun z => u a (z.1, f z)) (fun _ _ => 0) p y := by
  obtain ⟨s, G, D, χ, H, hp, hy, d⟩ :=
    patch_exists hn.safe h.left hf (Eventually.of_forall fun _ => CAt.const _) h.eq_near
  refine ⟨pull_same h.left hf hn, PWAt.zero, ?_⟩
  filter_upwards [prod_mem_nhds (H.hs.mem_nhds hp) (H.hd.mem_nhds hy)] with z hz a
  have m := H.hd.mem_nhds hz.2
  refine ⟨(H.family.pwAt H.hs hz.1 m).slice a, ⟨D, m, Valid.zero⟩, D, m, fun φ g => ?_⟩
  obtain ⟨l, c, e⟩ := H.limit g a hz.1
  refine Eq.trans ?_ (pair_zero _).symm
  exact (wlim_eq c).trans (e (fun θ t =>
    (WEqOn.pair_eq (fun x hx => d (a := (z.1, x)) ⟨hz.1, hx⟩ a) t).trans (pair_zero _)))

/-- Preservation of weak equivalence when both fields satisfy the condition.
By subtraction, it suffices to check preservation of being equivalent to zero. -/
public theorem eq_pull_same (h : PWEq u v p (f (p, y)))
    (hf : ∀ᶠ z in 𝓝 (p, y), CAt ⊤ f z)
    (hu : Transverse u f p y) (hv : Transverse v f p y) :
    PWEq (fun a => fun z => u a (z.1, f z)) (fun a => fun z => v a (z.1, f z)) p y := by
  have e : PWEq (fun a => u a - v a) (fun _ => 0) p (f (p, y)) := by
    simpa only [sub_self] using h.sub h.right.refl
  have g := pull_zero e hf (fun ξ c =>
    (Front.of_sub c h.left h.right).elim (hu ξ) (hv ξ))
  let U (a : A) : 𝒲 (P × F → V) := fun z => u a (z.1, f z)
  let W (a : A) : 𝒲 (P × F → V) := fun z => v a (z.1, f z)
  change PWEq (fun a => U a - W a) (fun _ => 0) p y at g
  have pw : PWAt W p y := pull_same h.right hf hv
  simpa only [sub_add_cancel, zero_add] using g.add pw.refl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Internal
