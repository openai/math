module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity.VelocityDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierVolume
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.FirstReductionVelocityStrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.GeoAtlasAppendEquiv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusTrace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Velocity averaging: local Fourier tail

On the torus of pairs (x,w), consider a transport field V whose projection
in x is the ray velocity up to scalar. All we ask is C¹ bounds, and that
ray identity need only hold in the fixed region to which we localize.
`tail_est` bounds the high x-frequencies of the average of f by L² norms
of f and its transport derivative.

Based on [V], Appendix C. We use the same mechanism: packet localization
at square-root frequency, freezing, and a velocity strip bound. We need
a much weaker exponent so parameters aren't sharp. Also we work directly
with f, not its band projection, managing the freezing error integrating
by parts. Plan, with t ≥ 1, at frequencies ≥ t^12:

* **Strip**. Freeze the x-velocity at a spatial point. Its pairing with
  normalized frequency is small (≤ t^(-4)) only for w in a set of volume
  ≤ C t^(-2), where we restrict to w reached by the localized field.
  The ray formula may not literally apply at (frozen x, w), but it applies
  after a small radial rescaling in w, which costs only O(t^(-6)) for a
  cell of size t^(-6). The sublevel volume bound reduces to slicing for a
  nonzero quadratic. See `slide`, `resonance`.
* **Cell estimate**. Use multiplier m = (1 + i t^5 ξ⋅b(w))⁻¹ with
  ξ normalized frequency and b frozen velocity. Decompose t f as
  t m f + i t^6 m ξ⋅b f. For the latter, pay freezing error and trade
  frequency for derivatives at cost ≤ t^(-12). See the exact computation in
  `Setup.resolve` (including `zeroTerm`, integration by parts identity).
  For the former, the strip bound lets us absorb the t in fiber L².
  Weighted Bessel estimates then give `cell_bound`.
* **Packets**. Apply with window of scale t^(-6), integrating over centers;
  the window derivative fits the cell estimate with t^(-6) factor on
  the transport. Recover the tail for the unwindowed field by Plancherel in
  the centers and ± symmetry (`spread`), avoiding window frequency leakage
  issues.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price
open MeasureTheory Filter Set Torus
open scoped Real ContDiff Topology ComplexConjugate

@[expose] public section
abbrev Y := X (4+3)
abbrev W := X 3
abbrev A := X 4
abbrev F := Y → ℝ
abbrev Flow := Y → Y
abbrev I := Fin (4+3)
abbrev Lat := Torus.Z 4

def ringSet : Set A := {x | len x ∈ Icc (1/4) 1}
def region : Set Y := {y | y ∈ shell ∧ y.fst ∈ ringSet}

def ray (x : A) (g : Mat (3+1)) (w : W) : A :=
  (len x / Ray.vel g 0 w 0) • Ray.vel g 0 w

def adv (V : Flow) (f : F) : F := fun y =>
  ∑ i, V y i * pd i f y

def mass {d : ℕ} (f : X d → ℝ) := ∫ y, (f y)^2 ∂μ d

/-- Local transport field. -/
structure Model (V : Flow) (K : ℝ) : Prop where
  one : 1 ≤ K
  per : Per V
  smooth : ContDiff ℝ 1 V
  bound (y) : ‖V y‖ ≤ K
  deriv (y) : ‖fderiv ℝ V y‖ ≤ K
  horiz (x : A) : x ∈ ringSet → ∃ g : Mat (3+1),
    Temporal g ∧ temporalSize g ≤ K ∧
    ∀ w, X.append x w ∈ region → (V (X.append x w)).fst = ray x g w

end

section

structure Cell (t : ℝ) (x : A) (f : F) : Prop where
  ring_mem : x ∈ ringSet
  supp : ∀ y ∈ cube (4+3), f y ≠ 0 → y ∈ region ∧ t^6 * ‖y.fst - x‖ ≤ 2

variable {g : Mat (3+1)} {ξ : A}

/-! ### Freezing -/

variable {K t : ℝ} {V : Flow} {x : A} {f : F}

lemma Model.pos (h : Model V K) : 0 < K := zero_lt_one.trans_le h.one

lemma Model.lip (h : Model V K) (y z : Y) : ‖V y - V z‖ ≤ K * ‖y-z‖ := by
  exact (lipschitzWith_of_nnnorm_fderiv_le (C := ⟨K, h.pos.le⟩)
    (h.smooth.differentiable (by simp)) (fun x => h.deriv x)).norm_sub_le y z

def frozen (V : Flow) (x : A) (w : W) := V (X.append x w)

lemma freeze_error (h : Model V K) (hc : Cell t x f) (y : Y)
    (hy : y ∈ cube (4+3)) (nz : f y ≠ 0) :
    t^6 * ‖frozen V x y.snd - V y‖ ≤ 2*K := by
  have e : ‖X.append x y.snd - y‖ = ‖y.fst-x‖ := by
    nth_rw 2 [← X.append_fst_snd y]
    rw [← X.append_sub, X.norm_append, sub_self, norm_zero, max_eq_left (norm_nonneg _),
      norm_sub_rev]
  apply (mul_le_mul_of_nonneg_left (h.lip ..) (by positivity)).trans
  rw [e, mul_left_comm, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (hc.supp _ hy nz).2 h.pos.le

public lemma ray_smul (x : A) {a : ℝ} (ha : 0 < a) (w : W) :
    ray x g (a • w) = ray x g w := by
  have e := Ray.vel_dil g 0 ha.le w
  rw [mul_zero] at e
  rw [ray, ray, e, smul_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [mul_comm a, div_mul_eq_div_div, div_mul_cancel₀ _ ha.ne']

lemma slide (x u : A) (w : W) (hx : x ∈ ringSet) (hy : X.append u w ∈ region) :
    w ≠ 0 ∧ ‖w‖ ≤ 2 ∧ ∃ a > (0 : ℝ),
      X.append x (a • w) ∈ region ∧ ‖a • w - w‖ ≤ 4 * ‖u-x‖ := by
  simp only [region, shell, ringSet, mem_ofPred_eq, X.fst_append, X.snd_append, mem_Icc] at hy hx ⊢
  obtain ⟨⟨w1, w2⟩, u1, u2⟩ := hy
  have up : 0 < len u := by price
  let a := len x / len u
  have e : a * len u = len x := div_mul_cancel₀ _ up.ne'
  have ap : 0 < a := div_pos (by price) up
  refine ⟨len_pos.mp (by price), (norm_le_len w).trans (by price), a, ap, ⟨?_, hx⟩, ?_⟩
  · rw [len_smul, abs_of_pos ap, ← e, mul_left_comm 2]
    exact ⟨by gcongr, by gcongr⟩
  · rw [show a • w - w = (a-1) • w by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    rw [norm_sub_rev]
    apply (mul_le_mul_of_nonneg_left ((norm_le_len w).trans w2) (abs_nonneg _)).trans
    rw [mul_left_comm, ← abs_of_pos up, ← abs_mul, sub_one_mul, e]
    linarith only [(abs_len_sub_len_le x u).trans (len_le_double _)]

def speed (V : Flow) (x ξ : A) (w : W) := ξ ⬝ᵥ (frozen V x w).fst

lemma speed_lip (h : Model V K) (hn : ‖ξ‖ = 1) (u v : W) :
    |speed V x ξ u - speed V x ξ v| ≤ 4*K * ‖u-v‖ := by
  let y := frozen V x u - frozen V x v
  have b : ‖y‖ ≤ K * ‖u-v‖ := by
    simpa [y, frozen, ← X.append_sub, X.norm_append] using h.lip (X.append x u) (X.append x v)
  rw [speed, speed, ← dotProduct_sub, ← X.fst_sub]
  apply (abs_dot_le ξ y.fst).trans
  price only [len_le_double ξ, len_nonneg ξ, hn, len_le_double y.fst, X.norm_fst_le y, b]

lemma vel_bound (K : ℝ) :
    ∃ C > (0 : ℝ), ∀ g : Mat (3+1), Temporal g → temporalSize g ≤ K →
      ∀ w : W, ‖w‖ ≤ 2 → Ray.vel g 0 w 0 ≤ C := by
  obtain ⟨b, hb⟩ :=
    ((isCompact_temporal 3 K).prod (isCompact_closedBall (0 : W) 2)).exists_bound_of_continuousOn
      (f := fun p => Ray.vel p.1 0 p.2)
      (fun p hp => (Ray.continuousAt_null_vel hp.1.1 p.2).continuousWithinAt)
  refine ⟨max 1 b, by positivity, fun g hg hK w hw => ?_⟩
  have v := hb (g, w) ⟨⟨hg, hK⟩, by simpa using hw⟩
  exact le_trans (le_abs_self _) ((norm_le_pi_norm _ _).trans (v.trans (le_max_right ..)))

def strip (g : Mat (3+1)) (ξ : A) (r : ℝ) : Set W :=
  {w | ‖w‖ ≤ 2 ∧ |ξ ⬝ᵥ Ray.vel g 0 w| ≤ r}

lemma strip_bound (K B : ℝ) (pos : 0 ≤ B) :
    ∃ D : ℝ, ∀ g : Mat (3+1), Temporal g → temporalSize g ≤ K →
      ∀ ξ : A, ‖ξ‖ = 1 → ∀ t : ℝ, 0 < t → t^2 * (μ 3).real (strip g ξ (B/t^4)) ≤ D := by
  obtain ⟨C, _, h⟩ := Ray.vel_strip K 2
  refine ⟨C * √B, fun g hg hK ξ hn t ht => ?_⟩
  let S := strip g ξ (B/t^4)
  have sub : S ⊆ Metric.closedBall 0 2 := fun _ h => by simpa using h.1
  have le : (μ 3).real S ≤ volume.real S :=
    ENNReal.toReal_mono ((measure_mono sub).trans_lt (measure_closedBall_lt_top ..)).ne
      (((μ_le_restrict 3).trans Measure.restrict_le_self) S)
  have b := le.trans (h g hg hK ξ hn _ (by positivity))
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg t)).trans (le_of_eq ?_)
  rw [Real.sqrt_div pos, show t^4 = (t^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  field_simp

/-- Near-resonant speeds over the support fit in one small set per frequency. -/
lemma resonance (K : ℝ) (kp : 0 < K) :
    ∃ D : ℝ, ∀ {t} (_ : 1 ≤ t) {V} (_ : Model V K) {x f} (_ : Cell t x f)
      {ξ} (_ : ‖ξ‖ = 1), ∃ S : Set W,
      MeasurableSet S ∧ t^2 * (μ 3).real S ≤ D ∧
      ∀ u w, X.append u w ∈ cube (4+3) → f (X.append u w) ≠ 0 →
        t^4 * |speed V x ξ w| ≤ 1 → w ∈ S := by
  obtain ⟨C, cp, B⟩ := vel_bound K
  obtain ⟨D, b⟩ := strip_bound K (4*C*(1+32*K)) (by positivity)
  refine ⟨D, ?_⟩
  intro t ht V h x f hc ξ hn
  obtain ⟨g, hg, gt, e⟩ := h.horiz x hc.ring_mem
  have tp : 0 < t := by linarith only [ht]
  let S := strip g ξ (4*C*(1+32*K)/t^4)
  refine ⟨_, measurableSet_toMeasurable (μ 3) S, ?_, fun u w hw nz hs => subset_toMeasurable _ S ?_⟩
  · simpa [measureReal_def] using b _ hg gt _ hn _ tp
  obtain ⟨hy, d⟩ := hc.supp _ hw nz
  rw [X.fst_append] at d
  obtain ⟨ne, m, a, p, hy', l⟩ := slide x u w hc.ring_mem hy
  have s' : t^4 * |speed V x ξ (a • w)| ≤ 1+32*K := by
    have d4 := (mul_le_mul (pow_le_pow_right₀ ht (by decide : 4 ≤ 6)) l
      (norm_nonneg _) (by positivity))
    have lip := (abs_sub_abs_le_abs_sub ..).trans (speed_lip (x := x) h hn (a • w) w)
    have m4 : t^4 * ‖a • w - w‖ ≤ 8 := by linarith only [d4, d]
    linarith only [hs, mul_le_mul_of_nonneg_left lip (show 0 ≤ t^4 by positivity),
      mul_le_mul_of_nonneg_left m4 kp.le]
  rw [speed, frozen, e _ hy', ray_smul _ p, ray, dotProduct_smul, smul_eq_mul] at s'
  refine ⟨m, ?_⟩
  have vp := Ray.vel_pos hg ((Ray.radicand_zero_pos hg).mpr ne)
  rw [abs_mul, abs_of_nonneg (div_nonneg (len_nonneg _) vp.le)] at s'
  field_simp at s' ⊢
  price only [B g hg gt w m, vp, hc.ring_mem.1, s', tp, kp]

lemma frozen_c (h : Model V K) (x : A) : ContDiff ℝ 1 (frozen V x) :=
  h.smooth.comp (X.contDiff_append.comp (contDiff_const.prodMk contDiff_id))

/-! ### Bessel's inequality, also with weights in the fibers -/

@[expose] public def liftK (k : Lat) := Fin.append k (0 : Torus.Z 3)
def coef (k : Lat) (u : Y → ℂ) := fc u (liftK k)
def partX (k : Lat) (f : F) (w : W) := fcr (fun x => f (X.append x w)) k

lemma mass_nonneg {d : ℕ} (f : X d → ℝ) : 0 ≤ mass f :=
  integral_nonneg fun _ => sq_nonneg _

lemma mass_plan {d : ℕ} {f : X d → ℝ} (hf : Continuous f) :
    HasSum (fun k => ‖fcr f k‖^2) (mass f) := by
  have h := plancherel (memLp_μ (Complex.continuous_ofReal.comp hf) 2)
  simpa only [mass, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using! h

lemma fiber_id (k : Lat) {m : W → ℂ} (mc : Continuous m) (hf : Continuous f) :
    coef k (fun y => m y.snd * f y) = ∫ w, m w * partX k f w ∂μ 3 := by
  have c : Continuous (fun y : Y => m y.snd * (f y : ℂ)) :=
    (mc.comp X.continuous_snd).mul (Complex.continuous_ofReal.comp hf)
  rw [coef, liftK, fc_append_symm (integrable_μ c), fc_apply_zero]
  simp only [X.snd_append]
  congr 1
  funext w
  rw [fc_const_mul]; rfl

lemma part_cont (k : Lat) (hf : Continuous f) : Continuous (partX k f) :=
  continuous_fc_slice (Complex.continuous_ofReal.comp hf) k

lemma part_support (k : Lat) (w : W) (nz : partX k f w ≠ 0) :
    ∃ x ∈ cube 4, f (X.append x w) ≠ 0 := by
  by_contra! h
  apply nz
  unfold partX fcr fc
  apply integral_eq_zero_of_ae
  filter_upwards [ae_cube 4] with x hx using by simp [h x hx]

lemma part_bessel (hf : Continuous f) (S : Finset Lat) :
    (∑ k ∈ S, ∫ w, ‖partX k f w‖^2 ∂μ 3) ≤ mass f := by
  have hi : Integrable (fun y => f y ^ 2) (μ (4+3)) := integrable_μ (hf.pow _)
  have i (k : Lat) : Integrable (fun w => ‖partX k f w‖^2) (μ 3) :=
    integrable_μ ((part_cont k hf).norm.pow _)
  rw [← integral_finsetSum S (fun k _ => i k), mass, integral_μ_append_symm hi]
  apply integral_mono
  · exact integrable_finsetSum S (fun k _ => i k)
  · exact integrable_μ (continuous_integral_μ (f := fun (w : W) (x : A) => f (X.append x w)^2)
      ((hf.comp (X.continuous_append.comp continuous_swap)).pow _))
  · intro w
    have p := mass_plan (hf.comp
      (X.continuous_append.comp (continuous_id.prodMk (continuous_const (y := w)))))
    exact (p.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq p.tsum_eq

/-- L² cost for the fiber multiplier where the field can contribute. -/
def Cheap (m : W → ℂ) (f : F) (L : ℝ) : Prop :=
  Continuous m ∧ ∃ e : W → ℝ, MemLp e 2 (μ 3) ∧ norm2 (μ 3) e ≤ L ∧
    ∀ x w, X.append x w ∈ cube (4+3) → f (X.append x w) ≠ 0 → ‖m w‖ ≤ e w

lemma weighted (k : Lat) {L : ℝ} {m : W → ℂ} (c : Cheap m f L) (hf : Continuous f) :
    ‖coef k (fun y => m y.snd * f y)‖^2 ≤ L^2 * (∫ w, ‖partX k f w‖^2 ∂μ 3) := by
  obtain ⟨mc, e, i, b, h⟩ := c
  rw [fiber_id k mc hf, ← norm2_sq, ← mul_pow]
  gcongr
  apply le_trans _ (mul_le_mul_of_nonneg_right b (norm2_nonneg ..))
  apply norm_integral_le_norm2_mul i (memLp_μ (part_cont k hf) 2)
  filter_upwards [ae_cube 3] with w hw
  rw [norm_mul]
  by_cases nz : partX k f w = 0
  · simp [nz]
  obtain ⟨x, hx, hf'⟩ := part_support k w nz
  gcongr
  exact (h x w ((append_cube ..).mpr ⟨hx, hw⟩) hf').trans (le_abs_self _)

section
variable {S : Finset Lat} {B C D L : ℝ}
abbrev TestSeq := Lat → Y → ℂ

/-- A term we can afford. Its coefficient at each flat mode may involve
a multiplier depending on the mode; the claim is on the sum of squares
of the coefficients, relative to basic budget `B`. The constant `C`
here is explicit to make dependencies transparent; in the end we only
care it's uniform. `cont` lets us use linearity to add billable terms. -/
structure Bill (S : Finset Lat) (B : ℝ) (u : TestSeq) (C : ℝ) : Prop where
  cont : ∀ k ∈ S, Continuous (u k)
  bound : ∑ k ∈ S, ‖coef k (u k)‖^2 ≤ C * B

lemma Bill.add {u v : TestSeq} (h : Bill S B u C) (q : Bill S B v D) :
    Bill S B (fun k y => u k y + v k y) (2*(C+D)) := by
  refine ⟨fun k hk => (h.cont k hk).add (q.cont k hk), ?_⟩
  rw [mul_assoc, add_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add h.bound q.bound) (by norm_num))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [coef, fc_add (integrable_μ (h.cont k hk)) (integrable_μ (q.cont k hk)), Pi.add_apply,
    ← coef, ← coef]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
  linarith only [sq_nonneg (‖coef k (u k)‖-‖coef k (v k)‖)]

lemma bill_sum {u : I → TestSeq} (h : ∀ i, Bill S B (u i) C) :
    Bill S B (fun k y => ∑ i, u i k y) (49*C) := by
  refine ⟨fun k hk => continuous_finsetSum _ fun i _ => (h i).cont k hk, ?_⟩
  calc
    _ ≤ ∑ k ∈ S, 7 * ∑ i, ‖coef k (u i k)‖^2 := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [coef, fc_sum _ (fun i _ => integrable_μ ((h i).cont k hk)), Finset.sum_apply]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _).trans
      simpa [I, coef] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
        (fun i => ‖coef k (u i k)‖)
    _ = 7 * ∑ i, ∑ k ∈ S, ‖coef k (u i k)‖^2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 7 * ∑ _i : I, C * B := by gcongr with i; exact (h i).bound
    _ = _ := by simp [I]; ring

def weight (m : Lat → W → ℂ) (f : F) : TestSeq := fun k y => m k y.snd * f y

lemma bill_weight {m : Lat → W → ℂ}
    (hf : Continuous f) (b : mass f ≤ C * B) (q : ∀ k ∈ S, Cheap (m k) f L) :
    Bill S B (weight m f) (L^2*C) := by
  refine ⟨fun k hk => ((q k hk).1.comp X.continuous_snd).mul
    (Complex.continuous_ofReal.comp hf), ?_⟩
  apply (Finset.sum_le_sum (fun k hk => weighted k (q k hk) hf)).trans
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((part_bessel hf S).trans b) (sq_nonneg _)

lemma cheap_of_bound {m : W → ℂ} (hc : Continuous m) (h : ∀ w, ‖m w‖ ≤ L) :
    Cheap m f L := by
  have lp := (norm_nonneg _).trans (h 0)
  exact ⟨hc, fun _ => L, memLp_const _, by simp [norm2_const, abs_of_nonneg lp],
    fun _ w _ _ => h w⟩

lemma mass_bound {g : F} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ y ∈ cube (4+3), |g y| ≤ L * |f y|) :
    mass g ≤ L^2 * mass f := by
  rw [mass, mass, ← integral_const_mul]
  refine integral_mono_ae (integrable_μ (hg.pow 2)) ((integrable_μ (hf.pow 2)).const_mul _) ?_
  filter_upwards [ae_cube (4+3)] with y hy
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h y hy) 2
end

/-! ### Cell identity from integration by parts -/

def dir (k : Lat) : A := ‖k‖⁻¹ • lat k
def comp (k : Lat) (i : I) : ℝ := ‖k‖⁻¹ * liftK k i

lemma dir_norm {k : Lat} (p : 0 < ‖k‖) : ‖dir k‖ = 1 := by
  rw [dir, norm_smul, norm_lat, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ p.ne']

lemma speed_eq (k : Lat) (V : Flow) (x : A) (w : W) :
    speed V x (dir k) w = ∑ i : I, comp k i * frozen V x w i := by
  rw [speed, Fin.sum_univ_add]
  simp [dir, comp, liftK, dotProduct, X.fst, lat]

lemma comp_le {k : Lat} (p : 0 < ‖k‖) (i : I) : |comp k i| ≤ 1 := by
  refine Fin.addCases (motive := fun i => |comp k i| ≤ 1) ?_ ?_ i
  · intro j
    simpa [dir, lat, comp, liftK] using (norm_le_pi_norm (dir k) j).trans (dir_norm p).le
  · intro j; simp [comp, liftK]

public lemma cpd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Y → E}
    (hg : ContDiff ℝ 1 g) (i : I) : Continuous (pd i g) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

def slot (V : Flow) (i : I) : F := fun y => V y i

lemma slot_c (h : Model V K) (i : I) : ContDiff ℝ 1 (slot V i) :=
  ((ContinuousLinearMap.proj i : Y →L[ℝ] ℝ).contDiff).comp h.smooth

lemma adv_cont {V : Flow} (hv : Continuous V) (hf : ContDiff ℝ 1 f) :
    Continuous (adv V f) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hv).mul (cpd hf i)

/-! Everything at one cell, and a generic finite set of frequencies on which
`cell_bound` estimates the flat coefficients (i.e., coefficients on the zero
fiber-frequency slice). Only `K` is fixed in the uniform estimate.

`res` below is the multiplier m. After its basic bounds comes the cost accounting
behind the resolvent decomposition. The null term `zeroTerm` lets us handle the
decomposition via a simple pointwise identity (`resolve`), adding up billable terms
of `weight` form, i.e., cheap fiber multiplier times a frequency-independent field:

* `small`: t m f (uses resonance)
* `drift`: freezing error (field has a t^6-scaled velocity difference)
* `source`: field `src` is the down-scaled advection
* `lower`: derivative hit velocity instead of f
* `fluxErr`: derivative hit m.
-/

structure Setup (K : ℝ) where
  t : ℝ
  V : Flow
  x : A
  f : F
  S : Finset Lat
  ht : 1 ≤ t
  h : Model V K
  hc : Cell t x f
  hf : ContDiff ℝ 1 f
  pf : Per f
  high (k) : k ∈ S → t^12 ≤ ‖k‖

namespace Setup
variable (p : Setup K)
lemma tp : 0 < p.t := zero_lt_one.trans_le p.ht

lemma nk {k : Lat} (hk : k ∈ p.S) : 0 < ‖k‖ :=
  (pow_pos p.tp 12).trans_le (p.high k hk)

section
variable (k : Lat)

def den (w : W) : ℂ :=
  1 + Complex.I * p.t^5 * speed p.V p.x (dir k) w
def res (w : W) := (p.den k w)⁻¹

lemma den_lower (w : W) :
    1 ≤ ‖p.den k w‖ ∧ |p.t^5 * speed p.V p.x (dir k) w| ≤ ‖p.den k w‖ := by
  rw [den, mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  generalize p.t^5 * _ = a
  exact ⟨by simpa using Complex.re_le_norm (1 + Complex.I * a),
    by simpa using Complex.abs_im_le_norm (1 + Complex.I * a)⟩

lemma den_ne (w : W) : p.den k w ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (den_lower ..).1)

lemma res_bound (w : W) : ‖p.res k w‖ ≤ 1 := by
  rw [res, norm_inv]
  exact inv_le_one_of_one_le₀ (den_lower ..).1

lemma res_small {w : W} (hs : 1 ≤ p.t^4 * |speed p.V p.x (dir k) w|) :
    p.t * ‖p.res k w‖ ≤ 1 := by
  have b := p.den_lower k w
  have tp := p.tp
  rw [res, norm_inv, ← div_eq_mul_inv]
  apply (div_le_one (by linarith [b.1])).mpr
  apply le_trans _ b.2
  rw [abs_mul, abs_of_pos (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs tp.le]

lemma res_c : ContDiff ℝ 1 (p.res k) := by
  have s : ContDiff ℝ 1 (speed p.V p.x (dir k)) :=
    (contDiff_dot.comp (contDiff_const.prodMk (X.contDiff_fst.comp (frozen_c p.h p.x))) :)
  exact (contDiff_const.add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp s))).inv
    (p.den_ne k)

lemma res_deriv (hk : k ∈ p.S) (w : W) :
    ‖fderiv ℝ (p.res k) w‖ ≤ p.t^5 * (4*K) := by
  have tp := p.tp
  have kp := p.h.pos
  apply norm_fderiv_le_of_lipschitz ℝ (C := ⟨_, by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm, res, res, inv_sub_inv (p.den_ne k u) (p.den_ne k v),
    norm_div, norm_mul]
  rw [norm_sub_rev]
  refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
    (den_lower ..).1 (den_lower ..).1)).trans ?_
  rw [den, den, add_sub_add_left_eq_sub, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul,
    norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tp,
    Complex.norm_I, one_mul]
  change _ ≤ p.t^5 * (4*K) * _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (speed_lip p.h (dir_norm (p.nk hk)) _ _) (by positivity)

lemma res_per :
    Per (fun y : Y => p.res k y.snd) := by
  intro y m
  obtain ⟨j, l, rfl⟩ := exists_freq_append m
  simp only [step_append, X.snd_add, X.snd_append, res, den, speed, frozen]
  have e := p.h.per.append_right p.x y.snd l
  dsimp only at e; rw [e]

def dr (i : I) (w : W) :=
  fderiv ℝ (p.res k) w (axis Y i).snd

lemma dr_pd (i : I) (y : Y) :
    pd i (fun y : Y => p.res k y.snd) y = p.dr k i y.snd := by
  have dh := ((p.res_c k).differentiable (by simp) ((X.sndL 4 3) y)).hasFDerivAt
  exact (pd_of i (dh.comp y (X.sndL 4 3).hasFDerivAt) :)

lemma dr_c (i : I) :
    Continuous (p.dr k i) :=
  ((p.res_c k).continuous_fderiv (by simp)).clm_apply continuous_const

lemma dr_bd (hk : k ∈ p.S) (i : I) (w : W) :
    ‖p.dr k i w‖ ≤ p.t^5 * (4*K) := by
  apply (ContinuousLinearMap.le_opNorm ..).trans
  apply le_trans _ (p.res_deriv k hk w)
  exact mul_le_of_le_one_right (norm_nonneg _) ((X.norm_snd_le _).trans (norm_axis_pi i).le)
end

def a (k : Lat) := p.t^6 / ‖k‖
def vf (i : I) : F := slot p.V i * p.f
def src : F := fun y => (p.t^6)⁻¹ * adv p.V p.f y
def B := mass p.f + mass p.src
def flux (i : I) (k : Lat) (y : Y) : ℂ := p.vf i y • p.res k y.snd
def zeroTerm (i : I) : TestSeq := fun k y =>
  p.a k * (Complex.I * liftK k i * p.flux i k y - pd i (p.flux i k) y)

lemma vf_c (i : I) : ContDiff ℝ 1 (p.vf i) := (slot_c p.h i).mul p.hf

lemma flux_c (i : I) (k : Lat) : ContDiff ℝ 1 (p.flux i k) :=
  (p.vf_c i).smul ((p.res_c k).comp X.contDiff_snd)

lemma zero_bill (i : I) : Bill p.S p.B (p.zeroTerm i) 0 := by
  refine ⟨fun k _ => continuous_const.mul
    ((continuous_const.mul (p.flux_c i k).continuous).sub (cpd (p.flux_c i k) i)), ?_⟩
  rw [zero_mul]; apply le_of_eq; apply Finset.sum_eq_zero
  intro k _
  have pv : Per (p.vf i) := (p.h.per.comp (fun y => y i)).mul p.pf
  have per : Per (p.flux i k) := by
    intro y l
    have e := p.res_per k y l
    dsimp only at e
    rw [flux, flux, e, pv y l]
  unfold coef zeroTerm
  rw [fc_const_mul,
    fc_sub ((integrable_μ (p.flux_c i k).continuous).const_mul _)
      (integrable_μ (cpd (p.flux_c i k) i)), fc_const_mul,
      fc_pd per (p.flux_c i k)]
  simp [dp]

lemma flux_pd (i : I) (k : Lat) (y : Y) :
    pd i (p.flux i k) y =
      (pd i (slot p.V i) y * p.f y + slot p.V i y * pd i p.f y) • p.res k y.snd +
      p.vf i y • p.dr k i y.snd := by
  have d : DifferentiableAt ℝ (fun y : Y => p.res k y.snd) y :=
    ((p.res_c k).comp X.contDiff_snd).differentiable one_ne_zero y
  have e'' : pd i (p.vf i) y =
      pd i (slot p.V i) y * p.f y + slot p.V i y * pd i p.f y :=
    pd_mul i ((slot_c p.h i).differentiable (by simp) y) (p.hf.differentiable (by simp) y)
  unfold flux
  rw [pd_smul i ((p.vf_c i).differentiable one_ne_zero y) d, dr_pd, e'']

def err (i : I) : F := fun y =>
  p.t^6 * (frozen p.V p.x y.snd i - p.V y i)

def small := weight (fun k w => p.t * p.res k w) p.f
def drift (i : I) := weight (fun k w => Complex.I * comp k i * p.res k w) (p.err i * p.f)
def fluxErr (i : I) := weight (fun k w => p.a k * p.dr k i w) (p.vf i)
def lower (i : I) := weight (fun k w => p.a k * p.res k w) (fun y => pd i (slot p.V i) y * p.f y)
def source := weight (fun k w => p.a k * p.t^6 * p.res k w) p.src

def slotTerm (i : I) : TestSeq := fun k y =>
  p.zeroTerm i k y + p.fluxErr i k y + p.lower i k y + p.drift i k y

lemma slotTerm_eq (i : I) (k : Lat) (y : Y) :
    p.slotTerm i k y =
      (Complex.I * p.t^6 * p.res k y.snd * p.f y) *
        ((comp k i * frozen p.V p.x y.snd i : ℝ) : ℂ) -
      p.a k * p.res k y.snd * ((p.V y i * pd i p.f y : ℝ) : ℂ) := by
  rw [slotTerm, zeroTerm, flux_pd]
  unfold fluxErr lower drift weight flux err
  simp only [vf, slot, Pi.mul_apply, a, comp, Complex.real_smul]
  push_cast
  ring

lemma source_eq (k : Lat) (y : Y) :
    p.source k y = p.a k * p.res k y.snd * adv p.V p.f y := by
  unfold source weight src
  push_cast
  have nz : (p.t : ℂ) ≠ 0 := by exact_mod_cast p.tp.ne'
  field_simp

/-- Resolvent identity. `slotTerm` includes a null term at this Fourier mode. -/
lemma resolve (k : Lat) (y : Y) :
    p.small k y + ((∑ i, p.slotTerm i k y) + p.source k y) = (p.t : ℂ) * p.f y := by
  simp only [slotTerm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    source_eq, ← speed_eq, adv, sub_add_cancel]
  unfold small weight
  have e : p.den k y.snd * p.res k y.snd = 1 :=
    mul_inv_cancel₀ (p.den_ne k _)
  unfold den at e
  linear_combination (p.t : ℂ) * (p.f y : ℂ) * e

lemma a6 {k : Lat} (hk : k ∈ p.S) : |p.a k| * p.t^6 ≤ 1 := by
  have tp := p.tp; have n := p.nk hk
  rw [a, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_one n, ← pow_add]
  exact p.high k hk

lemma bf : mass p.f ≤ p.B := le_add_of_nonneg_right (mass_nonneg _)

lemma pay_error {g : F} {m : Lat → W → ℂ} {C L : ℝ} (c : Continuous g)
    (bd : ∀ y ∈ cube (4+3), p.f y ≠ 0 → |g y| ≤ C)
    (q : ∀ k ∈ p.S, Cheap (m k) (g*p.f) L) :
    Bill p.S p.B (weight m (g*p.f)) (L^2*C^2) := by
  have d := c.mul p.hf.continuous
  refine bill_weight d ?_ q
  apply le_trans _ (mul_le_mul_of_nonneg_left p.bf (sq_nonneg _))
  refine mass_bound p.hf.continuous d ?_
  intro y hy
  rw [Pi.mul_apply, abs_mul]
  by_cases z : p.f y = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_right (bd y hy z) (abs_nonneg _)

lemma cheap_res {k : Lat} {z : ℂ} {f : F} (hz : ‖z‖ ≤ 1) :
    Cheap (fun w => z * p.res k w) f 1 := by
  apply cheap_of_bound (continuous_const.mul (p.res_c k).continuous)
  intro w
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (res_bound ..)

lemma a_le {k : Lat} (hk : k ∈ p.S) {b : ℝ} (hb : b ≤ p.t^6) : |p.a k| * b ≤ 1 :=
  (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (p.a6 hk)

lemma drift_bill (i : I) :
    Bill p.S p.B (p.drift i) (1^2 * (2*K)^2) := by
  have c : Continuous (p.err i) := continuous_const.mul
      (((continuous_apply i).comp ((frozen_c p.h p.x).continuous.comp X.continuous_snd)).sub
        ((continuous_apply i).comp p.h.smooth.continuous))
  apply p.pay_error c
  · intro y hy z
    rw [err, abs_mul, abs_of_pos (pow_pos p.tp 6)]
    exact le_trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (_ - _ : Y) i)
      (by positivity)) (freeze_error p.h p.hc y hy z)
  · intro k hk
    apply cheap_res
    simpa using comp_le (p.nk hk) i

lemma lower_bill (i : I) : Bill p.S p.B (p.lower i) (1^2 * K^2) := by
  apply p.pay_error (cpd (slot_c p.h i) i)
  · intro y _ _
    unfold slot
    rw [pd_apply i (p.h.smooth.differentiable one_ne_zero y)]
    exact (norm_le_pi_norm _ i).trans ((norm_pd_le ..).trans (p.h.deriv y))
  · intro k hk
    apply cheap_res
    simpa using p.a_le hk (one_le_pow₀ p.ht)

lemma fluxErr_bill (i : I) : Bill p.S p.B (p.fluxErr i) ((4*K)^2 * K^2) := by
  have kp := p.h.pos
  apply p.pay_error (slot_c p.h i).continuous
  · exact fun y _ _ => (norm_le_pi_norm _ i).trans (p.h.bound y)
  · intro k hk
    apply cheap_of_bound (continuous_const.mul (p.dr_c k i))
    intro w
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left
      (p.dr_bd k hk i w) (abs_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity)
      (p.a_le hk (pow_le_pow_right₀ p.ht (by decide : 5 ≤ 6)))

lemma source_bill : Bill p.S p.B p.source (1^2 * 1) := by
  apply bill_weight (continuous_const.mul (adv_cont p.h.smooth.continuous p.hf))
  · rw [one_mul]
    exact le_add_of_nonneg_left (mass_nonneg _)
  · intro k hk
    apply cheap_res
    simpa [abs_of_pos p.tp] using p.a6 hk

lemma small_bill (kp : 0 < K) : ∃ D : ℝ, ∀ p : Setup K, Bill p.S p.B p.small D := by
  obtain ⟨C, h⟩ := resonance K kp
  refine ⟨(1+√C)^2*1, fun p => bill_weight p.hf.continuous
    (by rw [one_mul]; exact p.bf) ?_⟩
  intro k hk
  obtain ⟨T, m, b, e⟩ := h p.ht p.h p.hc (dir_norm (p.nk hk))
  -- Charge a constant plus a spike on the resonance set.
  let w := T.indicator (fun _ => p.t)
  have i : MemLp w 2 (μ 3) := (memLp_const _).indicator m
  have n : ∀ u, 0 ≤ w u := indicator_nonneg (fun _ _ => p.tp.le)
  refine ⟨continuous_const.mul (p.res_c k).continuous, fun u => 1 + w u,
    ((memLp_const (1 : ℝ)).add i :), ?_, ?_⟩
  · apply (norm2_add_le' (memLp_const _) i).trans
    apply add_le_add (by simp [norm2_const])
    unfold w
    rw [norm2_indicator m, norm2_const, measureReal_restrict_apply_univ,
      mul_comm, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt b
  · intro u v huv nz
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.tp]
    rcases le_total (p.t^4 * |speed p.V p.x (dir k) v|) 1 with near | far
    · have eq : w v = p.t := indicator_of_mem (e u v huv nz near) _
      rw [eq]
      exact (mul_le_of_le_one_right p.tp.le (res_bound ..)).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (p.res_small k far).trans (le_add_of_nonneg_right (n v))

lemma final_bill (kp : 0 < K) :
    ∃ D, ∀ p : Setup K, Bill p.S p.B (fun _ y => (p.t : ℂ) * p.f y) D := by
  obtain ⟨C, h⟩ := small_bill kp
  have e (p : Setup K) : (fun _ : Lat => fun y => (p.t : ℂ) * p.f y) =
      (fun k y => p.small k y + ((∑ i, p.slotTerm i k y) + p.source k y)) :=
    funext fun k => funext fun y => (p.resolve k y).symm
  simp only [e]
  exact ⟨_, fun p => (h p).add ((bill_sum (fun i =>
    (((p.zero_bill i).add (p.fluxErr_bill i)).add (p.lower_bill i)).add (p.drift_bill i))).add
    p.source_bill)⟩

end Setup

lemma cell_bound (K : ℝ) (kp : 0 < K) :
    ∃ D > (0 : ℝ), ∀ {t} (_ : 1 ≤ t) {V} (_ : Model V K)
      {x f} (_ : Cell t x f) (_ : ContDiff ℝ 1 f) (_ : Per f)
      (S : Finset Lat) (_ : ∀ k ∈ S, t^12 ≤ ‖k‖),
      t^2 * (∑ k ∈ S, ‖fcr f (Fin.append k (0 : Torus.Z 3))‖^2) ≤
        D * (mass f + ((t^6)⁻¹)^2 * mass (adv V f)) := by
  obtain ⟨D, h⟩ := Setup.final_bill kp
  refine ⟨max 1 D, by positivity, ?_⟩
  intro t ht V m x f hc hf pf S hs
  let p : Setup K := ⟨t, V, x, f, S, ht, m, hc, hf, pf, hs⟩
  have b : p.B = mass f + (t^6)⁻¹^2 * mass (adv V f) := by
    simp [Setup.B, Setup.src, p, mass, mul_pow, integral_const_mul]
  rw [← b, Finset.mul_sum]
  have nn : 0 ≤ p.B := add_nonneg (mass_nonneg _) (mass_nonneg _)
  apply le_trans _ ((h p).bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) nn))
  apply le_of_eq
  apply Finset.sum_congr (show S = p.S from rfl); intro k _
  rw [coef, fc_const_mul]
  simp [liftK, p, fcr, mul_pow]

end

/-! ### Packets and recovery -/

def cost (r : ℝ) (b : A → ℝ) (x : A) := (b x)^2 + (r⁻¹ * ‖fderiv ℝ b x‖)^2

structure Window (r : ℝ) (b : A → ℝ) (C : ℝ) : Prop where
  per : Per b
  c : ContDiff ℝ 1 b
  pos : 0 < mass b
  support (x : A) : ‖x‖ < 5 → b x ≠ 0 → r * ‖x‖ ≤ 1
  total : (∫ x, cost r b x ∂μ 4) ≤ C * mass b

public lemma integral_scale {d : ℕ} {p q : X d → ℝ} {r : ℝ} (rp : 0 < r)
    (e : EqOn p (fun x => q (r • x)) (cube d)) (van : ∀ x, x ∉ cube d → q (r • x) = 0) :
    (∫ x, p x ∂μ d) = cvol d * (r ^ d)⁻¹ * ∫ x, q x := by
  rw [integral_μ, setIntegral_congr_fun (measurableSet_cube _) e,
    setIntegral_eq_integral_of_forall_compl_eq_zero van,
    volume.integral_comp_smul_of_nonneg q r (hR := rp.le),
    show Module.finrank ℝ (X d) = d by simp [X],
    smul_eq_mul, smul_eq_mul, ← mul_assoc]

lemma windows : ∃ C > (0 : ℝ), ∀ r ≥ 1, ∃ b, Window r b C := by
  obtain ⟨f, h⟩ := exists_contDiff_tsupport_subset (n := 1)
    (Metric.closedBall_mem_nhds (0 : A) zero_lt_one)
  obtain ⟨s, k, c, _, z⟩ := h
  let E := ∫ x, (f x)^2
  let D := ∫ x, cost 1 f x
  have cf : Continuous (fun x => (f x)^2) := c.continuous.pow _
  have kf : HasCompactSupport (fun x => (f x)^2) := by
    simpa only [pow_two] using! k.mul_right (f' := f)
  have ep : 0 < E := integral_pos_of_integrable_nonneg_nonzero (x := 0) cf
    (cf.integrable_of_hasCompactSupport kf)
    (fun _ => sq_nonneg _) (by simp [z])
  refine ⟨max 1 (D/E), by positivity, ?_⟩
  intro r hr
  have rp : 0 < r := zero_lt_one.trans_le hr
  let g (x : A) := f (r • x)
  have gs (x : A) (h : r • x ∈ tsupport f) : r * ‖x‖ ≤ 1 ∧ ‖x‖ ≤ 1 := by
    have b := s h
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos rp] at b
    exact ⟨b, (le_mul_of_one_le_left (norm_nonneg _) hr).trans b⟩
  have kg : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
      (fun x h => by simpa using (gs x (subset_tsupport _ h)).2)
  have near (x : A) (hx : ‖x‖ < 5) : roll g x = g x := by
    rw [roll, tsum_eq_single 0, step_zero, add_zero]
    intro k ne
    by_contra hn
    have l := (gs _ (subset_tsupport _ hn)).2
    have u := norm_sub_le (x+step k) x
    rw [add_sub_cancel_left] at u
    linarith only [u, l, hx, norm_step_ge ne, Real.pi_gt_three]

  -- Window is scale-invariant: mass and cost transform with the same factor L.
  let L := cvol 4 * (r ^ (4 : ℕ))⁻¹
  have lp : 0 < L := mul_pos (cvol_pos _) (by positivity)
  have changeVar (p q : A → ℝ)
      (hp : ∀ x, ‖x‖ < 5 → p x = q (r • x)) (hq : ∀ x, x ∉ tsupport f → q x = 0) :
      (∫ x, p x ∂μ 4) = L * ∫ x, q x := by
    have e : EqOn p (fun x => q (r • x)) (cube 4) :=
      fun x hx => hp x ((norm_le_of_mem_cube hx).trans_lt (by price only [Real.pi_lt_four]))
    apply integral_scale rp e
    intro x hx
    exact hq _ (fun h => hx (mem_cube_of_lt ((gs x h).2.trans_lt
      (by price only [Real.pi_gt_three]))))
  have es : mass (roll g) = L * E := changeVar _ _
    (fun x hx => by rw [near x hx])
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx]; norm_num)
  have ed : (∫ x, cost r (roll g) x ∂μ 4) = L * D := by
    apply changeVar
    · intro x hx
      have e : roll g =ᶠ[𝓝 x] g := (continuous_norm.continuousAt.eventually_lt_const hx).mono near
      rw [cost, cost, e.fderiv_eq, e.eq_of_nhds]
      unfold g
      rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos rp, inv_mul_cancel_left₀ rp.ne']
      simp
    · intro x hx
      simp [cost, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  refine ⟨roll g, per_roll _, contDiff_roll kg ?_, by rw [es]; positivity, ?_, ?_⟩
  · exact c.comp (contDiff_id.const_smul r)
  · intro x hx h
    rw [near x hx] at h
    exact (gs x (subset_tsupport _ h)).1
  · rw [ed, es, mul_left_comm _ L]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ep).mp (le_max_right ..)) lp.le

variable {K C r t : ℝ} {b : A → ℝ} {V : Flow} {f : F}

lemma Window.cost_c (h : Window r b C) : Continuous (cost r b) :=
  (h.c.continuous.pow _).add
    ((continuous_const.mul (h.c.continuous_fderiv (by simp)).norm).pow _)

lemma Window.cost_per (h : Window r b C) : Per (cost r b) := by
  intro x k
  rw [cost, cost, h.per x k, ← fderiv_comp_add_right, show (fun y => b (y + step k)) = b
    from funext (fun y => h.per y k)]

public lemma adv_eq (V : Flow) (f : F) (y : Y) : adv V f y = fderiv ℝ f y (V y) :=
  (fderiv_eq_sum f y (V y)).symm

def cut (b : A → ℝ) (f : F) (a : A) : F := fun y => b (y.fst + a) * f y

lemma cut_c (h : Window r b C) (hf : ContDiff ℝ 1 f) (a : A) :
    ContDiff ℝ 1 (cut b f a) :=
  (h.c.comp (X.contDiff_fst.add contDiff_const)).mul hf

lemma cut_per (h : Window r b C) (hp : Per f) (a : A) : Per (cut b f a) := by
  intro y k
  obtain ⟨k, l, rfl⟩ := exists_freq_append k
  rw [cut, cut, hp y _, X.fst_add, step_append, X.fst_append, add_right_comm, h.per _ k]

lemma adv_cut (h : Window r b C) (hf : ContDiff ℝ 1 f) (V : Flow) (a : A) (y : Y) :
    adv V (cut b f a) y =
      b (y.fst+a) * adv V f y + f y * fderiv ℝ b (y.fst+a) (V y).fst := by
  let L := X.fstL 4 3
  have dh := L.hasFDerivAt (x := y) |>.add_const a
  have db := (h.c.differentiable (by simp) ((fun y => L y + a) y)).hasFDerivAt
  rw [adv_eq, adv_eq]
  exact DFunLike.congr_fun ((db.comp y dh).mul
    (hf.differentiable (by simp) y).hasFDerivAt).fderiv _

lemma cell_exists (h : Window (t^6) b C)
    (hs : ∀ y ∈ cube (4+3), f y ≠ 0 → y ∈ region)
    {a : A} (ha : a ∈ cube 4) :
    ∃ x, Cell t x (cut b f a) := by
  have key (y : Y) (hy : y ∈ cube (4+3)) (nz : cut b f a y ≠ 0) :
      y ∈ region ∧ t^6 * ‖y.fst+a‖ ≤ 1 := by
    obtain ⟨bn, fn⟩ := mul_ne_zero_iff.mp nz
    have m := hs y hy fn
    have n : ‖y.fst‖ ≤ 1 := (norm_le_len _).trans m.2.2
    refine ⟨m, h.support _ ?_ bn⟩
    linarith only [n, norm_add_le y.fst a, norm_le_of_mem_cube ha, Real.pi_lt_four]
  by_cases ex : ∃ y ∈ cube (4+3), cut b f a y ≠ 0
  · obtain ⟨y, h1, h2⟩ := ex
    obtain ⟨m, d⟩ := key y h1 h2
    refine ⟨y.fst, m.2, fun z hz nz => ?_⟩
    obtain ⟨m', d'⟩ := key z hz nz
    refine ⟨m', ?_⟩
    rw [show z.fst-y.fst = (z.fst+a)-(y.fst+a) by abel]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by positivity)).trans
    linarith only [d, d']
  · refine ⟨Pi.single 0 1, ?_, fun z hz nz => False.elim (ex ⟨z, hz, nz⟩)⟩
    norm_num [ringSet, len_single]

def tax (K : ℝ) := 1+K^2

lemma energy_alg {r K F T J B d : ℝ} (hk : 1 ≤ K) (hr : 1 ≤ r) (hd : |d| ≤ J*K) :
    (B*F)^2 + r⁻¹^2 * (B*T + F*d)^2 ≤
      tax K * (B^2+(r⁻¹*J)^2) * (F^2+T^2) := by
  have cs : (B*T + F*d)^2 ≤ (B^2+d^2) * (F^2+T^2) := by
    linarith only [sq_nonneg (B*F-T*d)]
  have d2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  have key : r⁻¹^2 * (B^2+d^2) ≤ K^2 * (B^2+(r⁻¹*J)^2) := by
    rw [mul_add, mul_add]
    apply add_le_add (by gcongr; price only [hk,hr])
    rw [sq_abs] at d2
    apply (mul_le_mul_of_nonneg_left d2 (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  rw [tax, add_mul, one_mul, add_mul]
  apply add_le_add
  · rw [mul_pow]; exact mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) (by positivity)
  · apply (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right key (by positivity)

def energy (V : Flow) (f : F) (y : Y) := (f y)^2 + (adv V f y)^2

def envelope (r K : ℝ) (b : A → ℝ) (V : Flow) (f : F) (a : A) :=
  ∫ y : Y, tax K * cost r b (a+y.fst) * energy V f y ∂μ 7

lemma swap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d e : ℕ} (g : X d → X e → E) (c : Continuous (Function.uncurry g)) :
    (∫ x, ∫ y, g x y ∂μ e ∂μ d) = ∫ y, ∫ x, g x y ∂μ d ∂μ e := by
  let v (z : X (d+e)) := g z.fst z.snd
  have i : Integrable v (μ (d+e)) :=
    integrable_μ (c.comp (X.continuous_fst.prodMk X.continuous_snd))
  simpa [v, X.fst_append, X.snd_append] using
    (integral_μ_append i).symm.trans (integral_μ_append_symm i)

/-- Budget on the RHS of `cell_bound`, at each center, fits an explicit integrable
envelope; total cost paid by mass of the window in addition to the global energies. -/
lemma budget (h : Window r b C) (hr : 1 ≤ r)
    (m : Model V K) (hf : ContDiff ℝ 1 f) :
    (∀ a, mass (cut b f a) + r⁻¹^2 * mass (adv V (cut b f a)) ≤ envelope r K b V f a) ∧
    Integrable (envelope r K b V f) (μ 4) ∧
    (∫ a, envelope r K b V f a ∂μ 4) ≤
      tax K * (C * mass b) * (mass f + mass (adv V f)) := by
  have tc := adv_cont m.smooth.continuous hf
  have ec : Continuous (energy V f) := (hf.continuous.pow _).add (tc.pow _)
  let g (a : A) (y : Y) := tax K * cost r b (a+y.fst) * energy V f y
  have gc : Continuous (Function.uncurry g) :=
    (continuous_const.mul (h.cost_c.comp
      (continuous_fst.add (X.continuous_fst.comp continuous_snd))))
      |>.mul (ec.comp continuous_snd)
  have sq {u : F} (c : Continuous u) : Integrable (fun y => u y ^ 2) (μ 7) :=
    integrable_μ (c.pow _)
  refine ⟨?_, integrable_μ (continuous_integral_μ gc), ?_⟩
  · intro a
    have cc := cut_c h hf a
    have i := sq cc.continuous
    have j := (sq (adv_cont m.smooth.continuous cc)).const_mul (r⁻¹^2)
    rw [mass, mass, ← integral_const_mul, ← integral_add i j]
    change _ ≤ ∫ y, g a y ∂μ 7
    apply integral_mono (i.add j) (integrable_μ (gc.comp (continuous_const.prodMk continuous_id)))
    intro y
    change _ ≤ tax K * cost r b (a+y.fst) * _
    rw [Pi.add_apply, adv_cut h hf, add_comm a y.fst]
    exact energy_alg m.one hr (((fderiv ℝ b _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((X.norm_fst_le _).trans (m.bound y)) (norm_nonneg _)))
  · unfold mass
    rw [← integral_add (sq hf.continuous) (sq tc)]
    change (∫ a, ∫ y, g a y ∂μ 7 ∂μ 4) ≤ _ * ∫ y, energy V f y ∂μ 7
    rw [swap g gc]
    unfold g
    simp_rw [integral_mul_const, integral_const_mul, h.cost_per.integral_add]
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left h.total (by unfold tax; positivity)
    · exact integral_nonneg (fun y => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Fourier coefficients on the zero fiber-frequency slice. -/
@[expose] public def flat (f : F) (k : Lat) := fcr f (liftK k)

def packet (b : A → ℝ) (f : F) (k : Lat) (a : A) := flat (cut b f a) k

lemma cut_joint (h : Window r b C) (hf : Continuous f) :
    Continuous (Function.uncurry fun a y => (cut b f a y : ℂ)) :=
  Complex.continuous_ofReal.comp
    ((h.c.continuous.comp ((X.continuous_fst.comp continuous_snd).add continuous_fst)).mul
      (hf.comp continuous_snd))

lemma packet_c (h : Window r b C) (hf : Continuous f) (k : Lat) :
    Continuous (packet b f k) :=
  continuous_param_fc (cut_joint h hf) _

lemma waveProj (k : Lat) (y : Y) :
    wave (-lat (liftK k)) y = wave (-lat k) y.fst := by
  nth_rw 1 [← X.append_fst_snd y]
  rw [liftK, lat_append, ← X.append_neg, wave_append, lat_zero, neg_zero, wave_zero_left, mul_one]

lemma packet_fc (h : Window r b C) (hf : Continuous f) (k l : Lat) :
    fc (packet b f k) l = fcr b l * flat f (k-l) := by
  let g (a : A) (y : Y) := wave (-lat l) a * (wave (-lat (liftK k)) y * cut b f a y)
  have c : Continuous (Function.uncurry g) :=
    ((continuous_wave_right _).comp continuous_fst).mul
      (((continuous_wave_right _).comp continuous_snd).mul (cut_joint h hf))
  have per : Per (fun x => (b x : ℂ)) := h.per.comp _
  calc
    _ = ∫ a, ∫ y, g a y ∂μ 7 ∂μ 4 := by unfold g; simp only [integral_const_mul]; rfl
    _ = _ := by
      rw [swap g c, flat, fcr, fcr]
      conv_rhs => arg 2; unfold fc
      rw [← integral_const_mul]
      congr 1; funext y
      calc
        _ = fc (fun a => (b (a+y.fst) : ℂ)) l * (wave (-lat k) y.fst * f y) := by
          rw [fc, ← integral_mul_const]; congr 1; funext a
          unfold g cut
          rw [add_comm y.fst, waveProj, Complex.ofReal_mul]; ring
        _ = _ := by
          rw [fc_translate per, transD, waveProj, lat_sub,
            show -(lat k - lat l) = -lat k + lat l by abel, wave_add_left]
          ring

def packetSize (b : A → ℝ) (f : F) (k : Lat) :=
  ∫ a, ‖packet b f k a‖^2 ∂μ 4

lemma packet_lower (h : Window r b C) (hf : Continuous f) (k : Lat) (T : Finset Lat) :
    (∑ l ∈ T, ‖fcr b l‖^2 * ‖flat f (k-l)‖^2) ≤ packetSize b f k := by
  have p := plancherel (memLp_μ (packet_c h hf k) 2)
  rw [packetSize, ← p.tsum_eq]
  refine le_trans ?_ (p.summable.sum_le_tsum T (fun _ _ => sq_nonneg _))
  simp [packet_fc h hf, mul_pow]

lemma flat_neg (f : F) (k : Lat) : ‖flat f (-k)‖ = ‖flat f k‖ := by
  have e : liftK (-k) = -liftK k := by funext i; refine Fin.addCases ?_ ?_ i <;> simp [liftK]
  have h := congrArg norm (congrFun (conjD_fcr f) (liftK k))
  simpa [flat, e, conjD] using h

lemma high_other (p l : Lat) (r : ℝ) (hp : r ≤ ‖p‖) (h : ¬ r ≤ ‖p+l‖) :
    r ≤ ‖-p+l‖ := by
  have q := norm_sub_le (p+l) (-p+l)
  rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← norm_lat (p+p), lat_add,
    ← two_smul ℝ, norm_smul, norm_lat] at q
  norm_num at q
  linarith

/-! Windowing retains a fraction of any high-frequency sum in the high frequencies
(on average over window centers). Indeed the new energy spectrum `packetSize` is the
convolution of two spectra; for each fixed shift `l`, one at least of the frequencies
`p`, `-p` still lies high after shifting. -/
open scoped Pointwise in
lemma spread (h : Window r b C) (hf : Continuous f) (u : ℝ)
    (P : Finset Lat) (hp : ∀ p ∈ P, u ≤ ‖p‖) :
    ∃ S : Finset Lat, (∀ k ∈ S, u ≤ ‖k‖) ∧
      mass b * (∑ p ∈ P, ‖flat f p‖^2) ≤ 4 * ∑ k ∈ S, packetSize b f k := by
  have st := mass_plan h.c.continuous
  obtain ⟨T, hT⟩ := (st.eventually_const_lt (half_lt_self h.pos)).exists
  classical
  let S := ((P ∪ -P) + T).filter (fun k => u ≤ ‖k‖)
  refine ⟨S, fun _ hk => (Finset.mem_filter.mp hk).2, ?_⟩
  have shift (l) (hl : l ∈ T) :
      (∑ p ∈ P, ‖flat f p‖^2) ≤ 2 * ∑ k ∈ S, ‖flat f (k-l)‖^2 := by
    let Q := S.image (· - l)
    have mem (p) (h : p ∈ P ∪ -P) (hu : u ≤ ‖p+l‖) : p ∈ Q :=
      Finset.mem_image.mpr ⟨p+l, Finset.mem_filter.mpr ⟨Finset.add_mem_add h hl, hu⟩,
        add_sub_cancel_right ..⟩
    have cover : P ⊆ Q ∪ Q.image Neg.neg := by
      intro p h
      by_cases hu : u ≤ ‖p+l‖
      · exact Finset.mem_union_left _ (mem p (Finset.mem_union_left _ h) hu)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨-p, mem (-p) (Finset.mem_union_right _ (Finset.neg_mem_neg h))
            (high_other p l u (hp p h) hu), neg_neg _⟩)
    apply (Finset.sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => sq_nonneg _)).trans
    apply le_trans (le_add_of_nonneg_right _)
    · rw [Finset.sum_union_inter, Finset.sum_image (neg_injective.injOn)]
      simp only [flat_neg, Q, Finset.sum_image (sub_left_injective.injOn), two_mul, le_refl]
    · positivity
  have est :
      (mass b / 2) * (∑ p ∈ P, ‖flat f p‖^2) ≤ 2 * ∑ k ∈ S, packetSize b f k := calc
    _ ≤ (∑ l ∈ T, ‖fcr b l‖^2) * (∑ p ∈ P, ‖flat f p‖^2) :=
      mul_le_mul_of_nonneg_right hT.le (by positivity)
    _ ≤ ∑ l ∈ T, 2 * (‖fcr b l‖^2 * ∑ k ∈ S, ‖flat f (k-l)‖^2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro l hl
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (shift l hl) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => packet_lower h hf k T
  linarith only [est]

/-- Uniform Fourier tail estimate. -/
public lemma tail_est (K : ℝ) (kp : 0 < K) :
    ∃ C > (0 : ℝ), ∀ {V} (_ : Model V K) {f} (_ : ContDiff ℝ 1 f) (_ : Per f)
      (_ : ∀ y ∈ cube (4+3), f y ≠ 0 → y ∈ region)
      (t : ℝ) (_ : 1 ≤ t) (P : Finset Lat) (_ : ∀ p ∈ P, t^12 ≤ ‖p‖),
      t^2 * (∑ p ∈ P, ‖flat f p‖^2) ≤ C * (mass f + mass (adv V f)) := by
  obtain ⟨C, cp, w⟩ := windows
  obtain ⟨D, dp, h⟩ := cell_bound K kp
  refine ⟨4*D*tax K*C, by unfold tax; positivity, ?_⟩
  intro V m f hf pf hs t ht P hp
  obtain ⟨b, hb⟩ := w (t^6) (one_le_pow₀ ht)
  obtain ⟨S, hS, l⟩ := spread hb hf.continuous _ P hp
  obtain ⟨bound, i, e⟩ := budget hb (one_le_pow₀ ht) m hf
  have j (k : Lat) : Integrable (fun a => ‖packet b f k a‖^2) (μ 4) :=
    integrable_μ ((packet_c hb hf.continuous k).norm.pow _)
  have le :
      t^2 * (∑ k ∈ S, packetSize b f k) ≤
        D * (tax K * (C * mass b) * (mass f + mass (adv V f))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left e dp.le)
    unfold packetSize
    rw [← integral_finsetSum S (fun k _ => j k), ← integral_const_mul, ← integral_const_mul]
    apply integral_mono_ae ((integrable_finsetSum S (fun k _ => j k)).const_mul _) (i.const_mul _)
    filter_upwards [ae_cube 4] with a ha
    obtain ⟨x, hx⟩ := cell_exists hb hs ha
    exact (h ht m hx (cut_c hb hf a) (cut_per hb pf a) S hS).trans
      (mul_le_mul_of_nonneg_left (bound a) dp.le)
  apply (mul_le_mul_iff_right₀ hb.pos).mp
  linarith only [le, mul_le_mul_of_nonneg_left l (sq_nonneg t)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Velocity
