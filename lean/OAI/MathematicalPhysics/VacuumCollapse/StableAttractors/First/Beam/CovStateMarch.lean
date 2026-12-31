module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Norm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovEvolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovState
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierParamSeries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobSchur

/-!
# Foundations through the spatial L² estimate

[V] D1, continued from `State`. Basic operations on states, especially
mapping estimates at a *single spatial section* (= time slice):

* `hear` for audio to state coefficients, `sing` for state to audio.
  These are slices of the spacetime operations `listen` and `chorus`.
  `hear` inverts `sing` by Fourier theory, with ℓ² ↔ L² estimates
  (`rss_hear` and `mass_sing`).
* `play`: synthesis (slice of `castRow`), not necessarily bare harmonics.
  Key estimate `Voiced.mass_play` on spatial L². Indeed demodulated regularity
  gives decay away from the carrier frequency. Apply Schur's test on Fourier
  coefficients: the mixing matrix is almost diagonal in frequency blocks.
  Also used for the quantization defining the generator and, later, phase
  commutators.
* Finally basics of `march`, for use in `StateAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false
open scoped Accelerate

open scoped Dominance
open Torus Stat Filter MeasureTheory
open scoped ComplexConjugate

/-! ## Analysis and synthesis at a section -/

section

/-- State vector at a single time. -/
abbrev Voice (M : ℕ) := Slot M → ℂ
variable {M : ℕ}

/-- Like `Slot M`, with arbitrary channels instead of polarizations.
Used in Plancherel and Schur estimates with these output channels. -/
abbrev Bus (M : ℕ) (ι : Type) := (box M) × ι

/-- Spectral analysis, projected to a box. -/
def hear (M : ℕ) {ι : Type} (f : X 3 → ι → ℂ) (i : Bus M ι) : ℂ :=
  fc (fun x => f x i.2) i.1

lemma hear_add {f g : X 3 → Audio} (hf : Continuous f) (hg : Continuous g) :
    hear M (f + g) = hear M f + hear M g := by
  ext i : 1
  exact congrFun (fc_add
    (integrable_μ ((continuous_apply i.2).comp hf))
    (integrable_μ ((continuous_apply i.2).comp hg))) _

lemma hear_smul (c : ℝ) (f : X 3 → Audio) :
    hear M (c • f) = c • hear M f := by
  ext i : 1
  exact congrFun (fc_smul c (fun x => f x i.2)) _

/-- Fourier synthesis row. -/
def plain (i : Slot M) (z : X 4) (j : Polar) : ℂ :=
  if i.2 = j then phase i z else 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {I : Type} [Fintype I]

/-- Spatial synthesis with arbitrary rows. -/
def play (b : I → X 4 → E) (t : ℝ) : (I → ℂ) →ₗ[ℂ] (X 3 → E) where
  toFun v x := ∑ i, v i • b i (X.cons t x)
  map_add' v w := funext fun x => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := funext fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

lemma play_apply (b : I → X 4 → E) (t : ℝ) (v : I → ℂ) (x : X 3) :
    play b t v x = ∑ i, v i • b i (X.cons t x) := rfl

lemma play_cper {b : I → X 4 → E} (hb : ∀ i, CPer (b i)) (t : ℝ) (v : I → ℂ) :
    CPer (play b t v) := by
  rw [funext (play_apply b t v)]
  exact CPer.sum fun i _ => ((hb i).slice t).map (continuous_const.smul continuous_id)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma castRow_cons (b : Slot M → X 4 → E) (u : Track M) (t : ℝ) (x : X 3) :
    castRow b u (X.cons t x) = play b t (u t) x := rfl

/-- Ordinary spatial Fourier synthesis. -/
def sing : Voice M →ₗ[ℂ] (X 3 → Audio) :=
  play plain 0

lemma chorus_cons (u : Track M) (t : ℝ) (x : X 3) :
    chorus u (X.cons t x) = sing (u t) x := by
  rfl

lemma sing_apply (v : Voice M) (x : X 3) (j : Polar) :
    sing v x j = ∑ m : box M, v (m, j) * wave (lat m.1) x := by
  rw [sing, play_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_apply, Pi.smul_apply, plain, phase, k, X.tail_cons,
    smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma fc_sing (v : Voice M) (r : Polar) (p : Z 3) :
    fc (fun x => sing v x r) p = if hp : p ∈ box M then v (⟨p, hp⟩, r) else 0 := by
  simp only [sing_apply]
  rw [fc_sum _ (f := fun l x => v (l, r) * wave (lat l.1) x)
      (fun l _ => integrable_μ (continuous_const.mul (continuous_wave_right _))),
    Finset.sum_apply]
  simp only [fc_const_mul, fc_wave]
  split
  · rename_i hp
    rw [Finset.sum_eq_single_of_mem (⟨p, hp⟩ : box M) (Finset.mem_univ _)]
    · simp
    · intro l _ hl
      simp [show p ≠ l.val from fun e => hl (Subtype.ext e.symm)]
  · rename_i hp
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [show p ≠ l.val from fun e => hp (e ▸ l.property)]

lemma hear_sing (v : Voice M) : hear M (sing v) = v := by
  funext ⟨m, r⟩
  simp [hear, fc_sing, m.property]

lemma continuous_fixed (t : ℝ) : Continuous (X.cons (d := 3) t) :=
  X.continuous_cons.comp (continuous_const.prodMk continuous_id)

lemma phase_cper (i : Slot M) : CPer (phase i) :=
  ⟨(continuous_wave_right _).comp X.continuous_tail, fun z m =>
    per_wave (k i) z.tail (fun a => m a.succ)⟩

lemma listen_apply (M : ℕ) {f : X 4 → Audio} (hf : CPer f) :
    listen M f = fun t => hear M (f ∘ X.cons t) := by
  exact Hamel.extend_eq (fun (g : X 4 → Audio) t => hear M (g ∘ X.cons t)) CPer
    CPer.zero CPer.add (fun c _ hx => hx.smul _)
    (fun hx hy => funext fun t => hear_add (hx.slice t).1 (hy.slice t).1)
    (fun c _ _ => funext fun _ => hear_smul c _) hf

lemma plain_cper {M : ℕ} (i : Slot M) : CPer (plain i) :=
  ⟨continuous_pi (fun j => by unfold plain; split; exact (phase_cper _).1; exact continuous_const),
    fun _ _ => funext fun j => by rw [plain, plain, (phase_cper i).2]⟩

lemma sing_cper {M : ℕ} (v : Voice M) : CPer (sing v) :=
  play_cper plain_cper 0 _

lemma listen_chorus {m : ℕ} (f : Track m) (h : CPer (chorus f)) :
    listen m (chorus f) = f := by
  rw [listen_apply _ h]
  funext t
  have e : chorus f ∘ X.cons t = sing (f t) := funext (chorus_cons f t)
  exact (congrArg (hear m) e).trans (hear_sing _)

end

/-! ## Spectral power -/

section
variable {M : ℕ} {ι : Type} [Fintype ι] {f : X 3 → ι → ℂ}

private def power (f : X 3 → ι → ℂ) (p : Z 3) : ℝ :=
  ∑ r, ‖fc (fun x => f x r) p‖ ^ 2

private lemma total_power (hf : Continuous f) :
    HasSum (power f) (mass (fun x => rss (f x)) ^ 2) := by
  have h (r) : Continuous (fun x => f x r) := (continuous_apply r).comp hf
  rw [← rss_mass h, rss_sq]
  refine hasSum_sum fun r _ => ?_
  rw [Real.norm_of_nonneg (mass_nonneg _), mass_sq]
  exact plancherel (memLp_μ (h r) 2)

private lemma rss_hear_sq :
    rss (hear M f) ^ 2 = ∑ p ∈ box M, power f p := by
  rw [rss_sq, Fintype.sum_prod_type, ← Finset.sum_attach (box M)]; rfl

private lemma level (hf : Continuous f) : mass f ≤ mass (fun x => rss (f x)) :=
  mass_mono hf (continuous_rss.comp hf) fun x =>
    ((pi_norm_le_iff_of_nonneg (rss_nonneg _)).mpr (le_rss (f x))).trans (le_abs_self _)

/-- Loss in bounding the pointwise ℓ² norm by the sup norm in polarizations. -/
def ports : ℝ := √(Fintype.card Polar)
lemma ports_nonneg : 0 ≤ ports := Real.sqrt_nonneg _

lemma rss_hear {f : X 3 → Audio} (hf : Continuous f) : rss (hear M f) ≤ ports * mass f := by
  refine le_trans ?_ (mass_le_mul (continuous_rss.comp hf) hf ports_nonneg (fun x => ?_))
  · refine le_of_sq_le_sq ?_ (mass_nonneg _)
    rw [rss_hear_sq]
    exact sum_le_hasSum _ (by unfold power; intros; positivity) (total_power hf)
  · rw [Function.comp_apply, Real.norm_of_nonneg (rss_nonneg _)]
    exact rss_le_const (norm_nonneg _) (norm_le_pi_norm _)

lemma mass_sing (v : Voice M) : mass (sing v) ≤ rss v := by
  refine (level (sing_cper v).1).trans (le_of_sq_le_sq (le_of_eq ?_) (rss_nonneg _))
  apply (total_power (sing_cper v).1).unique
  rw [← show ∑ p ∈ box M, power (sing v) p = rss v ^ 2 from by rw [← rss_hear_sq, hear_sing]]
  exact hasSum_sum_of_ne_finset_zero fun p hp => by simp [power, fc_sing, hp]

-- Also appears elsewhere in the beam theory.

lemma memCube (k : Z 3) (m : ℕ) : k ∈ Beam.box m ↔ ‖k‖ ≤ (m : ℝ) := by
  rw [Beam.box, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (by positivity)]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, ← abs_le, Int.norm_eq_abs]
  exact_mod_cast Iff.rfl

private lemma mass_le_hear (hf : Continuous f) {c : ℝ}
    (h : ∀ m : ℕ, rss (hear m f) ≤ c) : mass f ≤ c := by
  have lim : Tendsto box atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun _ _ he p hp => (memCube ..).mpr (((memCube ..).mp hp).trans (Nat.cast_le.mpr he)))
      (fun p => ⟨_, (memCube ..).mpr (Nat.le_ceil _)⟩)
  refine (level hf).trans (le_of_sq_le_sq ?_ ((rss_nonneg _).trans (h 0)))
  exact le_of_tendsto' (Tendsto.comp (total_power hf) lim) fun m =>
    (rss_hear_sq (M := m)).symm.trans_le (pow_le_pow_left₀ (rss_nonneg _) (h m) _)

end

/-! ## Rectangular Schur test -/

open Gauge

private lemma schur {I J : Type} [Fintype I] [Fintype J] (m : I → J → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ i, ∑ j, ‖m i j‖ ≤ c) (hs : ∀ j, ∑ i, ‖m i j‖ ≤ c) : op m ≤ c := by
  refine op_le hc fun v => le_of_sq_le_sq ?_ (mul_nonneg hc (rss_nonneg _))
  rw [rss_sq, mul_pow, rss_sq, sq c]
  refine le_trans ?_ (schur_sum _ _ (g := fun j i => ‖m i j‖) hc
    (fun _ _ => norm_nonneg _) (fun j _ => hs j) (fun i _ => hr i) _)
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [act, norm_mul, mul_comm] using norm_sum_le Finset.univ (fun i => v i * m i j)

lemma wt_flip (a b : Z 3) : wt (a-b) = wt (b-a) := by rw [← neg_sub b, wt_neg]

private lemma sumwt_bus (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (p : Z 3),
      ∑ j : Bus m ι, (wt (j.1.val - p) ^ 4)⁻¹ ≤ C := by
  let f := fun p : Z 3 => (wt p ^ 4)⁻¹
  have hf (p) : 0 ≤ f p := by dsimp [f]; positivity
  have hs : Summable f := by
    refine (summable_wt (d := 3) (s := -4) (by norm_num)).congr ?_
    intro p
    rw [Real.rpow_neg (wt_nonneg p)]
    simp [f]
  refine ⟨(Fintype.card ι : ℝ) * ∑' j, f j,
    mul_nonneg (by positivity) (tsum_nonneg hf), fun m p => ?_⟩
  have h := sum_le_hasSum (box m) (by intros; apply hf) ((Equiv.subRight p).hasSum_iff.mpr hs.hasSum)
  rw [← Finset.sum_attach] at h
  rw [Fintype.sum_prod_type_right]
  exact le_trans (Finset.sum_le_sum fun _ _ => h) (by simp)

private lemma bus_nonempty (m : ℕ) (ι : Type) [Nonempty ι] : Nonempty (Bus m ι) :=
  ⟨⟨⟨0, by simp [box]⟩, Classical.ofNonempty⟩⟩

lemma slot_nonempty (M : ℕ) : Nonempty (Slot M) := bus_nonempty M Polar

attribute [local instance] slot_nonempty

/-- A kernel decaying summably off the frequency diagonal acts on ℓ²
with the same cost, uniformly in the size of either box. -/
lemma schur_decay {ι : Type} [Fintype ι] {G : Gauge} {a : ℋ ℝ} {M T : ℋ ℕ}
    {m : ℋ (Slot M → Bus T ι → ℂ)}
    (h : ∀ (i : ℋ (Slot M)) (j : ℋ (Bus T ι)),
      G.Dom (m i j) (a * (wt (j.1.val - k i) ^ 4)⁻¹)) : G.Dom (op m) a := by
  cases isEmpty_or_nonempty ι
  · apply Dom.of_le
    evt []
    rw [Real.norm_of_nonneg (op_nonneg _)]
    refine op_le (abs_nonneg _) fun v => ?_
    rw [show act m v = 0 from funext fun j => isEmptyElim j.2, rss_zero]
    exact mul_nonneg (abs_nonneg _) (rss_nonneg _)
  have : ∀ [Cur], Nonempty (Bus T ι) := fun [_] => bus_nonempty T ι
  obtain ⟨c, hc, hu⟩ := Dom.uniform
    (x := fun z : Slot M × Bus T ι => m z.1 z.2)
    (a := fun z => a * (wt (z.2.1.val - k z.1) ^ 4)⁻¹)
    (p := fun _ => True) (fun z _ => h z.1 z.2)
  obtain ⟨A, hA, ha⟩ := sumwt_bus Polar
  obtain ⟨B, _, hb⟩ := sumwt_bus ι
  refine Dom.apply (c := c * max A B) (by dominance only [hc]) ?_
  evt [hu] with hu
  rw [Real.norm_of_nonneg (op_nonneg _), mul_right_comm]
  have hc' := mul_nonneg (zero_le_one.trans hu.1) (abs_nonneg a)
  have hm (i : Slot M) (j : Bus T ι) :
      ‖m i j‖ ≤ c * |a| * (wt (j.1.val - k i) ^ 4)⁻¹ := by
    simpa [abs_of_nonneg (wt_nonneg _), mul_assoc] using hu.2 (i, j) trivial
  refine schur _ (mul_nonneg hc' (le_max_of_le_left hA)) (fun i => ?_) (fun j => ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_right (hb T (k i))) hc')
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hm i j
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_of_le_left (ha M j.1.val)) hc')
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [wt_flip]; exact hm i j

/-! ## Emission by regular symbols -/

/-- Matrix of the spatial action on Fourier coefficients, truncating
output at an arbitrary `T`. At `ι = Polar` and `T = M` this is `spatial`. -/
def mixMatrix {ι : Type} {M : ℕ} (T : ℕ) (b : Slot M → X 4 → ι → ℂ) (t : ℝ)
    (i : Slot M) : Bus T ι → ℂ :=
  hear T (b i ∘ X.cons t)

lemma hear_play {ι : Type} [Fintype ι] {M T : ℕ} {b : Slot M → X 4 → ι → ℂ}
    (hb : ∀ i, Continuous (b i)) (t : ℝ) (v : Voice M) :
    hear T (play b t v) = act (mixMatrix T b t) v := by
  funext j
  simp only [hear, play_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [fc_sum _ (f := fun i x => v i * b i (X.cons t x) j.2)
      (fun i _ => integrable_μ (continuous_const.mul
        ((continuous_apply _).comp ((hb _).comp (continuous_fixed t))))),
    Finset.sum_apply]
  simp only [fc_const_mul, Pi.smul_apply, smul_eq_mul]
  rfl

section
variable {ι : Type} [Fintype ι]
variable {M : ℋ ℕ} {K : Scale} {l : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
lemma remod {m : ℕ} (i : Slot m) (z : X 4) (a : E) :
    phase i z • conj (phase i z) • a = a := by
  rw [smul_smul, phase, conj_wave, wave_mul_neg, one_smul]

omit [IsScalarTower ℝ ℂ E] in
lemma Voiced.cper {b : ℋ (Slot M → X 4 → E)} (hb : Voiced K b l) :
    Ev (∀ i, CPer (b i)) := by
  refine Ev.forall_dep.mpr fun i => ?_
  have h : Ev (Continuous (fun z => conj (phase i z) • b i z)) := by
    simp only [continuous_iff_continuousAt]
    exact Ev.forall_iff.mpr fun z => (hb.sym i z).uc.continuous
  evt [hb.per, h] with hp h
  exact ⟨((phase_cper i).1.smul h).congr (fun x => remod i x _), hp i⟩

lemma voiced_plain (K : Scale) (M : ℋ ℕ) : Voiced K (plain (M := M)) 0 where
  per := Ev.all fun i => (plain_cper i).2
  sym i z := by
    simp only [Real.rpow_zero]
    have h : K.g.Dom (fun j => if i.2 = j then (1 : ℂ) else 0) 1 := Dom.pi fun _ =>
      Dom.of_le (Ev.all (by intro; split <;> simp))
    apply (Sym.const h).congr
    refine Ev.all (Eventually.of_forall fun z => funext fun j => ?_)
    simp [plain, phase, conj_wave, wave_neg_mul]

variable {b : ℋ (Slot M → X 4 → ι → ℂ)}

/-- Decay of each row of the mixing matrix around the carrier frequency. -/
lemma Voiced.decay (h : Voiced K b l) (T : ℋ ℕ) (t : ℋ ℝ)
    (i : ℋ (Slot M)) (j : ℋ (Bus T ι)) (n : ℕ) :
    K.g.Dom (mixMatrix T b t i j) (K.val ^ l * (wt (j.1.val - k i) ^ n)⁻¹) := by
  obtain ⟨r, hr⟩ := Ev.exists_const j.2
  let f : ℋ (X 4 → ℂ) := fun z => conj (phase i z) * b i z r
  have hp : Ev (Per (f ∘ X.cons t)) := by
    evt [h.cper] with hp
    intro x m
    have e := ((hp i).slice t).2 x m
    have e' := ((phase_cper i).slice t).2 x m
    simp only [Function.comp_apply, f, e, e']
  have hs (x : ℋ (X 3)) : K.g.Sym ⊤ (f ∘ X.cons t) x 1 (K.val ^ l) :=
    ((h.sym i _).clm (ContinuousLinearMap.proj r)).xslice
  have hf := dom_fc_decay 1 (Ev.all fun _ => zero_lt_one) hp hs (j.1.val - k i) n
  simp only [div_one] at hf
  refine hf.congr ?_
  evt [hr] with hr
  change _ = fc (fun x => b i (X.cons t x) j.2) j.1.val
  rw [hr]
  have he : (fun x => wave (lat (k i)) x * (f ∘ X.cons t) x) =
      (fun x => b i (X.cons t x) r) := by
    funext x
    simp [f, phase, conj_wave, ← mul_assoc, wave_mul_neg]
  rw [← he, fc_wave_mul]

lemma Voiced.op (h : Voiced K b l) (T : ℋ ℕ) (t : ℋ ℝ) :
    K.g.Dom (op (mixMatrix T b t)) (K.val ^ l) :=
  schur_decay (fun i j => h.decay T t i j 4)

lemma Voiced.mass_bus (h : Voiced K b l) (t : ℋ ℝ) (v : ℋ (Voice M)) :
    K.g.Dom (mass (play b t v)) (K.val ^ l * rss v) := by
  obtain ⟨c, hc, hu⟩ := Dom.uniform (p := fun _ => True)
    (x := fun T => Stat.op (mixMatrix T b t)) (a := fun _ => K.val ^ l)
    (fun T _ => h.op T t)
  refine Dom.apply hc ?_
  evt [hu, h.cper] with hu hp
  rw [Real.norm_of_nonneg (mass_nonneg _), abs_mul, abs_of_nonneg (rss_nonneg _), ← mul_assoc]
  refine mass_le_hear (play_cper hp t v).1 fun m => ?_
  rw [hear_play (fun i => (hp i).1)]
  exact rss_act_of ((le_abs_self _).trans (hu.2 m trivial)) _

/-- Spatial L² bound for synthesis. Change basis to apply the previous
multichannel estimate. -/
lemma Voiced.mass_play [FiniteDimensional ℝ E]
    {b : ℋ (Slot M → X 4 → E)} (h : Voiced K b l) (t : ℋ ℝ) (v : ℋ (Voice M)) :
    K.g.Dom (mass (play b t v)) (K.val ^ l * rss v) := by
  have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have h' : Voiced K (fun i z => e (b i z)) l := {
    per := h.per.mono fun h i x m => congrArg e (h i x m)
    sym i z := ((h.sym i z).clm (e.toContinuousLinearMap.restrictScalars ℝ)).congr
      (Ev.all <| Eventually.of_forall fun _ => (map_smul e _ _).symm) }
  let L := e.symm.toContinuousLinearMap
  refine ((h'.mass_bus t v).const_mul ‖L‖).mono_left ?_
  evt [h.cper, h'.cper] with hp hp'
  rw [Real.norm_of_nonneg (mass_nonneg _)]
  refine (mass_le_mul (play_cper hp t v).1 (play_cper hp' t v).1 (norm_nonneg L) ?_).trans
    (le_abs_self _)
  intro x
  refine le_trans (le_of_eq (congrArg _ ?_)) (L.le_opNorm _)
  simp only [L, play_apply, ContinuousLinearEquiv.coe_coe, map_sum, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

end

/-! ## Foundations for the temporal evolution -/

open scoped ContDiff Real

open Real in
lemma reel_spec :
    ContDiff ℝ ∞ reel ∧ Function.Periodic reel (2 * π) ∧
    (∀ t, |t| ≤ 2.8 → reel t = t) ∧ (∀ t, |reel t| ≤ π) := by
  have hp : 2.8 < π := lt_trans (by norm_num) pi_gt_three
  have hq : -1 < cos 2.8 := cos_pi ▸ strictAntiOn_cos
    ⟨by norm_num, hp.le⟩ ⟨pi_pos.le, le_rfl⟩ hp
  let d t := cos t + 1 + expNegInvGlue (cos 2.8 - cos t)
  have hd t : 0 < d t := by
    rcases (neg_one_le_cos t).eq_or_lt with he | hl
    · unfold d
      rw [← he, neg_add_cancel, zero_add]
      exact expNegInvGlue.pos_of_pos (sub_pos.mpr hq)
    · exact add_pos_of_pos_of_nonneg (neg_lt_iff_pos_add.mp hl) (expNegInvGlue.nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul (contDiff_arctan.comp (contDiff_sin.div
      ((contDiff_cos.add contDiff_const).add
        (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_cos)))
      (fun t => (hd t).ne')))
  · intro t; simp [reel]
  · intro t ht
    have hc : cos 2.8 ≤ cos t := cos_abs t ▸ cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hp.le ht
    obtain ⟨ha, hb⟩ : -(π/2) < t/2 ∧ t/2 < π/2 := by
      rw [← abs_lt, abs_div, abs_of_pos (zero_lt_two (α := ℝ))]
      exact (div_lt_div_iff_of_pos_right zero_lt_two).mpr (ht.trans_lt hp)
    have : sin t / d t = tan (t/2) := by
      rw [tan_eq_sin_div_cos, div_eq_div_iff (hd t).ne' (cos_pos_of_mem_Ioo ⟨ha, hb⟩).ne']
      rw [show d t = cos t + 1 from by simp [d, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hc)]]
      have hs := sin_two_mul (t/2)
      have hc := cos_two_mul (t/2)
      rw [mul_div_cancel₀ _ two_ne_zero] at hs hc
      rw [hs, hc]; ring
    change 2 * arctan (sin t / d t) = t
    rw [this, arctan_tan ha hb, mul_div_cancel₀ _ two_ne_zero]
  · intro t
    unfold reel
    rw [abs_mul, abs_of_pos (zero_lt_two (α := ℝ)), ← le_div_iff₀' zero_lt_two]
    exact (abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩).le

lemma reel_eq {t : ℝ} (ht : |t| ≤ 2.8) : reel t = t := reel_spec.2.2.1 t ht

lemma reel_local {t : ℝ} (ht : |t| < 2.8) : reel =ᶠ[nhds t] id := by
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)]
    with u hu using reel_eq (le_of_lt hu)

section
variable {M : ℕ}

open Propagator (duh evolve)

variable {g : Gen M} {f : Track M}

lemma continuous_act {I J P : Type} [Fintype I] [Fintype J] [TopologicalSpace P]
    {g : P → I → J → ℂ} {x : P → I → ℂ} (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun p => act (g p) (x p)) := by
  simp_rw [← actL_apply]
  exact (actL.continuous.comp hg).clm_apply hx

lemma cont_back (hg : Continuous g) (t : ℝ) : Continuous (fun s => evolve g s t) :=
  continuous_iff_continuousAt.mpr fun s => (Propagator.backward hg s t).continuousAt

lemma march_eq (hg : Continuous g) (hf : Continuous f) (s : ℝ) :
    march g s f = fun t => duh g s f (reel t) := by
  unfold march
  refine Hamel.extend_eq _ Continuous continuous_zero (fun hx hy => hx.add hy)
    (fun _ _ h => continuous_const.smul h) ?_ ?_ hf
  · intro f v hf hv; funext t
    simp only [Pi.add_apply, duh]
    rw [← intervalIntegral.integral_add
      ((continuous_act (cont_back hg _) hf).intervalIntegrable _ _)
      ((continuous_act (cont_back hg _) hv).intervalIntegrable _ _)]
    simp only [← actL_apply, map_add]
  · intro c f hf; funext t
    simp only [Pi.smul_apply, duh]
    simp only [← actL_apply, map_smul, intervalIntegral.integral_smul]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
