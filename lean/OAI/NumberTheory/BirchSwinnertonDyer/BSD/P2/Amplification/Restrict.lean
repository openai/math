module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Conv
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

namespace Walk

open MeasureTheory Real

/-! ### Draws -/

abbrev Ω := ℕ → TimeAxis

structure Game (F : Level) where
  k : Profile
  g : Profile
  hk : Good F k
  hg : Good F g
  hm : 0 < k.mu

namespace Game

variable (G : Game F)

/-- Measure of one draw. -/
def roll : Measure TimeAxis :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (G.k z / G.k.mu))

def law : Measure Ω := Measure.infinitePi (fun _ ↦ G.roll)

lemma k_div_nonneg (z : TimeAxis) : 0 ≤ G.k z / G.k.mu :=
  div_nonneg (G.hk.nonneg z) G.hm.le

instance : IsProbabilityMeasure G.roll where
  measure_univ := by
    rw [roll, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (G.k.integrable.div_const _)
        (ae_of_all _ G.k_div_nonneg), integral_div, ← mu, div_self G.hm.ne',
      ENNReal.ofReal_one]

instance : IsProbabilityMeasure G.law := by
  unfold law; infer_instance

lemma integral_roll (f : TimeAxis → ℝ) :
    ∫ z, f z ∂G.roll = (∫ z, G.k z * f z) / G.k.mu := by
  rw [roll, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (G.k_div_nonneg _), div_mul_eq_mul_div, integral_div]

lemma integrable_roll {f : TimeAxis → ℝ} (hf : Integrable (fun z ↦ G.k z * f z)) :
    Integrable f G.roll := by
  rw [roll, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa [ENNReal.toReal_ofReal (G.k_div_nonneg _), div_mul_eq_mul_div] using hf.div_const G.k.mu

lemma eval (j : ℕ) : MeasurePreserving (fun ω ↦ ω j) G.law G.roll :=
  measurePreserving_eval_infinitePi _ _

lemma ae_supp : ∀ᵐ ω ∂G.law, ∀ j, G.k (ω j) ≠ 0 := by
  refine ae_all_iff.mpr fun j ↦ (G.eval j).quasiMeasurePreserving.ae
    (show ∀ᵐ z ∂G.roll, G.k z ≠ 0 from ?_)
  rw [roll, ae_withDensity_iff (by fun_prop)]
  exact ae_of_all _ fun z hz he ↦ hz (by simp [he])

private lemma update (j : ℕ) :
    MeasurePreserving (fun v ↦ Function.update v.1 j v.2) (G.law.prod G.roll) G.law := by
  have hm : Measurable (fun v : Ω × TimeAxis ↦ Function.update v.1 j v.2) := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  have h : (fun v : Ω × TimeAxis ↦ Function.update v.1 j v.2) ⁻¹' Set.pi s t =
      Set.pi (s.erase j) t ×ˢ {z | j ∈ s → z ∈ t j} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Function.update_apply,
      Finset.mem_coe, Finset.mem_erase, _root_.Set.mem_ofPred]
    constructor
    · intro hv
      exact ⟨fun i hi ↦ by simpa [hi.1] using hv _ hi.2, fun hj ↦ by simpa using hv _ hj⟩
    · rintro ⟨ha,hb⟩ i hi
      split_ifs with he
      · subst i; exact hb hi
      · exact ha i ⟨he,hi⟩
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ ↦ ht i),
    h, Measure.prod_prod, law, Measure.infinitePi_pi _ fun i _ ↦ ht i]
  by_cases hj : j ∈ s
  · simpa [hj] using Finset.prod_erase_mul _ (fun i ↦ G.roll (t i)) hj
  · simp [hj]

/-! ### The walk -/

def inc (z : TimeAxis) : Profile := z.R • (G.k.mu • G.g).left z⁻¹

lemma good_inc (z : TimeAxis) : Good F (G.inc z) :=
  ((G.hg.smul G.hm.le).left _).smul z.R_pos.le

/-- The current (not normalized) profile. -/
def cur (p : Profile) (n j : ℕ) (ω : Ω) : Profile :=
  (n : ℝ) • p + ∑ i ∈ Finset.range j, G.inc (ω i)

lemma good_cur (hp : Good F p) (n j : ℕ) (ω : Ω) :
    Good F (G.cur p n j ω) :=
  (hp.smul (by positivity)).add (.sum (fun _ _ ↦ G.good_inc _))

lemma cur_update (p : Profile) (n j : ℕ) (ω : Ω) (z : TimeAxis) :
    G.cur p n (j+1) (Function.update ω j z) = G.cur p n j ω + G.inc z := by
  rw [cur, Finset.sum_range_succ, Function.update_self, cur, ← add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]

private lemma inc_supp {M R : ℝ} (hM : G.g.RadialSupp M)
    {z : TimeAxis} (hz : |z.t| ≤ R) :
    (G.inc z).RadialSupp (R + M) := by
  intro x hx
  have : G.g (z*x) ≠ 0 := by contrapose! hx; simp [inc,hx]
  refine le_trans ?_ (add_le_add hz (hM _ this))
  simpa using abs_add_le (-z.t) (z*x).t

lemma cur_bounds (hp : Good F p) (R : ℝ) :
    ∃ S C D : ℝ, ∀ (n j : ℕ) (ω : Ω), (∀ i < j, |(ω i).t| ≤ R) →
      (G.cur p n j ω).RadialSupp S ∧ ∀ x, ‖G.cur p n j ω x‖ ≤ n*C + j*D := by
  obtain ⟨M,hM⟩ := G.hg.compact
  obtain ⟨N,hN⟩ := hp.compact
  obtain ⟨C,hC⟩ := p.bounded
  obtain ⟨B,hB⟩ := (G.k.mu • G.g).bounded
  refine ⟨max N (R+M), C, exp R * B, fun n j ω hω ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · apply ((RadialSupp.smul hN _).mono (le_max_left ..)).add
    intro x hx
    rw [sum_apply] at hx
    obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact (G.inc_supp hM (hω _ (Finset.mem_range.mp hi)) x hi').trans (le_max_right ..)
  · rw [cur, add_apply, smul_apply, sum_apply]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_natCast]
      exact mul_le_mul_of_nonneg_left (hC x) (by positivity)
    · have h i (hi : i ∈ Finset.range j) : ‖G.inc (ω i) x‖ ≤ exp R * B := by
        rw [inc, smul_apply, norm_mul, norm_of_nonneg (ω i).R_pos.le]
        exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans
          (hω _ (Finset.mem_range.mp hi)))) (hB _) (norm_nonneg _) (exp_pos _).le
      simpa using norm_sum_le_of_le _ h

/-- Bounded convergence to the limiting profile gives L¹ convergence. -/
lemma mean_tendsto {f : ℕ → Profile} {S C : ℝ}
    (hs : ∀ n, (f n).RadialSupp S) (hb : ∀ n x, ‖f n x‖ ≤ C)
    (ht : ∀ᵐ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (p x))) :
    Tendsto (fun n ↦ ∫ x, |f n x - p x|) atTop (𝓝 0) := by
  rw [← integral_zero (α := TimeAxis) (μ := volume) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (f n - p).measurable.norm.aestronglyMeasurable)
    ((integrable_slab S C).add p.integrable.norm) ?_ ?_
  · refine fun n ↦ ae_of_all _ fun x ↦ ?_
    simpa using (norm_sub_le (f n x) (p x)).trans (add_le_add_left
      (by
        show ‖f n x‖ ≤ (slab S).indicator (fun _ ↦ C) x
        by_cases hx : x ∈ slab S
        · simpa [hx] using hb n x
        · simp [hx, not_ne_iff.mp (mt (hs n x) hx)]) _)
  · filter_upwards [ht] with x hx
    simpa using (hx.sub_const (p x)).norm

/-- Translates into `L¹` are continuous, so energy is measurable. -/
lemma measurable_cur (h : Bounds F P E) (hp : Good F p) (n j : ℕ) :
    Measurable (fun ω ↦ E (G.cur p n j ω)) := by
  apply LowerSemicontinuous.measurable
  intro ω b hb
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  refine eventually_iff_seq_eventually.mpr fun u hu ↦ ?_
  have ht : Continuous (fun v : Ω ↦ ∑ i ∈ Finset.range j, |(v i).t|) := by fun_prop
  obtain ⟨R,hR⟩ := ((ht.tendsto _).comp hu).bddAbove_range
  obtain ⟨S,C,D,hbnd⟩ := G.cur_bounds hp R
  have hbnd' m := hbnd n j (u m) fun i hi ↦ le_trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg ((u m) i).t) (Finset.mem_range.mpr hi))
    (hR (Set.mem_range_self m))
  refine (h.lsc (G.good_cur hp n j ω) (fun m ↦ G.good_cur hp n j (u m))
    ⟨S,fun m ↦ (hbnd' m).1⟩ (mean_tendsto (fun m ↦ (hbnd' m).1)
      (fun m ↦ (hbnd' m).2) ?_) _ hc).mono fun _ hm ↦ hbc.trans_le hm
  filter_upwards [ae_all_iff.mpr (fun i ↦
    (measurePreserving_mul_left volume (ω i)).quasiMeasurePreserving.ae
      G.hg.bv.ae_continuousAt)] with x hx
  simp only [cur, add_apply, sum_apply]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
  simp only [inc, smul_apply, left_apply, inv_inv]
  have hR : Continuous TimeType.R (X := TimeAxis) := by fun_prop
  have hi := tendsto_pi_nhds.mp hu i
  exact ((hR.tendsto _).comp hi).mul
    (tendsto_const_nhds.mul ((hx i).tendsto.comp (hi.mul_const x)))

/-! ### Expected cost of the walk -/

def M (E : Profile → ℝ) (p : Profile) (n j : ℕ) : ℝ :=
  ∫ ω, E (G.cur p n j ω) ∂G.law

def d (E : Profile → ℝ) : ℝ := G.k.mu * G.k.nu * E G.g

def b (E : Profile → ℝ) : ℝ := √(E G.g * E G.k)

private lemma cauchy {f : Ω → ℝ}
    (hi : Integrable f G.law) (hf : ∀ ω, 0 ≤ f ω) :
    Integrable (fun ω ↦ √(f ω)) G.law ∧
    (∫ ω, √(f ω) ∂G.law) ≤ √(∫ ω, f ω ∂G.law) := by
  have hs : Integrable (fun ω ↦ √(f ω)) G.law := by
    refine (hi.add (integrable_const 1)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact continuous_sqrt.comp_aestronglyMeasurable hi.1
    · rw [norm_of_nonneg (sqrt_nonneg _), Pi.add_apply]
      nlinarith [sq_sqrt (hf ω)]
  let s := ∫ ω, √(f ω) ∂G.law
  have hv := integral_mono (hs.const_mul (2*s)) (hi.add (integrable_const (s^2)))
    (fun ω ↦ show 2*s*√(f ω) ≤ f ω + s^2 by
      nlinarith [sq_sqrt (hf ω), sq_nonneg (s - √(f ω))])
  rw [integral_const_mul, integral_add' hi (integrable_const _), integral_const,
    probReal_univ, one_smul] at hv
  exact ⟨hs, le_sqrt_of_sq_le (by unfold s at hv; linarith)⟩

lemma b_nonneg : 0 ≤ G.b E := sqrt_nonneg _

variable (h : Bounds F P E)
include h

lemma M_nonneg (hp : Good F p) (n j : ℕ) : 0 ≤ G.M E p n j :=
  integral_nonneg fun ω ↦ h.nonneg (G.good_cur hp n j ω)

lemma d_nonneg : 0 ≤ G.d E :=
  mul_nonneg (mul_nonneg G.hm.le G.hk.nu_nonneg) (h.nonneg G.hg)

/-- The conditional step: fix the current profile `p` and resample. -/
lemma step (hp : Good F p) :
    Integrable (fun z ↦ E (p + G.inc z)) G.roll ∧
    (∫ z, E (p + G.inc z) ∂G.roll) ≤ E p + G.d E + 2 * G.b E * √(E p) := by
  obtain ⟨hi,hj⟩ := h.restrict hp (G.hg.smul G.hm.le) G.hk
  refine ⟨G.integrable_roll hi, ?_⟩
  rw [h.scale G.hg G.hm.le, mul_assoc (E p), sqrt_mul (h.nonneg hp),
    mul_assoc (G.k.mu^2), sqrt_mul (sq_nonneg _), sqrt_sq G.hm.le] at hj
  rw [integral_roll, div_le_iff₀ G.hm]
  exact hj.trans_eq (by unfold d b; ring)

lemma recursion (hp : Good F p) (n j : ℕ)
    (hi : Integrable (fun ω ↦ E (G.cur p n j ω)) G.law) :
    Integrable (fun ω ↦ E (G.cur p n (j+1) ω)) G.law ∧
    G.M E p n (j+1) ≤ G.M E p n j + G.d E + 2*G.b E * √(G.M E p n j) := by
  obtain ⟨hs,hc⟩ := G.cauchy hi (fun ω ↦ h.nonneg (G.good_cur hp n j ω))
  let resample (v : Ω × TimeAxis) := Function.update v.1 j v.2
  let f := fun ω ↦ E (G.cur p n j ω)
  let cost := fun ω ↦ E (G.cur p n (j+1) ω)
  let sample := cost ∘ resample
  have hm : Measurable cost := G.measurable_cur h hp n _
  have hsmpl : StronglyMeasurable sample :=
    (hm.comp (G.update j).measurable).stronglyMeasurable
  let bound ω := f ω + G.d E + 2*G.b E * √(f ω)
  have hbound : Integrable bound G.law :=
    (hi.add (integrable_const _)).add (hs.const_mul _)
  have hstep ω :
      Integrable (fun z ↦ sample (ω,z)) G.roll ∧
      (∫ z, sample (ω,z) ∂G.roll) ≤ bound ω := by
    simp only [sample, cost, resample, Function.comp_apply, cur_update]
    exact G.step h (G.good_cur hp n j ω)
  have hj : Integrable sample (G.law.prod G.roll) := by
    rw [integrable_prod_iff hsmpl.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω ↦ (hstep ω).1, ?_⟩
    have h0 v : 0 ≤ sample v := h.nonneg (G.good_cur hp ..)
    simp_rw [norm_of_nonneg (h0 _)]
    refine hbound.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact (StronglyMeasurable.integral_prod_right' hsmpl).aestronglyMeasurable
    · rw [norm_of_nonneg (integral_nonneg (fun _ ↦ h0 _))]
      exact (hstep ω).2
  refine ⟨((G.update j).integrable_comp hm.aestronglyMeasurable).mp hj, ?_⟩
  calc
    _ = ∫ v, sample v ∂G.law.prod G.roll := by
      exact (congrArg (fun μ ↦ ∫ ω, cost ω ∂μ) (G.update j).map_eq).symm.trans
        (integral_map (G.update j).measurable.aemeasurable hm.aestronglyMeasurable)
    _ = _ := integral_prod sample hj
    _ ≤ ∫ ω, bound ω ∂G.law := integral_mono hj.integral_prod_left hbound fun ω ↦ (hstep ω).2
    _ ≤ _ := by
      unfold bound f
      have ha : Integrable (fun ω ↦ E (G.cur p n j ω) + G.d E) G.law := hi.add (integrable_const _)
      rw [integral_add ha (hs.const_mul _), integral_const_mul,
        integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hc
        (mul_nonneg (by norm_num) G.b_nonneg)) _

lemma integrable_cur (hp : Good F p) (n j : ℕ) :
    Integrable (fun ω ↦ E (G.cur p n j ω)) G.law := by
  induction j with
  | zero => simp only [cur, Finset.range_zero, Finset.sum_empty]; exact integrable_const _
  | succ j ih => exact (G.recursion h hp n j ih).1

/-- Include the constant contributions of the remaining steps. -/
private lemma iterate_aux (hp : Good F p) (n j : ℕ) (hj : j ≤ n) :
    √(G.M E p n j + (n-j : ℝ)*G.d E) ≤ √(n^2*E p + n*G.d E) + j*G.b E := by
  induction j with
  | zero =>
    simp [M, cur, h.scale hp (Nat.cast_nonneg n)]
  | succ j ih =>
    have hj' : j ≤ n := by omega
    let V := G.M E p n j + (n-j : ℝ)*G.d E
    have hv : G.M E p n j ≤ V := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj')) (G.d_nonneg h))
    have hv' : 0 ≤ V := (G.M_nonneg h hp n j).trans hv
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hb := G.b_nonneg (E := E)
    refine le_trans ?_ (add_le_add_left (ih hj') _)
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ V + 2*G.b E * √(G.M E p n j) := by
        unfold V
        linarith [(G.recursion h hp n j (G.integrable_cur h hp ..)).2]
      _ ≤ V + 2*G.b E * √V := by gcongr
      _ ≤ (√V + G.b E)^2 := by nlinarith [sq_sqrt hv']

lemma iterate (hp : Good F p) {n : ℕ} (hn : 0 < n) :
    √(G.M E p n n) / n ≤ √(E p + G.d E / n) + G.b E := by
  rw [div_le_iff₀' (by positivity)]
  have eqn : n^2*E p + n*G.d E = n^2*(E p + G.d E/n) := by field_simp
  have hv := G.iterate_aux h hp n n le_rfl
  rwa [sub_self, zero_mul, add_zero, eqn, sqrt_mul (sq_nonneg _),
    sqrt_sq (by positivity), ← mul_add] at hv

end Game
end Walk
end BSD.P2.Amplification


namespace BSD.P2.Amplification

open Profile Filter
open scoped Topology

variable {F : Level} {P : Set Nat.Primes} {E : Profile → ℝ}
variable {p q r : Profile}

open MeasureTheory Real

namespace Walk.Game

open ProbabilityTheory

variable (G : Game F)

/-- The normalized profile. -/
def harvest (p : Profile) (n : ℕ) (ω : Ω) : Profile :=
  (n : ℝ)⁻¹ • G.cur p n n ω

/-- Limiting profile. -/
def target (p : Profile) : Profile :=
  p + G.k.transpose.convolve G.g

lemma good_harvest (hp : Good F p) (n : ℕ) (ω : Ω) :
    Good F (G.harvest p n ω) :=
  (G.good_cur hp ..).smul (by positivity)

lemma good_target (hp : Good F p) : Good F (G.target p) :=
  hp.add (G.hk.transpose.convolve G.hg)

/-! ### Pointwise strong law -/

private lemma inc_integral (x : TimeAxis) :
    ∫ z, G.inc z x ∂G.roll = G.k.transpose.convolve G.g x := by
  rw [integral_roll, div_eq_iff G.hm.ne', convolve_apply, ← integral_mul_const,
    ← integral_inv_eq_self]
  congr 1
  ext z
  simp [inc]
  ring

private lemma inc_integrable (x : TimeAxis) :
    Integrable (fun z ↦ G.inc z x) G.roll := by
  apply G.integrable_roll
  obtain ⟨C,hC⟩ := (G.k.mu • G.g).bounded
  have eqn z : G.k z * G.inc z x = z.R * G.k z * (G.k.mu • G.g) (z*x) := by
    simp [inc]; ring
  simp_rw [eqn]
  exact G.k.integrable_R.mul_bdd
    ((G.k.mu • G.g).measurable.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _ ↦ hC _)

private lemma iid {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hm : Measurable f) (hi : Integrable f μ) :
    let ν := Measure.infinitePi (fun _ : ℕ ↦ μ)
    ∀ᵐ ω ∂ν, Tendsto (fun n ↦ (∑ i ∈ Finset.range n, f (ω i)) / n)
      atTop (𝓝 (∫ z, f z ∂μ)) := by
  intro ν
  have he i : MeasurePreserving (fun ω ↦ ω i) ν μ := measurePreserving_eval_infinitePi _ _
  have hind : iIndepFun (fun i ω ↦ ω i) ν := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ (he i).measurable)]
    simp [ν, Measure.infinitePi_map_eval]
  have hident i : IdentDistrib (fun ω ↦ f (ω i)) f ν μ := by
    refine ⟨(hm.comp (he i).measurable).aemeasurable, hm.aemeasurable, ?_⟩
    exact (Measure.map_map hm (he i).measurable).symm.trans (congrArg (Measure.map f) (he i).map_eq)
  rw [← (hident 0).integral_eq]
  refine strong_law_ae_real (μ := ν) (fun i ω ↦ f (ω i)) ?_ ?_ ?_
  · exact (hident 0).symm.integrable_snd hi
  · exact (fun _ _ h ↦ (hind.indepFun h).comp hm hm)
  · exact (fun i ↦ (hident i).trans (hident 0).symm)

lemma pointwise (p : Profile) (x : TimeAxis) :
    ∀ᵐ ω ∂G.law, Tendsto (fun n ↦ G.harvest p n ω x) atTop (𝓝 (G.target p x)) := by
  have hm : Measurable (fun z ↦ G.inc z x) := by
    simp only [inc, smul_apply, left_apply, inv_inv]
    fun_prop
  filter_upwards [iid hm (G.inc_integrable x)] with ω hω
  rw [target, add_apply, ← inc_integral]
  refine (tendsto_const_nhds.add hω).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [harvest, cur, smul_apply, add_apply, sum_apply]
  field_simp

lemma ae_pointwise (p : Profile) :
    ∀ᵐ ω ∂G.law, ∀ᵐ x, Tendsto (fun n ↦ G.harvest p n ω x) atTop (𝓝 (G.target p x)) := by
  rw [Measure.ae_ae_comm]
  · exact ae_of_all _ (G.pointwise p)
  · refine measurableSet_tendsto_fun (fun n ↦ ?_) (by fun_prop)
    simp only [harvest, cur, smul_apply, add_apply, sum_apply, inc, left_apply]
    fun_prop

/-- Almost sure L¹ convergence, within a fixed slab. -/
lemma ae_tendsto (hp : Good F p) :
    ∃ S, ∀ᵐ ω ∂G.law, (∀ n, (G.harvest p n ω).RadialSupp S) ∧
      Tendsto (fun n ↦ ∫ x, |G.harvest p n ω x - G.target p x|) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := G.hk.compact
  obtain ⟨S,C,D,hb⟩ := G.cur_bounds hp R
  refine ⟨S, ?_⟩
  filter_upwards [G.ae_supp, G.ae_pointwise p] with ω hω ht
  have hb' n := hb n n ω (fun i _ ↦ hR _ (hω i))
  have hs n : (G.harvest p n ω).RadialSupp S := (hb' n).1.smul _
  refine ⟨hs, mean_tendsto (C := |C+D|) hs (fun n x ↦ ?_) ht⟩
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [harvest]
  · rw [harvest, smul_apply, norm_mul, norm_inv, norm_natCast]
    refine le_trans ?_ (le_abs_self _)
    rw [inv_mul_le_iff₀ (by positivity), mul_add]
    exact (hb' n).2 x

lemma inequality (h : Bounds F P E) (hp : Good F p) :
    √(E (G.target p)) ≤ √(E p) + G.b E := by
  let f n ω := E (G.harvest p n ω)
  let a := E (G.target p)
  have hscale n ω : f n ω = (n:ℝ)⁻¹ ^ 2 * E (G.cur p n n ω) :=
    h.scale (G.good_cur hp ..) (by positivity)
  have hi n : Integrable (f n) G.law := by
    rw [funext (hscale n)]
    exact (G.integrable_cur h hp n n).const_mul _
  have hj n : Integrable (fun ω ↦ min (f n ω) a) G.law := (hi n).inf (integrable_const _)
  -- Fatou by bounded convergence on the truncations
  have ht : Tendsto (fun n ↦ ∫ ω, min (f n ω) a ∂G.law) atTop (𝓝 a) := by
    have : a = ∫ _ω, a ∂G.law := by simp
    refine (tendsto_integral_of_dominated_convergence _ (fun n ↦ (hj n).1)
      (integrable_const a) ?_ ?_).mono_right (le_of_eq (congrArg nhds this.symm))
    · intro n
      refine ae_of_all _ fun ω ↦ ?_
      have h0 : 0 ≤ min (f n ω) a :=
        le_min (h.nonneg (G.good_harvest hp ..)) (h.nonneg (G.good_target hp))
      rw [norm_of_nonneg h0]
      exact min_le_right ..
    · obtain ⟨S,hS⟩ := G.ae_tendsto hp
      filter_upwards [hS] with ω hω
      refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ Eventually.of_forall
        fun _ ↦ (min_le_right ..).trans_lt hb⟩
      obtain ⟨c,hbc,hc⟩ := exists_between hb
      filter_upwards [h.lsc (G.good_target hp) (fun n ↦ G.good_harvest hp n ω)
        ⟨S,hω.1⟩ hω.2 _ hc] with n hn
      exact lt_min (hbc.trans_le hn) hb
  have hu : Tendsto (fun n : ℕ ↦ E p + G.d E / n) atTop (𝓝 (E p)) := by
    simpa using (tendsto_const_nhds (x := E p)).add (tendsto_const_div_atTop_nhds_zero_nat (G.d E))
  refine le_of_tendsto_of_tendsto ht.sqrt (hu.sqrt.add_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (sqrt_le_sqrt (integral_mono (hj n) (hi n) fun _ ↦ min_le_left ..)).trans ?_
  simp_rw [hscale]
  rw [integral_const_mul, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity),
    ← div_eq_inv_mul]
  exact G.iterate h hp hn

end Walk.Game

variable (h : Bounds F P E)
variable {g : Profile}

include h

theorem Bounds.zero : E 0 = 0 := by
  simpa using h.scale (p := 0) Phase.zero (le_refl 0)

/-- Convolution inequality for one pair. -/
theorem Bounds.sqrt_convolve {f : Profile} (hp : Good F p) (hf : Good F f)
    (hg : Good F g) :
    √(E (p + f.convolve g)) ≤ √(E p) + √(E f * E g) := by
  rcases hf.transpose.mu_nonneg.eq_or_lt with hz | hm
  · have hzero : f.toFun =ᵐ[volume] 0 :=
      (nu_eq_zero_iff hf.nonneg).mp (by simpa using hz.symm)
    have : f.convolve g = 0 := by
      ext
      rw [convolve_apply, zero_apply]
      apply integral_eq_zero_of_ae
      filter_upwards [hzero] with x hx using mul_eq_zero_of_left hx _
    rw [this, add_zero]
    exact le_add_of_nonneg_right (sqrt_nonneg _)
  let G : Walk.Game F := ⟨_,_,hf.transpose,hg,hm⟩
  simpa only [Walk.Game.target, Walk.Game.b, G, transpose_transpose,
    h.transpose hf, mul_comm (E g)] using G.inequality h hp

theorem Bounds.convolve_le {f : Profile} (hf : Good F f) (hg : Good F g) :
    E (f.convolve g) ≤ E f * E g := by
  have := h.sqrt_convolve Phase.zero hf hg
  rwa [zero_add, h.zero, sqrt_zero, zero_add,
    sqrt_le_sqrt_iff (mul_nonneg (h.nonneg hf) (h.nonneg hg))] at this

theorem Bounds.convolution (hp : Good F p) (L : List (Profile × Profile))
    (hL : ∀ x ∈ L, Good F x.1 ∧ Good F x.2) :
    √(E (p + (L.map (fun x ↦ x.1.convolve x.2)).sum)) ≤
      √(E p) + (L.map (fun x ↦ √(E x.1 * E x.2))).sum := by
  induction L generalizing p with
  | nil => simp
  | cons x _ ih =>
    obtain ⟨ha,hb⟩ := hL x List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← add_assoc, ← add_assoc]
    exact (ih (hp.add (ha.convolve hb)) (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))).trans
      (add_le_add_left (h.sqrt_convolve hp ha hb) _)

end BSD.P2.Amplification

end OAI.NumberTheory.BirchSwinnertonDyer
