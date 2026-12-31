module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadSpectrum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FourthRadSpaceTime -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT

-- internal

/-!
# L² bounds for regular fields on the torus

API for `Scale.L2T` on complex fields: algebra, multiplier bounds (including
derivatives), Bernstein estimates (trace, sup). See also `Rad.Spectrum` for spectra, sup and symbol estimates.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory
open scoped ComplexConjugate

section
namespace Torus

variable {d : ℕ} {f : X d → ℂ}

lemma plancherel_n2t (hf : MemLp f 2 (μ d)) :
    HasSum (fun k => ‖fc f k‖ ^ 2) (n2t f ^ 2) := /-impl-/ by
  rw [n2t_sq]; exact plancherel hf

lemma norm_fc_le_n2t (hf : MemLp f 2 (μ d)) (k : Z d) : ‖fc f k‖ ≤ n2t f := /-impl-/ by
  rw [← sq_le_sq₀ (norm_nonneg _) (n2t_nonneg _)]
  rw [← (plancherel_n2t hf).tsum_eq]
  exact (plancherel_n2t hf).summable.le_tsum k (fun _ _ => sq_nonneg _)

end Torus
end

namespace Scale
open scoped Dominance Price

open Torus

variable {K : Scale} {d : ℕ} {a b : ℝ}
variable {f g : ℋ (X d → ℂ)}

/-! ## Basic estimates -/

lemma L2T.bd (h : K.L2T a f) : K.Bd a (n2t f) := /-impl-/
  h

lemma L2T.mono (h : K.L2T a f) (hab : a ≤ b) : K.L2T b f := /-impl-/
  h.bd.mono hab

lemma L2T.congr (h : K.L2T a f) (he : Ev (f = g)) : K.L2T a g := /-impl-/
  h.bd.congr (by evt [he]; rw [he])

-- begin internal

private lemma l2_le {r : ℋ ℝ} (hr : K.Bd a r) (h : Ev (n2t f ≤ r)) : K.L2T a f := by
  apply hr.mono_left
  evt [h]
  exact ((abs_of_nonneg (n2t_nonneg _)).le.trans h).trans (le_abs_self _)

private lemma l2_mem (h : K.RegT f) : Ev (MemLp f 2 (μ d)) := by
  evt [h.continuous_cplx] with h; exact memLp_μ h 2

private lemma probe (h : K.L2T a f) (rf : K.RegT f) : K.g.LTwo (μ d) f (K.val ^ a) :=
  Gauge.LTwo.of_norm2 ((l2_mem rf).mono fun h => h.integrable_norm_pow (by decide)) h.bd.dom

-- end internal

lemma SupT.l2 (hf : K.SupT a f) : K.L2T a f := /-impl-/ by
  apply Bd.of_dom
  apply Gauge.LTwo.norm2
  filter_upwards [LProbe.one_le _] with z h
  dominance only [hf z.x, h]

lemma L2T.add (hf : K.L2T a f) (hg : K.L2T a g) (rf : K.RegT f) (rg : K.RegT g) :
    K.L2T a (f+g) := /-impl-/ by
  apply l2_le (hf.bd.add hg.bd)
  evt [l2_mem rf, l2_mem rg] with hf hg
  exact norm2_add_le hf hg

lemma L2T.neg (hf : K.L2T a f) : K.L2T a (-f) := /-impl-/ by
  apply hf.bd.congr
  evt []; simp [n2t, norm2]

lemma L2T.sub (hf : K.L2T a f) (hg : K.L2T a g) (rf : K.RegT f) (rg : K.RegT g) :
    K.L2T a (f-g) := /-impl-/ by
  simpa only [sub_eq_add_neg] using hf.add hg.neg rf rg.neg

lemma L2T.sum {ι : Type*} [Fintype ι] {f : ℋ (ι → X d → ℂ)}
    (hf : ∀ i : ι, K.L2T a (f i)) (rf : ∀ i : ι, K.RegT (f i)) :
    K.L2T a (∑ i, f i) := /-impl-/ by
  apply l2_le (Bd.sum Finset.univ (f := fun i => n2t (f i)) (fun i _ => (hf i).bd))
  have hm : Ev (∀ i, MemLp (f i) 2 (μ d)) := Filter.eventually_all.mpr fun i => l2_mem (rf i)
  evt [hm]
  exact norm2_sum_le (fun i _ => hm i)

lemma L2T.conj (hf : K.L2T a f) : K.L2T a (fun x => conj (f x)) := /-impl-/ by
  apply hf.bd.congr
  evt []; simp [n2t, norm2]

lemma L2T.smul {z : ℋ ℂ} (hf : K.L2T a f) (hz : K.Bd b z) :
    K.L2T (b+a) (z • f) := /-impl-/ by
  apply (hz.norm.mul hf.bd).congr
  evt []
  exact (norm2_smul _).symm

lemma SupT.mul_l2 (hf : K.SupT a f) (hg : K.L2T b g) (rg : K.RegT g) :
    K.L2T (a+b) (f*g) := /-impl-/ by
  apply Bd.of_dom
  apply Gauge.LTwo.norm2
  filter_upwards [probe hg rg] with z h
  apply ((hf z.x).dom.mul h).congr_right
  evt []; rw [Real.rpow_add K.pos, mul_assoc]

lemma L2T.fc (hf : K.L2T a f) (rf : K.RegT f) (k : ℋ (Z d)) :
    K.Bd a (fc f k) := /-impl-/ by
  apply hf.bd.mono_left
  evt [l2_mem rf] with hf
  exact (norm_fc_le_n2t hf _).trans (le_abs_self _)

lemma RegT.vanish_iff_l2 (rf : K.RegT f) :
    K.VanishT f ↔ K.Negl (n2t f) := /-impl-/ by
  constructor
  · intro h a; exact SupT.l2 (f := f) (fun x => h x a)
  · intro h
    exact rf.negl_iff_fc.mpr fun k a => L2T.fc (h a) rf k

lemma L2T.transfer (hf : K.L2T a f) (rf : K.RegT f) (rg : K.RegT g)
    (h : K.VanishT (f-g)) :
    K.L2T a g := /-impl-/ by
  have hn : K.L2T a (f-g) := SupT.l2 fun x => h x a
  exact (hf.sub hn rf (rf.sub rg)).congr (by evt []; rw [sub_sub_cancel])

/-! ## Multiplier bounds -/

/-- Parseval under regularity. -/
lemma RegT.n2t_sq (rf : K.RegT f) :
    Ev (HasSum (fun k => ‖fc f k‖ ^ 2) (n2t f ^ 2)) := /-impl-/ by
  evt [l2_mem rf] with hf; exact plancherel_n2t hf

-- begin internal

private lemma l2_compare_exact (hf : K.L2T a f) (rf : K.RegT f) (rg : K.RegT g)
    (h : Ev (∀ k, ‖fc g k‖ ≤ K.val ^ b * ‖fc f k‖)) :
    K.L2T (b+a) g := by
  apply l2_le ((K.pow_mag b).bd.mul hf.bd)
  evt [rf.n2t_sq, rg.n2t_sq, h] with hf hg h
  rw [← sq_le_sq₀ (n2t_nonneg _) (mul_nonneg (Real.rpow_nonneg K.pos.le _) (n2t_nonneg _)),
    mul_pow]
  refine hasSum_le ?_ hg (hf.mul_left _)
  intro k; rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h k) _

-- end internal

/-- Multiplier estimate by testing on the output spectrum. -/
lemma L2T.compare_fc (hf : K.L2T a f) (rf : K.RegT f) (rg : K.RegT g)
    (h : ∀ k : ℋ (Z d), K.Spec g k → ∀ c : ℝ, b < c →
      Ev (‖Torus.fc g k‖ ≤ K.val ^ c * ‖Torus.fc f k‖)) :
    K.L2T (a+b) g := /-impl-/ by
  apply Bd.close
  intro e he
  let c := e-a
  have hbc : b < c := by price!
  let s : ℋ (Set (Z d)) := {k | ‖Torus.fc g k‖ ≤ K.val ^ c * ‖Torus.fc f k‖}
  have rp := rg.project s
  have hp : K.L2T (c+a) (project s g) := by
    apply l2_compare_exact hf rf rp
    evt [rg.fc_project s] with h
    intro k
    rw [h]
    by_cases hm : k ∈ s
    · rw [Set.indicator_of_mem hm]
      exact hm
    · rw [Set.indicator_of_notMem hm, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg K.pos.le _) (norm_nonneg _)
  exact (hp.transfer rp rg (rg.vanish_project s (fun k hk => h k hk c hbc))).bd.mono
    (by price!)

lemma L2T.mult (hf : K.L2T a f) (rf : K.RegT f)
    {m : ℋ (Z d → ℂ)} (hm : K.FPoly m)
    (h : ∀ k : ℋ (Z d), K.Spec f k → K.Bd b (m k)) :
    K.L2T (a+b) (multiplier m f) := /-impl-/ by
  apply hf.compare_fc rf (rf.mult hm)
  intro k hk c hc
  evt [rf.fc_mult hm, h k (hk.of_mult rf hm).1 c hc] with he hk
  rw [he, Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

lemma L2T.pd_shift (hf : K.L2T a f) (rf : K.RegT f) (i : Fin d)
    {t : ℋ ℝ} (ht : K.Modt t)
    (h : ∀ k : ℋ (Z d), K.Spec f k → K.Bd b (lat k i - t)) :
    K.L2T (a+b) (StableAttractors.pd i f - (Complex.I*t) • f) := /-impl-/ by
  have hz : K.Modt (Complex.I*t) := by dominance only [ht]
  have rs := rf.csmul hz
  have rp := rf.pd i
  apply hf.compare_fc rf (rp.sub rs)
  intro k hk c hc
  have hspec := (hk.of_sub rp rs).elim (fun h => h.of_pd rf) (Spec.of_csmul hz)
  evt [rp.int_fc, rs.int_fc, rf.fc_pd i, h k hspec c hc] with hp hs he hk
  rw [fc_sub hp hs, Pi.sub_apply, he,
      show Torus.fc (_ • f) = _ from fc_smul (Complex.I*t) f, Pi.smul_apply, smul_eq_mul,
      ← sub_mul, ← mul_sub, ← Complex.ofReal_sub, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

lemma L2T.pd (hf : K.L2T a f) (rf : K.RegT f) (i : Fin d)
    (h : ∀ k : ℋ (Z d), K.Spec f k → K.Bd b (lat k i)) :
    K.L2T (a+b) (pd i f) := /-impl-/ by
  simpa only [Complex.ofReal_zero, mul_zero, zero_smul, sub_zero] using
    hf.pd_shift rf i (t := 0) (K.const_bd _).modt (by simpa only [sub_zero])

/-! ## Traces -/

lemma L2T.overU (hf : K.L2T a f) (rf : K.RegT f) : K.L2T a (overU f) := /-impl-/ by
  apply hf.bd.congr
  evt [rf.continuous_cplx] with hf
  exact (n2t_overU hf).symm

lemma l2_le_sq {r : ℋ ℝ} (hr : K.Bd (2*a) r) (h : Ev (n2t f ^ 2 ≤ r)) : K.L2T a f := /-impl-/ by
  unfold L2T
  dominance only [hr, h]

variable {F : ℋ (X (d+1) → ℂ)}

/-- Trace bound with given temporal spectrum bound. -/
lemma L2T.atU (hf : K.L2T a F) (rf : K.RegT F)
    (hb : 0 ≤ b) (h : ∀ k : ℋ (Z (d+1)), K.Spec F k → K.Bd b (lat k 0))
    (u : ℋ ℝ) :
    K.L2T (a+b/2) (Torus.atU u F) := /-impl-/ by
  refine l2_le_sq (r := n2t F ^ 2 + (4 * Real.pi) * (n2t (StableAttractors.pd 0 F) * n2t F))
    (by dominance only [hf.bd, (hf.pd rf 0 h).bd, hb]) ?_
  evt [rf.contDiff 1, rf.per] with h hp
  norm_cast at h
  exact slice_bound h hp u

-- begin internal

open Filter
open scoped Real

private lemma short_probe {r : ℋ ℝ} (hr : Ev (0 ≤ r)) :
    ∀ᶠ z in lProbe (sliceMeasure (-π) π), Ev (|z.x| ≤ r^2 → 1 ≤ r * z.b) := by
  let f : ℋ (ℝ → ℝ) := (Set.Icc (-(r^2)) (r^2)).indicator (fun _ => 1)
  refine (LProbe.le_budget (u := f) (r := r) ?_).mono fun z h => ?_
  · evt [hr]
    refine ⟨fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x,
      (integrable_const _).indicator measurableSet_Icc, ?_⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one]
    exact (Real.sqrt_le_iff ..).mpr ⟨hr, slice_measure_bound (sq_nonneg _)⟩
  · evt [h]
    intro hx
    simpa only [f, Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hx)), Real.sqrt_one] using h

-- end internal

/-- Spacetime bound from trace bounds and short support. -/
lemma L2T.of_atU_small (hf : ∀ u : ℋ ℝ, K.L2T a (Torus.atU u F)) (rf : K.RegT F)
    (hb : ∀ x : ℋ (X (d+1)), Ev (x ∈ cube (d+1)) → ¬ K.Negl (F x) → K.Bd b (x 0)) :
    K.L2T (a+b/2) F := /-impl-/ by
  apply Bd.close
  intro c hc
  -- Test at a probe in time then one in space. Slice bounds pay for
  -- the spatial probe at cost a; where significant, time lies in an
  -- interval of radius K^(2*(c-a)), so its probe supplies the saving.
  have hr : Ev (0 ≤ K.val ^ (c-a)) := by evt []; exact Real.rpow_nonneg K.pos.le _
  suffices K.g.LTwo (sliceMeasure (-π) π) (fun t => n2t (Torus.atU t F)) (K.val ^ c) by
    apply (Bd.of_dom this.norm2).congr
    evt [rf.continuous_cplx] with hc; exact (n2t_slice hc).symm
  filter_upwards [short_probe hr, LProbe.ae (.all slice_ae), LProbe.one_le _] with t save ht bt
  apply Gauge.LTwo.norm2
  filter_upwards [probe (hf t.x) (rf.atU _), LProbe.ae (.all (ae_cube d)), LProbe.one_le _]
    with y h hy by'
  change K.g.Dom (F (X.cons t.x y.x)) _ at h ⊢
  by_cases hn : K.Negl (F (X.cons t.x y.x))
  · dominance only [hn, bt, by']
  · have loc := hb _ ((ht.and hy).mono fun h => (cons_cube_iff ..).mpr h) hn
    have hs : Ev (1 ≤ K.val ^ (c-a) * t.b) := by
      evt [save, loc (c-a+(c-a)) (by price)] with save loc
      rw [Real.rpow_add K.pos, X.cons_zero, ← sq] at loc
      exact save loc
    dominance only [hs, h]

lemma L2T.of_atU (hf : ∀ u : ℋ ℝ, K.L2T a (Torus.atU u F)) (rf : K.RegT F) :
    K.L2T a F := /-impl-/ by
  have hb (x : ℋ (X (d+1))) (hx : Ev (x ∈ cube (d+1))) : K.Bd 0 (x 0) := by
    apply (K.const_bd Real.pi).mono_left
    evt [hx]
    exact (abs_le.mpr ⟨(hx 0).1.le, (hx 0).2⟩).trans (le_abs_self _)
  simpa only [zero_div, add_zero] using L2T.of_atU_small hf rf (fun x hx _ => hb x hx)

/-- Bernstein inequality by repeated slicing. -/
lemma L2T.sup (hf : K.L2T a f) (rf : K.RegT f)
    (hb : 0 ≤ b) (h : ∀ k : ℋ (Z d), K.Spec f k → K.Bd b (lat k)) :
    K.SupT (a+d*b/2) f := /-impl-/ by
  induction d generalizing a with
  | zero =>
    intro x
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    apply hf.bd.mono_left
    evt []; rw [n2t_zero_dim f x, norm_norm]
  | succ d ih =>
    intro x
    have hs := hf.atU rf hb (fun k hk =>
      (h k hk).mono_left (by evt []; exact norm_le_pi_norm _ _)) (x 0)
    have rs := rf.atU (x 0)
    have hy := ih hs rs (by
      intro k hk
      obtain ⟨j, he, hj⟩ := hk.of_atU rf
      apply (h j hj).mono_left
      evt [he]
      rw [← he]
      exact X.norm_tail_le (lat j)) (X.tail x)
    simp only [Torus.atU, X.cons_tail] at hy
    exact hy.mono (by price)

end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
