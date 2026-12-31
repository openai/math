module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Lab.Physical
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Rim
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Readback
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDeriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Echo recurrence in the log radial model

From a model trace, construct an invariant obstruction at the seam.
Short-time propagation of the approximate equation gives a recurrence
up to bounded error on L², initially for very regular tests. Extend by
the anisotropic bound. Iterate the dichotomy, obtaining an exact
recurrence carrying the same singular part (the same readback).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

noncomputable section

open Set Filter Topology Cyl ER Wave Wave.HF
open scoped Matrix.Norms.Elementwise Accelerate

open Torus MeasureTheory

/-! ## Varying tests

Differentiate pairing with the model trace along transported tests.
First record continuity and differentiation on the torus side.
-/

lemma small_fc (t : ℝ) {f : ℝ → X 3 → ℝ} (n : ℕ) (h : Joint n f) (hz : f t = 0) :
    ∃ b : ℝ → ℝ, Tendsto b (𝓝 t) (𝓝 0) ∧ ∀ s, (tor 3).Bd n (fcr (f s)) (b s) := by
  induction n generalizing f with
  | zero =>
    have hc : CAt 0 (fun s => ∫ x, f s x ^ 2 ∂μ 3) t :=
      (intJet_compact_measure (isBounded_cube 3).isCompact_closure
        ((ae_cube 3).mono fun _ hx => subset_closure hx)
        (fun x _ => (h.reg _).pow 2)).reg
    refine ⟨fun s => Real.sqrt (∫ x, f s x ^ 2 ∂μ 3), ?_, fun s => ?_⟩
    · simpa [hz] using hc.continuousAt.tendsto.sqrt
    · rw [Nat.cast_zero]
      simpa using! bd_fc (memLp_μ (Complex.continuous_ofReal.comp (h.cl s).cont) 2)
  | succ n ih =>
    have hp (i) : Joint n (fun s => pd i (f s)) :=
      ⟨fun p => (h.reg p).pd_snd i le_rfl, fun s => (h.per s).pd i⟩
    choose b hb hd using fun i => ih (hp i) (by funext; simp [hz, pd])
    obtain ⟨a, ha, hf⟩ := ih ⟨fun p => (h.reg p).lower (by simp), h.per⟩ hz
    refine ⟨fun s => Real.sqrt (a s ^ 2 + ∑ i, b i s ^ 2), ?_, fun s => ?_⟩
    · simpa using ((ha.pow 2).add (tendsto_finsetSum Finset.univ
        (fun i _ => (hb i).pow 2))).sqrt
    · rw [Nat.cast_succ]
      exact bd_of_dp (hf s) (fun i => by
        rw [← ((h.cl s).lower (by simp)).fcr_pd]
        exact hd i s)

lemma Joint.cont {f : ℝ → Probe} (h : Joint 2 f) (I) :
    HH.ContOn 2 (fun s => coeff (f s)) I := by
  intro t _
  have hg (i) : Joint 2 (fun s x => (f s - f t) x i) :=
    ⟨fun p => contDiffAt_pi.mp ((h.reg p).sub ((h.cl t).reg p.2 |>.comp p contDiffAt_snd)) i,
      fun s x k => by simp [h.per _ x k]⟩
  choose b hb hd using fun i => small_fc t 2 (hg i) (by funext; simp)
  apply HScale.Lim.mono _ nhdsWithin_le_nhds
  refine (h.cl t).coeff₂.lim_const.of_close (d := fun s => Real.sqrt (∑ i, b i s ^ 2))
    (.of_forall fun s => ?_) ?_
  · rw [← sub_add_cancel (f s) (f t), coeff_add ((h.cl s).cont.sub (h.cl t).cont)
      (h.cl t).cont, add_sub_cancel_right]
    exact HScale.bd_pi_finite (fun i => hd i s)
  · simpa using (tendsto_finsetSum Finset.univ (fun i _ => (hb i).pow 2)).sqrt

/-- Joint C³ and given pointwise derivative: continuous H² curve,
joint C² velocity, derivative identity in Fourier space. -/
lemma Joint.der {f g : ℝ → Probe} (h : Joint 3 f)
    (hp : ∀ t, Per (g t)) (hd : ∀ t x, HasDerivAt (fun s => f s x) (g t x) t) (I) :
    HH.ContOn 2 (fun s => coeff (f s)) I ∧ Joint 2 g ∧
      Der I (fun s => coeff (f s)) (fun s => coeff (g s)) := by
  have hg : Joint 2 g := by
    refine ⟨fun p => ?_, hp⟩
    rw [show Function.uncurry g = _ from funext fun p => (hd p.1 p.2).deriv.symm]
    simpa only [pd_real] using! ((h.reg p).pd_fst (l := 2) () le_rfl)
  refine ⟨Joint.cont ⟨fun p => (h.reg p).lower (by decide), h.per⟩ I, hg, ?_⟩
  intro i k t _
  refine (hasDerivAt_fc (f := fun r x => f r x i) (g := fun r x => g r x i)
    univ_mem ?_ ?_ ?_ k).hasDerivWithinAt
  · exact fun r _ => Complex.continuous_ofReal.comp ((h.cl r).eval i).cont
  · exact fun r _ x => Complex.continuous_ofReal.continuousAt.comp
      (contDiffAt_pi.mp (hg.reg (r, x)) i).continuousAt
  · exact fun r _ x =>
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_pi.mp (hd r x) i)

lemma coeff_neg {ψ : Probe} (h : Continuous (-ψ)) : coeff (-ψ) = -coeff ψ := by
  rw [eq_neg_iff_add_eq_zero, ← coeff_add h (by simpa using h.neg),
    neg_add_cancel, coeff_zero]

lemma pair_neg (x y : FVec) : HH.pair x (-y) = -HH.pair x y := by
  simpa using HH.pair_smul_right (-1) x y

namespace Lab
variable (m : Lab) {w w' : ℝ → FVec} {ψ : Probe}
    (ht : m.Trace w w')
include ht

lemma look_der (h : FineTest ψ) (t) (hts : t ∈ Icc 0 m.L) :
    HasDerivWithinAt (fun s => look (w s) (m.push m.L s ψ))
      (look (w' t) (m.push m.L t ψ) - look (w t) (m.G t (m.push m.L t ψ)))
      (Icc 0 m.L) t := by
  let p s := m.push m.L s ψ
  have hj : Joint 3 (fun s => rim (p s)) :=
    ⟨fun z => (rim_joint (t := z.1) (f := p) (fun x _ => m.push_reg m.L _ h x) z.2).lower (by decide),
      fun _ => rim_per _⟩
  let g := fun s => -rim (m.G s (p s))
  have hp (s) : Per (g s) := fun x k => by simp [g, rim_per _ x k]
  have hd (s x) : HasDerivAt (fun r => rim (p r) x) (g s x) s := by
    obtain ⟨k, hk⟩ := (existsUnique_cube x).exists
    simp_rw [← rim_per _ x k, ← hp _ x k]
    simp only [g, Pi.neg_apply, rim_cube _ hk, ← smul_neg]
    exact (m.push_der _ _ h _).const_smul (cuff _)
  obtain ⟨hc, hg, hder⟩ := hj.der hp hd (Icc 0 m.L)
  have hi := ht.der.pair hder (ordConnected_Icc) ht.reg ht.reg' hc (hg.cont _)
    (by norm_num) (by norm_num) (by norm_num) t hts
  have he : coeff (g t) = -coeff (rim (m.G t (p t))) := coeff_neg (hg.cl t).cont
  rw [he, pair_neg, ← sub_eq_add_neg] at hi
  exact hi

omit ht in
lemma rim_ok (h : FineTest ψ) : Cl 2 (rim ψ) :=
  rim_cl fun x _ => (h.reg x trivial).lower (by decide)

omit ht in
lemma rim_has (h : FineTest ψ) : HH.Has (- -1) (coeff (rim ψ)) :=
  (rim_ok h).coeff₂.lower (by norm_num)

/-- Propagation along tests and jump control give one echo,
modulo L² error. -/
lemma one_echo : ∃ C, ∀ ψ, FineTest ψ →
    ‖look (w m.L) (m.back 1 ψ) - look (w m.L) ψ‖ ≤ C * size ψ := by
  obtain ⟨B, hB, hp⟩ := m.push_local
  obtain ⟨A, hA⟩ := ht.eqn
  obtain ⟨J, hJ⟩ := ht.jump
  refine ⟨J * capCost * B + |A| * B * ‖0 - m.L‖, fun ψ h => ?_⟩
  have h0 : 0 ∈ Icc 0 m.L := left_mem_Icc.mpr m.pos.le
  let q := m.push m.L 0 ψ
  have hq := m.push_fine m.L 0 h
  rw [back_one, add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (look (w 0) q) _).trans (add_le_add ?_ ?_)
  · have he : look (w m.L) q = look (w m.L - w 0) q + look (w 0) q := by
      nth_rw 1 [← sub_add_cancel (w m.L) (w 0)]
      exact (hJ.has.lower (by norm_num : (-1:ℝ) ≤ 0)).pair_add_left
        (ht.reg.has h0) (rim_has hq)
    rw [show m.push m.L 0 ψ = q from rfl, he, add_sub_cancel_right]
    refine (hJ.pair_norm_le ((rim_bd hq.cl hq.compact).lower (by norm_num))).trans ?_
    rw [mul_assoc _ B, mul_assoc J]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hp 0 h0 ψ h.test).1 capCost_nonneg) hJ.nonneg
  · have hi := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (m.look_der ht h) (C := |A| * (B * size ψ)) (fun t ht =>
        (hA t ht _ (m.push_fine _ _ h)).trans (mul_le_mul (le_abs_self _)
          (hp t ht _ h.test).1 (size_nonneg _) (abs_nonneg _)))
      (convex_Icc ..) (right_mem_Icc.mpr m.pos.le) h0
    rw [m.push_self _ h.test, ← mul_assoc |A|, mul_right_comm _ (size ψ)] at hi
    exact hi

end Lab

/-! ## Extend to rough tests by the anisotropic bound -/

lemma FineTest.add {ψ φ} (h : FineTest ψ) (g : FineTest φ) : FineTest (ψ+φ) :=
  ⟨fun x hx => (h.reg x hx).add (g.reg x hx), h.compact.add g.compact,
    (h.test.add g.test).off⟩

lemma FineTest.sub {ψ φ} (h : FineTest ψ) (g : FineTest φ) : FineTest (ψ-φ) :=
  ⟨fun x hx => (h.reg x hx).sub (g.reg x hx), h.compact.sub g.compact,
    (h.test.sub g.test).off⟩

/-- Strong approximation of one anisotropic test by fine tests. -/
structure Ap (f : ℕ → Probe) (ψ : Probe) : Prop where
  fine (n : ℕ) : FineTest (f n)
  ok : Test ψ
  lim : Tendsto (fun n => bound (f n-ψ)) atTop (𝓝 0)

namespace Ap
variable {f g : ℕ → Probe} {ψ φ : Probe}

lemma get (h : Test ψ) : ∃ f, Ap f ψ := by
  obtain ⟨f, hf, hb⟩ := h.approx
  exact ⟨f, hf, h, hb⟩

lemma fixed (h : FineTest ψ) : Ap (fun _ => ψ) ψ :=
  ⟨fun _ => h, h.test, by simp [bound]⟩

lemma size_lim (h : Ap f ψ) : Tendsto (fun n => size (f n)) atTop (𝓝 (size ψ)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ((h.fine n).test.cc.abs_sub h.ok.cc).trans (size_le _)) h.lim)

lemma bound_lim (h : Ap f ψ) : Tendsto (fun n => bound (f n)) atTop (𝓝 (bound ψ)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (h.fine n).test.abs_sub h.ok) h.lim)

lemma add (h : Ap f ψ) (k : Ap g φ) : Ap (fun n => f n + g n) (ψ+φ) := by
  refine ⟨fun n => (h.fine n).add (k.fine n), h.ok.add k.ok, ?_⟩
  have hi := h.lim.add k.lim
  rw [add_zero] at hi
  refine squeeze_zero (fun _ => bound_nonneg _) (fun n => ?_) hi
  rw [add_sub_add_comm]
  exact ((h.fine n).test.sub h.ok).triangle ((k.fine n).test.sub k.ok)

lemma back (m : Lab) (h : Ap f ψ) :
    Ap (fun n => m.back 1 (f n)) (m.back 1 ψ) := by
  simp_rw [m.back_one]
  refine ⟨fun n => m.push_fine _ _ (h.fine n), m.test_push _ _ h.ok, ?_⟩
  obtain ⟨C, _, hC⟩ := m.push_local
  have hi := h.lim.const_mul C
  rw [mul_zero] at hi
  refine squeeze_zero (fun _ => bound_nonneg _) (fun n => ?_) hi
  rw [← m.push_sub]
  exact (hC _ (left_mem_Icc.mpr m.pos.le) _ ((h.fine n).test.sub h.ok)).2

/-- Extend additive W bounded on fine tests to an anisotropic functional. -/
lemma extend {W : Probe → ℂ}
    (ha : ∀ ψ φ, FineTest ψ → FineTest φ → W (ψ+φ) = W ψ + W φ)
    (hb : ∃ C, ∀ ψ, FineTest ψ → ‖W ψ‖ ≤ C * bound ψ) :
    ∃ F, Functional F ∧
      ∀ f ψ, Ap f ψ → Tendsto (fun n => W (f n)) atTop (𝓝 (F ψ)) := by
  obtain ⟨C, hC⟩ := hb
  have close {a b p} (h : FineTest a) (k : FineTest b) (hp : Test p) :
      ‖W a - W b‖ ≤ |C| * (bound (a-p) + bound (b-p)) := by
    have e : W (a-b) = W a - W b :=
      eq_sub_of_add_eq (by rw [← ha _ _ (h.sub k) k, sub_add_cancel])
    rw [← e]
    refine (hC _ (h.sub k)).trans (mul_le_mul (le_abs_self _) ?_ (bound_nonneg _) (abs_nonneg _))
    rw [k.test.bound_sub_comm hp]
    simpa using (h.test.sub hp).triangle (hp.sub k.test)
  have ex (p) : ∃ z, ∀ f, Ap f p → Tendsto (fun n => W (f n)) atTop (𝓝 z) := by
    by_cases! hp : ¬ Test p
    · exact ⟨0, fun _ h => (hp h.ok).elim⟩
    obtain ⟨f, h⟩ := get hp
    have hc : CauchySeq (fun n => W (f n)) := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
      refine squeeze_zero (fun _ => dist_nonneg)
        (fun n => le_trans (dist_eq_norm ..).le (close (h.fine n.1) (h.fine n.2) hp)) ?_
      simpa using! ((h.lim.comp tendsto_fst).add (h.lim.comp tendsto_snd)).const_mul |C|
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨z, fun g k => ?_⟩
    have hd : Tendsto (fun n => W (g n) - W (f n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => close (k.fine n) (h.fine n) hp) ?_
      simpa using (k.lim.add h.lim).const_mul |C|
    simpa using hd.add hz
  choose F hF using ex
  refine ⟨F, ⟨?_, C, ?_⟩, fun f ψ => hF ψ f⟩
  · intro ψ φ hp hq
    obtain ⟨f, h⟩ := get hp
    obtain ⟨g, k⟩ := get hq
    exact tendsto_nhds_unique (hF _ _ (h.add k))
      (((hF _ _ h).add (hF _ _ k)).congr (fun n => (ha _ _ (h.fine n) (k.fine n)).symm))
  · intro ψ hp
    obtain ⟨f, h⟩ := get hp
    exact le_of_tendsto_of_tendsto' (hF _ _ h).norm (h.bound_lim.const_mul C)
      (fun n => hC _ (h.fine n))

end Ap

namespace Lab
variable (m : Lab)

structure Echo (W : Probe → ℂ) : Prop extends Functional W where
  echo : ∃ C ≥ (0:ℝ), ∀ ψ, Test ψ → ‖W (m.back 1 ψ) - W ψ‖ ≤ C * size ψ

lemma seam {w w'} (ht : m.Trace w w') :
    ∃ W, m.Echo W ∧ ∀ ψ, FineTest ψ → W ψ = look (w m.L) ψ := by
  obtain ⟨W, hW, h⟩ := Ap.extend (fun _ _ h k =>
    look_add (ht.reg.has (right_mem_Icc.mpr m.pos.le))
      ((rim_ok h).lower (by decide)) ((rim_ok k).lower (by decide))) ht.bd
  obtain ⟨C, hC⟩ := m.one_echo ht
  refine ⟨W, ⟨hW, |C|, abs_nonneg _, ?_⟩, fun ψ hp =>
    tendsto_nhds_unique (h _ _ (Ap.fixed hp)) tendsto_const_nhds⟩
  intro ψ hp
  obtain ⟨f, hf⟩ := Ap.get hp
  exact (le_of_tendsto_of_tendsto' (((h _ _ (hf.back m)).sub (h _ _ hf)).norm)
    (hf.size_lim.const_mul C) (fun n => hC _ (hf.fine n))).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (size_nonneg _))

/-! ## Iteration -/

namespace Echo
variable {m} {W : Probe → ℂ} (h : m.Echo W)
include h

/-- Iterate forward on fast. -/
lemma fast : ∃ C, ∀ ψ, Test ψ → ‖W ψ - W (m.proj ψ)‖ ≤ C * size ψ := by
  obtain ⟨A, hA, ha⟩ := h.echo
  obtain ⟨B, _, q, hq, hb⟩ := m.fast_bound
  obtain ⟨D, hD⟩ := h.bd
  refine ⟨A * B * q / (1-q), fun ψ hp => ?_⟩
  let u n := m.forth n (ψ - m.proj ψ)
  have hok := hp.sub (m.test_proj hp)
  have ht (n) : Test (u n) := m.forth_test _ hok
  have h0 : Tendsto (fun n => W (u n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hD _ (ht n)).trans
      (mul_le_mul (le_abs_self _) (hb n ψ hp).2 (bound_nonneg _) (abs_nonneg _))) ?_
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul B).mul_const
      (bound ψ)).const_mul |D|
  have hi (n) : dist (W (u n)) (W (u (n+1))) ≤ A * B * q * size ψ * q ^ n := by
    rw [dist_eq_norm, ← show m.back 1 (u (n+1)) = u n from m.forth_succ ..]
    refine (ha _ (ht _)).trans ((mul_le_mul_of_nonneg_left (hb _ ψ hp).1 hA).trans ?_)
    exact le_of_eq (by ring)
  have hf := dist_le_of_le_geometric_of_tendsto q _ hq.2 hi h0 0
  simpa [u, m.forth_zero hok, h.sub hp (m.test_proj hp), div_mul_eq_mul_div] using hf

/-- Iterate backward on slow to extract an exact invariant limit. -/
lemma realize :
    ∃ F C, m.Obstruction F ∧ ∀ ψ, Test ψ → ‖F ψ - W ψ‖ ≤ C * size ψ := by
  obtain ⟨A, hA, ha⟩ := h.echo
  obtain ⟨B, _, q, hq, hb⟩ := m.slow_bound
  obtain ⟨D, hD⟩ := h.fast
  let C := A * B / (1-q) + D
  let u ψ n := W (m.back n (m.proj ψ))
  have ht {ψ} (hp : Test ψ) (n) := m.back_test n (m.test_proj hp)
  have hi (ψ) (hp : Test ψ) (n) :
      dist (u ψ n) (u ψ (n+1)) ≤ A * B * size ψ * q ^ n := by
    unfold u
    rw [dist_comm, dist_eq_norm, Nat.add_comm, ← m.back_iterate]
    exact (ha _ (ht hp n)).trans ((mul_le_mul_of_nonneg_left (hb _ ψ hp) hA).trans
      (le_of_eq (by ring)))
  let F ψ := limUnder atTop (u ψ)
  have lim (ψ) (hp : Test ψ) : Tendsto (u ψ) atTop (𝓝 (F ψ)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric q _ hq.2 (hi ψ hp)))
  have close (ψ) (hp : Test ψ) : ‖F ψ - W ψ‖ ≤ C * size ψ := by
    have he := dist_le_of_le_geometric_of_tendsto q _ hq.2 (hi ψ hp) (lim ψ hp) 0
    simp only [u, m.back_zero (m.test_proj hp), dist_eq_norm, pow_zero, mul_one] at he
    unfold C
    rw [norm_sub_rev, add_comm _ D, add_mul, div_mul_eq_mul_div]
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add (hD ψ hp) he)
  refine ⟨F, C, ⟨⟨?_, ?_⟩, ?_, ?_⟩, close⟩
  · intro ψ φ hp hf
    refine tendsto_nhds_unique (lim _ (hp.add hf)) (((lim _ hp).add (lim _ hf)).congr
      (fun n => ?_))
    rw [← h.add (ht hp n) (ht hf n)]
    simp [u, m.proj_add, back, m.push_add]
  · obtain ⟨R, hR⟩ := h.bd
    refine ⟨|C| + R, fun ψ hp => ?_⟩
    rw [add_mul]
    exact (norm_le_norm_sub_add ..).trans (add_le_add ((close ψ hp).trans
      (mul_le_mul (le_abs_self _) (size_le _) (size_nonneg _) (abs_nonneg _))) (hR ψ hp))
  · intro n ψ hp
    have inv (φ) (hf : Test φ) : F (m.back n φ) = F φ := by
      refine tendsto_nhds_unique (lim _ (m.back_test n hf))
        (((lim _ hf).comp (tendsto_add_atTop_nat n)).congr (fun k => ?_))
      simp [u, m.proj_back, m.back_iterate]
    change F (m.forth n ψ) = _
    rw [← inv _ (m.forth_test _ hp), m.back_forth n hp]
  · intro ψ hp
    simp [F, u, m.proj_proj hp]

end Echo

/-- From traces with L² errors to exact recurrence, carrying the read. -/
public theorem recurrence {w w' : ℝ → FVec} {f h : FVec}
    (ht : m.Trace w w') (hr : m.Reads f h (look (w m.L))) :
    ∃ W, m.Obstruction W ∧ m.Reads f h W := by
  obtain ⟨W, hW, he⟩ := m.seam ht
  obtain ⟨F, C, hF, hC⟩ := hW.realize
  refine ⟨F, hF, m.transfer hr (C := C) (fun ψ hp => ?_)⟩
  rw [← he ψ hp]
  exact hC ψ hp.test

end Lab

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
