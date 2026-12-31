module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.API
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.RemovableSingularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Outer.Continuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Non-exception (PRS I.C.5; cf. SB Rb6, Rb8.1)

Provider of `ExceptionTheory`.

Change to the Euler normal form of `Continuation`; trace bound (provider
of `EulerTheory`). With the stage matching properties given, we get
local continuation charts for the scatterer, with consistent choice of
bad denominator locus.

For any frequency disk we then define an exceptional set (`Bad`) of
amplitude-frequency pairs. On the right it detects non-surjectivity of
the scatterer.

The second part of the file proves the Fredholm alternative for the square
and packet pieces (`alternative`), and shows that our exceptional set is
locally common zeros of holomorphic functions (`localZeros`). This
uses compactness and a finite rank adjustment for Fredholm operators
of index zero. Our continuation had controlled poles — the finite-factor
singularity now allows us to argue using a holomorphic enlarged matrix even
at resonance.

Finally we prove sparsity, especially the imaginary-frequency projection,
using a reflected frequency and a disk algebra form of the argument with
Weierstrass preparation. See `Cut.patch` for local projection and
`LocalZeros.sparse` for the global argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Outer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Filter Metric Set
open Function (Bijective Injective Surjective)
open scoped Topology FastInstances FastInstances.Normed Tempo Swift

section Bridge

variable {E I G X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup I] [NormedSpace ℂ I] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ## Clock

We use only positive times through the clock map itself; the power disk will
reach past both ends. -/

def clock (x t : ℝ) := x * t^400

namespace clock

variable {x t : ℝ}

lemma zero (x : ℝ) : clock x 0 = 0 := by simp [clock]
lemma one (x : ℝ) : clock x 1 = x := by simp [clock]

lemma pos (hx : 0 < x) (ht : 0 < t) : 0 < clock x t :=
  mul_pos hx (pow_pos ht _)

lemma maps (hx : 0 < x) : MapsTo (clock x) J' (Ioc 0 x) := fun _ h =>
  ⟨pos hx h.1, mul_le_of_le_one_right hx.le (pow_le_one₀ h.1.le h.2)⟩

lemma continuous (x : ℝ) : Continuous (clock x) :=
  continuous_const.mul (continuous_id.pow 400)

lemma cover_aux (x : ℝ) (ht : 0 < t) :
    Ioc 0 (clock x t) ⊆ clock x '' Ioc 0 t := by
  simpa only [zero] using intermediate_value_Ioc ht.le (continuous x).continuousOn

lemma cover (x : ℝ) : Ioc 0 x ⊆ clock x '' J' := by
  simpa only [one] using cover_aux x one_pos

lemma unclock {α : Type} {f : ℝ → α} {l : Filter α}
    (hx : 0 < x)
    (h : Tendsto (fun t => f (clock x t)) (𝓝[>] 0) l) :
    Tendsto f (𝓝[>] 0) l := by
  refine tendsto_def.mpr (fun s hs => ?_)
  obtain ⟨t, ht, sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (tendsto_def.mp h s hs)
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨clock x t, pos hx ht, ?_⟩
  intro y hy
  obtain ⟨u, hu, rfl⟩ := cover_aux x ht hy
  exact sub hu

lemma derivative (x : ℝ) (ht : 0 < t) :
    HasDerivAt (clock x) (t⁻¹ * 400 * clock x t) t := by
  refine ((hasDerivAt_pow _ t).const_mul x).congr_deriv ?_
  calc
    _ = (t⁻¹ * t) * (x * (400 * t^399)) := by rw [inv_mul_cancel₀ ht.ne', one_mul]; rfl
    _ = _ := by unfold clock; ring

lemma change_clock {y : ℝ → E} {v : E} (hx : 0 < x) (ht : t ∈ J')
    (h : HasDerivWithinAt y ((clock x t : ℂ)⁻¹ • v) (Ioc 0 x) (clock x t)) :
    HasDerivWithinAt (fun u => y (clock x u)) ((t : ℂ)⁻¹ • (400 : ℂ) • v) J' t := by
  refine (h.scomp t (derivative x ht.1).hasDerivWithinAt (maps hx)).congr_deriv ?_
  change ((t⁻¹ * 400 * clock x t : ℝ) : ℂ) • (clock x t : ℂ)⁻¹ • v = _
  rw [smul_smul, Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (pos hx ht.1).ne'), mul_one, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, mul_smul]

lemma power_pow (ht : 0 ≤ t) (n : ℕ) (a : ℂ) :
    power a (t ^ n) = (power a t)^n := by
  induction n with
  | zero => simp only [pow_zero, power_one]
  | succ n ih => rw [pow_succ, power_mul (pow_nonneg ht _) ht, ih, pow_succ]

lemma power_clock (hx : 0 ≤ x) (ht : 0 ≤ t) (a : ℂ) :
    power a (clock x t) = power a x * power (400 * a) t := by
  rw [clock, power_mul hx (pow_nonneg ht _), power_pow ht]
  exact congrArg _ (Complex.cpow_nat_mul _ 400 _).symm

end clock

/-! ## World slots -/

namespace Euler

variable (m : World)

def spectral (b z : ℂ) (j : Slot) : ℂ :=
  match j.val with
  | 0 => 0
  | 1 => 0.3
  | 2 => b * (1 + z) - 0.5
  | _ => b * (1 + z) + 0.1

def weights (b z : ℂ) : Weights where
  β := 400 * (b - 0.99)
  eig j := 400 * spectral b z j

def single (j k : Slot) : ℂ := if k = j then 1 else 0

def proj (j : Slot) : m.E →L[ℂ] m.E :=
  m.scale (single j 0) (single j 1) (single j 2) (single j 3)

lemma total (k : Slot) (v : E) : ∑ j, single j k • v = v := by
  simp only [← Finset.sum_smul, single, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, one_smul]

lemma sum (v : m.E) : ∑ j, proj m j v = v := by
  simp only [proj, World.scale_apply]
  ext <;> simp only [Prod.fst_sum, Prod.snd_sum, total]

lemma component (f : Slot → ℂ) (j k : Slot) (v : E) :
    single j k • f k • v = f j • single j k • v := by
  unfold single
  split
  · next e => rw [e, one_smul, one_smul]
  · rw [zero_smul, zero_smul, smul_zero]

lemma diagonal (b z : ℂ) (j : Slot) :
    proj m j ∘P ((400 : ℂ) • m.diag b z) = (weights b z).eig j • proj m j := by
  have e : proj m j ∘P m.diag b z = spectral b z j • proj m j := by
    apply ContinuousLinearMap.ext; intro v; ext
    · exact component (spectral b z) j 0 v.1.1
    · exact component (spectral b z) j 1 v.1.2.1
    · exact component (spectral b z) j 2 v.1.2.2
    · exact component (spectral b z) j 0 v.2.1
    · exact component (spectral b z) j 3 v.2.2
  simp only [comp_smul, e, smul_smul, weights]

lemma trace_slot (b z : ℂ) :
    m.look ∘P ((400 : ℂ) • m.diag b z) = 0 := by
  have e : m.look ∘P m.diag b z = 0 := by
    apply ContinuousLinearMap.ext; intro v; ext
    · exact zero_smul ℂ v.1.1
    · exact zero_smul ℂ v.2.1
  rw [comp_smul, e, smul_zero]

variable {m} {b z : ℂ} {x t : ℝ}

lemma powers_clock (hx : 0 ≤ x) (ht : 0 ≤ t) (b z : ℂ) :
    powers b (clock x t) = powers b x * (weights b z).P t := by
  refine Prod.ext ?_ (clock.power_clock hx ht (b - 0.99))
  simpa only [show (400 : ℂ)*0.01 = 4 by norm_num] using! clock.power_clock hx ht 0.01

lemma small_re (hb : 0.995 ≤ b.re) : 0.005 ≤ (b - 0.99).re := by
  rw [Complex.sub_re, Complex.re_ofScientific]
  linarith

lemma powers_le (hx : 0 < x) (hl : x ≤ 1) (hb : 0.995 ≤ b.re) :
    ‖powers b x‖ ≤ x ^ (0.005 : ℝ) := by
  change max ‖power 0.01 x‖ ‖power (b - 0.99) x‖ ≤ _
  rw [power_norm hx, power_norm hx, Complex.re_ofScientific]
  exact max_le (Real.rpow_le_rpow_of_exponent_ge hx hl (by norm_num))
    (Real.rpow_le_rpow_of_exponent_ge hx hl (small_re hb))

lemma re_mul (w : ℂ) : (400*w).re = 400*w.re := by
  rw [← Complex.ofReal_ofNat, Complex.re_ofReal_mul]

lemma re (hb : 0.995 ≤ b.re) : 2 ≤ (weights b z).β.re := by
  simp only [weights, re_mul]
  linarith only [small_re hb]

lemma good (h : 0.5 ≤ (b * (1 + z)).re) : (weights b z).Good := by
  intro j
  simp only [weights, re_mul]
  refine mul_nonneg (by norm_num) ?_
  unfold spectral
  split
  · exact le_rfl
  · rw [Complex.re_ofScientific]; norm_num
  · rw [Complex.sub_re, Complex.re_ofScientific]; exact sub_nonneg.mpr h
  · rw [Complex.add_re, Complex.re_ofScientific]; linarith

lemma good_right {a : ℝ} (ha : 1 ≤ a) (hz : 0 ≤ z.re) : (weights a z).Good := by
  apply good
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
  exact (show (0.5 : ℝ) ≤ 1 by norm_num).trans (one_le_mul_of_one_le_of_one_le ha
    (le_add_of_nonneg_right hz))

variable {s : Stage m} {D Z : Set ℂ} (h : s.Good D Z)

include h in
lemma diffB :
    DifferentiableOn ℂ (fun p => s.B p.1) (D ×ˢ Z) :=
  h.diffB.comp differentiableOn_fst (fun _ h => h.1)

def base : Base where
  Ω := D ×ˢ Z
  r := s.ρ / s.x₀ ^ (0.005 : ℝ)
  w p := weights (s.B p.1) p.2
  openΩ := h.openD.prod h.openZ
  one_r := (one_lt_div (Real.rpow_pos_of_pos h.x₀_pos _)).mpr h.small
  re _ hp := re (h.re _ hp.1)
  diffβ := ((diffB h).sub_const _).const_mul _
  diffEig j := by
    have g := (diffB h).fun_mul (differentiableOn_snd.const_add 1)
    simp only [weights]
    refine DifferentiableOn.const_mul ?_ _
    unfold spectral
    split
    · exact differentiableOn_const _
    · exact differentiableOn_const _
    · exact g.sub_const _
    · exact g.add_const _

/-! ## Change of variables -/

def rescale (s : Stage m) (u : Pair × Pair) :=
  powers (s.B u.1.1) s.x₀ * u.2

lemma rescale_mem {u} (hu : u ∈ (base h).domain) :
    rescale s u ∈ ball 0 s.ρ := by
  have e := powers_le h.x₀_pos h.x₀_le (h.re u.1.1 hu.1.1)
  exact mem_ball_zero_iff.mpr <| (norm_mul_le ..).trans_lt <|
    (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' (Real.rpow_pos_of_pos h.x₀_pos _)).mp (mem_ball_zero_iff.mp hu.2))

lemma diff_rescale : DifferentiableOn ℂ (rescale s) (base h).domain := by
  have dp : DifferentiableOn ℂ (fun p => powers (s.B p.1) s.x₀) (D ×ˢ Z) :=
    (differentiableOn_const (power 0.01 s.x₀)).prodMk
      (power_diff ((diffB h).sub_const 0.99) (fun _ hp =>
        lt_of_lt_of_le (by norm_num) (small_re (h.re _ hp.1))) s.x₀)
  exact (dp.comp differentiableOn_fst (fun _ h => h.1)).fun_mul differentiableOn_snd

def drift : Drift (base h) m.Input m.E where
  Y p t := s.Y p (clock s.x₀ t)
  A p := (400 : ℂ) • m.diag (s.B p.1) p.2
  L u := (400 : ℂ) • s.L u.1 (rescale s u)
  proj := proj m
  sum := sum m
  diagonal _ _ := diagonal m _ _
  diffL :=
    (h.diffL.comp (differentiableOn_fst.prodMk (diff_rescale h))
      (fun _ hu => ⟨hu.1, rescale_mem h hu⟩)).fun_const_smul (400 : ℂ)
  zeroL p hp := by simp only [rescale, mul_zero, h.zeroL p hp, smul_zero]
  contY :=
    h.contY.comp (continuousOn_fst.prodMk
      ((clock.continuous s.x₀).comp_continuousOn continuousOn_snd))
      (fun _ hu => ⟨hu.1, clock.maps h.x₀_pos hu.2⟩)
  diffY _ ht := h.diffY _ (clock.maps h.x₀_pos ht)
  euler p hp t ht := by
    have e : powers (s.B p.1) (clock s.x₀ t) = rescale s (p, ((base h).w p).P t) :=
      powers_clock h.x₀_pos.le ht.1.le _ _
    simp only [← smul_add, smul_comp]
    apply clock.change_clock h.x₀_pos ht
    simpa only [Stage.coeff, e] using! h.euler p hp _ (clock.maps h.x₀_pos ht)

lemma drift_one (p : Pair) : (drift h).Y p 1 = s.Y p s.x₀ :=
  congrArg (s.Y p) (clock.one _)

lemma slot (p : Pair) : m.look ∘P (drift h).A p = 0 :=
  trace_slot m _ _

lemma unclock {p : Pair} {l}
    (hl : Tendsto (fun t => m.look ∘P (drift h).Y p t) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun x => m.look.comp (s.Y p x)) (𝓝[>] 0) (𝓝 l) :=
  clock.unclock h.x₀_pos hl

public theorem ready : EulerTheory where
  trace {m' s' _ _ p} h' hp hg := by
    have g : ((base h').w p).Good := good hg
    obtain ⟨M, hM⟩ := (drift h').bounded hp g
    refine ⟨⟨M, fun x hx => ?_⟩, _, unclock h' ((drift h').trace hp g (slot h' p))⟩
    obtain ⟨t, ht, rfl⟩ := clock.cover _ hx
    exact hM t ht

open ContinuousLinearMap (fst inl inr)

variable (m) in
def trans : m.G →L[ℂ] m.E := inr .. ∘P inl ..

lemma rest (x : m.E) :
    x - (trans m (m.look x).2 + inl ℂ _ _ (fst ℂ _ _ x)) = (0, 0, x.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1 - (0 + x.1) = 0; rw [zero_add, sub_self]
  · change x.2.1 - (x.2.1 + 0) = 0; rw [add_zero, sub_self]
  · change x.2.2 - (0 + 0) = x.2.2; rw [add_zero, sub_zero]

lemma coupling (u) (hu : u ∈ (base h).domain) (x : m.E) :
    (m.look ((drift h).L u
      (x - (trans m (m.look x).2 + inl ℂ _ _ (fst ℂ _ _ x))))).2 = 0 := by
  rw [rest]
  change (400 : ℂ) • (s.L u.1 (rescale s u) (0, 0, x.2.2)).2.1 = 0
  rw [h.trans _ hu.1 _ (rescale_mem h hu), smul_zero]

end Euler

/-! ## Local continuation charts -/

abbrev Scatter (m : World) := ℝ → ℂ → (m.Input →L[ℂ] m.Out)

variable {m : World}

/-- Local in amplitude, over a fixed frequency disk. -/
structure Chart (A : ℝ) (b : ℝ → ℝ) (W : Scatter m) (R : ℝ) where
  D : Set ℂ
  f : Form m.Input m.Out
  isOpen : IsOpen D
  regular : f.Regular (D ×ˢ ball 0 R)
  fred : ∀ a ∈ Icc 0 A, (a : ℂ) ∈ D → ∀ z ∈ ball 0 R, Fred (m.block (f.A (a, z)))
  clear : ∀ a ∈ Icc 0 A, (a : ℂ) ∈ D → ∀ z ∈ ball 0 R,
    f.δ (a, z) ≠ 0 ↔ (Euler.weights (b a) z).Clear
  agrees : ∀ a ∈ Icc 0 A, (a : ℂ) ∈ D → ∀ z ∈ ball 0 R, 0 ≤ z.re →
    f.δ (a, z) ≠ 0 ∧ f.eval (a, z) = W a z

variable {A R a : ℝ} {b : ℝ → ℝ} {W : Scatter m} {z : ℂ}

open Euler

open ContinuousLinearMap (fst snd inl inr)

lemma block_eq (f : m.Input →L[ℂ] m.Out) :
    m.block f = snd .. ∘P f ∘P inr .. := rfl

theorem chart (h : Schedule A b W) (hR : 0 < R) (ha : a ∈ Icc 0 A) :
    ∃ c : Chart A b W R, (a : ℂ) ∈ c.D := by
  obtain ⟨S, hS⟩ := exists_gt R
  obtain ⟨D, s, haD, g, hs⟩ := h.stage a ha S (hR.trans hS)
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp (g.openD.mem_nhds haD)
  let v : Window (base g) :=
    { O := ball (a : ℂ) r ×ˢ ball 0 R
      K := closedBall (a : ℂ) r ×ˢ closedBall 0 R
      hop := isOpen_ball.prod isOpen_ball
      compact := (isCompact_closedBall ..).prod (isCompact_closedBall ..)
      inside := prod_mono ball_subset_closedBall ball_subset_closedBall
      buffer := prod_mono sub (closedBall_subset_ball hS) }
  obtain ⟨f, hf, clear, tends, fred⟩ :=
    (drift g).continuation v m.look (fun _ _ => slot g _) (fst ..) (inl ..)
      (Euler.trans m) (coupling g)
  have wt {x : ℝ} (hx : x ∈ Icc 0 A) (hd : (x : ℂ) ∈ D) (z) :
      (base g).w (x, z) = weights (b x) z :=
    congrArg (weights · z) (hs.agrees _ hx hd)
  refine ⟨⟨_, f, isOpen_ball, hf, ?_, ?_, ?_⟩, mem_ball_self hr⟩
  · intro x hx hD z hz
    have hp : ((x : ℂ), z) ∈ v.O := ⟨hD, hz⟩
    rw [block_eq]
    apply fred _ hp
    rw [← block_eq, drift_one]
    exact hs.fred x hx (v.sub hp).1 z (v.sub hp).2
  · intro x hx hD z hz
    have hp : ((x : ℂ), z) ∈ v.O := ⟨hD, hz⟩
    rw [clear _ hp, wt hx (v.sub hp).1]
  · intro x hx hD z hz hre
    have hp : ((x : ℂ), z) ∈ v.O := ⟨hD, hz⟩
    have hg : ((base g).w (x, z)).Good := by
      rw [wt hx (v.sub hp).1]
      exact good_right (h.one_le x hx) hre
    exact ⟨(clear _ hp).mpr ((base g).clear (v.sub hp) hg),
      tendsto_nhds_unique (unclock g (tends _ hp hg))
        (hs.tends _ hx (v.sub hp).1 z (v.sub hp).2 hre)⟩

/-! ## Consistency -/

lemma disk_id [CompleteSpace E] {f g : ℂ → E}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hg : DifferentiableOn ℂ g (ball 0 R))
    (e : ∀ z ∈ ball 0 R, 0 ≤ z.re → f z = g z) :
    EqOn f g (ball 0 R) := by
  intro z hz
  obtain ⟨r, hr, hR⟩ := exists_between ((norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hz))
  have h : (r : ℂ) ∈ ball 0 R := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr.le]
    exact hR
  refine (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_ball) (convex_ball ..).isPreconnected h ?_ hz
  have hr' : 0 < (r : ℂ).re := hr
  filter_upwards [isOpen_ball.mem_nhds h,
    Complex.continuous_re.continuousAt.eventually (le_mem_nhds hr')] with z hz hre
  exact e z hz hre

namespace Form

def numerator (f : Form I E) (p : Pair) :=
  f.δ p • f.A p + f.U p ∘P f.V p

lemma Regular.numerator {f : Form I E} {O} (h : f.Regular O) :
    DifferentiableOn ℂ f.numerator O :=
  (h.δ.fun_smul h.A).fun_add (diff_chain h.U h.V)

lemma numerator_eq {f : Form I E} {p} (h : f.δ p ≠ 0) :
    f.numerator p = f.δ p • f.eval p := by
  rw [eval, smul_add, smul_inv_smul₀ h]
  rfl

end Form

lemma fiber_diff {f : Pair → E} {D Z : Set ℂ} {x : ℂ}
    (h : DifferentiableOn ℂ f (D ×ˢ Z)) (hx : x ∈ D) :
    DifferentiableOn ℂ (fun z => f (x, z)) Z :=
  h.comp ((differentiableOn_const x).prodMk differentiableOn_id) (fun _ hz => ⟨hx, hz⟩)

lemma Chart.consistent (c d : Chart A b W R)
    (ha : a ∈ Icc 0 A) (hc : (a : ℂ) ∈ c.D) (hd : (a : ℂ) ∈ d.D)
    (hz : z ∈ ball 0 R) (hn : c.f.δ (a, z) ≠ 0) :
    d.f.δ (a, z) ≠ 0 ∧ c.f.eval (a, z) = d.f.eval (a, z) := by
  have h := (d.clear _ ha hd _ hz).mpr ((c.clear _ ha hc _ hz).mp hn)
  have e : d.f.δ (a, z) • c.f.numerator (a, z) = c.f.δ (a, z) • d.f.numerator (a, z) := by
    refine disk_id ((fiber_diff d.regular.δ hd).fun_smul (fiber_diff c.regular.numerator hc))
      ((fiber_diff c.regular.δ hc).fun_smul (fiber_diff d.regular.numerator hd)) ?_ hz
    intro w hw hre
    obtain ⟨nc, ec⟩ := c.agrees _ ha hc _ hw hre
    obtain ⟨nd, ed⟩ := d.agrees _ ha hd _ hw hre
    rw [Form.numerator_eq nc, Form.numerator_eq nd, ec, ed, smul_comm]
  rw [Form.numerator_eq hn, Form.numerator_eq h, smul_comm] at e
  exact ⟨h, smul_right_injective _ h (smul_right_injective _ hn e)⟩

/-- A global exceptional set in the disk, including all resonances. -/
def Bad (A : ℝ) (b : ℝ → ℝ) (W : Scatter m) (R a : ℝ) (z : ℂ) : Prop :=
  ¬ ∃ c : Chart A b W R,
    (a : ℂ) ∈ c.D ∧ c.f.δ (a, z) ≠ 0 ∧ Surjective (c.f.eval (a, z))

lemma Chart.bad (c : Chart A b W R) (ha : a ∈ Icc 0 A) (hc : (a : ℂ) ∈ c.D)
    (hz : z ∈ ball 0 R) :
    Bad A b W R a z ↔ ¬ (c.f.δ (a, z) ≠ 0 ∧ Surjective (c.f.eval (a, z))) := by
  refine not_congr ⟨?_, fun h => ⟨c, hc, h⟩⟩
  rintro ⟨d, hd, hn, hs⟩
  obtain ⟨hn', e⟩ := d.consistent c ha hd hc hz hn
  exact ⟨hn', e ▸ hs⟩

lemma bad_right (h : Schedule A b W) (ha : a ∈ Icc 0 A)
    (hz : z ∈ ball 0 R) (hre : 0 ≤ z.re) :
    Bad A b W R a z ↔ ¬ Surjective (W a z) := by
  obtain ⟨c, hc⟩ := chart h ((norm_nonneg z).trans_lt (mem_ball_zero_iff.mp hz)) ha
  obtain ⟨hn, e⟩ := c.agrees _ ha hc _ hz hre
  rw [c.bad ha hc hz, and_iff_right hn, e]

/-! ## Fredholm property -/

namespace Toolbox

variable {T : E →L[ℂ] E}

lemma separated {U V : Submodule ℂ E} [FiniteDimensional ℂ U]
    (h : U ≤ V) {x : E} (hx : x ∈ V) (hn : x ∉ U) :
    ∃ v ∈ V, ‖v‖ = 1 ∧ ∀ y ∈ U, 1/2 ≤ ‖v - y‖ := by
  have c : IsClosed (U.comap V.subtype : Set V) :=
    U.closed_of_finiteDimensional.preimage continuous_subtype_val
  obtain ⟨v, -, hv, gap⟩ := riesz_lemma_of_lt_one c ⟨⟨x, hx⟩, hn⟩ (half_lt_self zero_lt_one)
  exact ⟨v, v.property, hv, fun y hy => gap ⟨y, h hy⟩ hy⟩

/-- Finite-dimensional invariant subspace trapping the kernel (also of
every power). Choose such a subspace meeting a maximal set of balls
from a finite cover for the compact image. -/
lemma trap (k : KOp (1 - T)) :
    ∃ U : Submodule ℂ E, FiniteDimensional ℂ U ∧ ∀ x, T x ∈ U ↔ x ∈ U := by
  obtain ⟨K, c, cov⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := (1 - T).toLinearMap) k 1
  obtain ⟨s, -, fs, cover⟩ := c.finite_cover_balls (show (0:ℝ) < 1/2/2 by positivity)
  let S := {U : Submodule ℂ E | FiniteDimensional ℂ U ∧ U ≤ U.comap T.toLinearMap}
  let hits (U : Submodule ℂ E) := {y | y ∈ s ∧ ∃ x ∈ U, x ∈ ball y (1/2/2)}
  have mono : Monotone hits := by
    rintro _ _ e y ⟨hy, x, hx, h⟩
    exact ⟨hy, x, e hx, h⟩
  have fin : (hits '' S).Finite :=
    fs.powerset.subset (by rintro _ ⟨_, _, rfl⟩; exact fun _ h => h.1)
  obtain ⟨U, ⟨fu, hu⟩, max⟩ := fin.exists_maximalFor' hits S ⟨⊥, inferInstance, bot_le⟩
  refine ⟨U, fu, fun x => ⟨fun hx => ?_, fun h => hu h⟩⟩
  by_contra hn
  let V := U ⊔ ℂ ∙ x
  have le : U ≤ V := le_sup_left
  have tv : V ≤ U.comap T.toLinearMap :=
    sup_le hu ((Submodule.span_singleton_le_iff_mem ..).mpr hx)
  have hv : V ∈ S :=
    ⟨Submodule.finiteDimensional_sup .., fun _ h => le (tv h)⟩
  have hxv : x ∈ V :=
    (Submodule.span_singleton_le_iff_mem ..).mp le_sup_right
  obtain ⟨v, vv, norm, gap⟩ := separated le hxv hn
  have tu : T v ∈ U := tv vv
  have vk : v - T v ∈ K :=
    cov ⟨v, mem_closedBall_zero_iff.mpr norm.le, rfl⟩
  obtain ⟨y, ys, vy⟩ := mem_iUnion₂.mp (cover vk)
  obtain ⟨-, z, zu, zy⟩ := max hv (mono le) (show y ∈ hits V from
    ⟨ys, _, V.sub_mem vv (le tu), vy⟩)
  refine (gap _ (U.add_mem tu zu)).not_gt ?_
  rw [← sub_sub, ← dist_eq_norm]
  calc
    _ ≤ dist (v - T v) y + dist z y := dist_triangle_right ..
    _ < _ := add_lt_add (mem_ball.mp vy) (mem_ball.mp zy)
    _ = _ := add_halves _

lemma trapped_inj (k : KOp (1 - T)) (h : Surjective T) : Injective T := by
  obtain ⟨U, fu, hu⟩ := trap k
  let r : U →ₗ[ℂ] U := T.toLinearMap.restrict (fun x => (hu x).mpr)
  have sr : Surjective r := by
    intro y
    obtain ⟨x, e⟩ := h y
    have hx : x ∈ U := (hu x).mp (e.symm ▸ y.property)
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  have ir : Injective r := LinearMap.injective_iff_surjective.mpr sr
  refine (injective_iff_map_eq_zero T).mpr (fun x hx => ?_)
  have xm : x ∈ U := (hu x).mp (hx.symm ▸ U.zero_mem)
  have e : (⟨x, xm⟩ : U) = 0 :=
    (injective_iff_map_eq_zero r).mp ir _ (Subtype.ext hx)
  exact congrArg Subtype.val e

variable [CompleteSpace E]

lemma normalized (k : KOp (1 - T)) : Injective T ↔ Surjective T := by
  refine ⟨fun h => ?_, trapped_inj k⟩
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet
    (T := 1 - T) k one_ne_zero with h₁ | h₁
  · obtain ⟨x, hx⟩ := h₁.exists_hasEigenvector
    have e : x - T x = x := hx.apply_eq_smul.trans (one_smul _ _)
    exact (hx.2 ((injective_iff_map_eq_zero T).mp h _ (sub_eq_self.mp e))).elim
  · rw [spectrum.mem_resolventSet_iff, map_one, sub_sub_cancel,
      ContinuousLinearMap.isUnit_iff_bijective] at h₁
    exact h₁.2

lemma tweak_normalized (k : KOp (1 - T)) :
    ∃ (U : Submodule ℂ E) (_ : FiniteDimensional ℂ U)
      (M : U →L[ℂ] E) (P : E →L[ℂ] U), Surjective P ∧ Bijective (T + M ∘P P) := by
  obtain ⟨U, fu, hu⟩ := trap k
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional U
  let M := (1 - T) ∘P U.subtypeL
  have compact : KOp (1 - (T + M ∘P P)) := by
    rw [← sub_sub]
    exact k.sub ((KOp.of_target P).left _)
  have inj : Injective (⇑(T + M ∘P P)) := by
    refine (injective_iff_map_eq_zero _).mpr (fun x e => ?_)
    change T x + (P x - T (P x) : E) = 0 at e
    have hx : x ∈ U := by
      rw [← hu, eq_neg_of_add_eq_zero_left e]
      exact U.neg_mem (U.sub_mem (P x).property ((hu _).mpr (P x).property))
    have px : (P x : E) = x := congrArg Subtype.val (hP ⟨x, hx⟩)
    simpa only [px, add_sub_cancel] using e
  exact ⟨U, fu, M, P, fun y => ⟨_, hP y⟩, inj, (normalized compact).mp inj⟩

lemma invertible [CompleteSpace G] {f : E →L[ℂ] G} (h : Bijective f) :
    f.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2), rfl⟩

lemma factor (h : Fred T) :
    ∃ B S : E →L[ℂ] E, Bijective B ∧ KOp (1 - S) ∧ T = B ∘P S := by
  obtain ⟨B, hb, k⟩ := h
  obtain ⟨e, rfl⟩ := invertible hb
  refine ⟨_, e.symm ∘P T, hb, ?_, ?_⟩
  · have eq : (1 : E →L[ℂ] E) = e.symm.toContinuousLinearMap ∘P e :=
      ContinuousLinearMap.ext (fun x => (e.symm_apply_apply x).symm)
    rw [eq, ← comp_sub, ← neg_sub]
    apply KOp.left
    exact IsCompactOperator.neg k
  · exact ContinuousLinearMap.ext (fun x => (e.apply_symm_apply (T x)).symm)

lemma alternative (h : Fred T) : Injective T ↔ Surjective T := by
  obtain ⟨B, S, hb, k, rfl⟩ := factor h
  change Injective (B ∘ S) ↔ Surjective (B ∘ S)
  constructor
  · intro hi
    exact hb.2.comp ((normalized k).mp hi.of_comp)
  · intro hs
    refine hb.1.comp ((normalized k).mpr (fun x => ?_))
    obtain ⟨y, hy⟩ := hs (B x)
    exact ⟨y, hb.1 hy⟩

lemma tweak (h : Fred T) :
    ∃ (U : Submodule ℂ E) (_ : FiniteDimensional ℂ U)
      (M : U →L[ℂ] E) (P : E →L[ℂ] U), Surjective P ∧ Bijective (T + M ∘P P) := by
  obtain ⟨B, S, hb, k, rfl⟩ := factor h
  obtain ⟨U, fu, M, P, hp, bij⟩ := tweak_normalized k
  refine ⟨U, fu, B ∘P M, P, hp, ?_⟩
  rw [comp_assoc, ← comp_add]
  exact hb.comp bij

end Toolbox

/-! ## Local tests -/

/-- `ok` holds at points where some scalar test is nonzero. -/
def Detects (s : Set X) (ok : X → Prop) : Prop :=
  ∀ x ∈ s, ok x →
    ∃ f : X → ℂ, DifferentiableOn ℂ f s ∧ f x ≠ 0 ∧ ∀ y ∈ s, f y ≠ 0 → ok y

variable {s : Set X} {x : X}

lemma diff_det [FiniteDimensional ℂ E] {F : X → E →ₗ[ℂ] E}
    (h : ∀ v, DifferentiableOn ℂ (fun x => F x v) s) :
    DifferentiableOn ℂ (fun x => LinearMap.det (F x)) s := by
  let b := Module.finBasis ℂ E
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  refine DifferentiableOn.fun_sum (fun σ _ => DifferentiableOn.const_mul ?_ _)
  exact prod_diff _ fun i =>
    (b.coord (σ i)).toContinuousLinearMap.differentiable.comp_differentiableOn (h (b i))

lemma detects_finite {V : Type} [AddCommMonoid V] [Module ℂ V] [FiniteDimensional ℂ E]
    (F : X → V →ₗ[ℂ] E) (h : ∀ v, DifferentiableOn ℂ (fun x => F x v) s) :
    Detects s (fun x => Surjective (F x)) := by
  intro x _ hx
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (F x) LinearMap.id hx
  refine ⟨fun y => LinearMap.det (F y ∘ₗ g), diff_det (fun v => h (g v)), ?_, ?_⟩
  · beta_reduce
    rw [hg, LinearMap.det_id]; exact one_ne_zero
  · intro y _ hy z
    obtain ⟨u, hu⟩ := ((F y ∘ₗ g).equivOfDetNeZero hy).surjective z
    exact ⟨g u, hu⟩

lemma neighborhood_inverse [CompleteSpace E] [CompleteSpace G] {F : X → E →L[ℂ] G}
    (hs : IsOpen s) (d : DifferentiableOn ℂ F s) (hx : x ∈ s) (h : Bijective (F x)) :
    ∃ t ⊆ s, IsOpen t ∧ x ∈ t ∧
      DifferentiableOn ℂ (fun y => (F y).inverse) t ∧
      ∀ y ∈ t, (F y).IsInvertible := by
  let t := s ∩ F ⁻¹' {f | f.IsInvertible}
  have sub : t ⊆ s := inter_subset_left
  refine ⟨t, sub, d.continuousOn.isOpen_inter_preimage hs ContinuousLinearEquiv.isOpen,
    ⟨hx, Toolbox.invertible h⟩, ?_, fun _ hy => hy.2⟩
  intro y hy
  have hi : (F y).IsInvertible := hy.2
  exact ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt
    one_ne_zero).comp_differentiableWithinAt y (d.mono sub y hy)

lemma Detects.congr {P Q : X → Prop} (h : Detects s P) (e : ∀ x ∈ s, Q x ↔ P x) :
    Detects s Q := by
  intro x hx hq
  obtain ⟨f, d, n, r⟩ := h x hx ((e x hx).mp hq)
  exact ⟨f, d, n, fun y hy ny => (e y hy).mpr (r y hy ny)⟩

lemma Detects.and_nonzero {P : X → Prop} (h : Detects s P) {δ : X → ℂ}
    (d : DifferentiableOn ℂ δ s) : Detects s (fun x => δ x ≠ 0 ∧ P x) := by
  rintro x hx ⟨nz, p⟩
  obtain ⟨f, df, n, r⟩ := h x hx p
  exact ⟨_, d.fun_mul df, mul_ne_zero nz n, fun y hy ny =>
    (mul_ne_zero_iff.mp ny).imp_right (r y hy)⟩

lemma surjective_test {V : Type} [AddCommMonoid V] [Module ℂ V]
    (f : V →ₗ[ℂ] E) (N : E →L[ℂ] G)
    (hn : Surjective N) (h : ∀ y, N y = 0 → ∃ v, f v = y) :
    Surjective f ↔ Surjective (N.toLinearMap ∘ₗ f) := by
  refine ⟨fun hf => hn.comp hf, fun hf y => ?_⟩
  obtain ⟨v, hv : N (f _) = _⟩ := hf (N y)
  obtain ⟨w, hw⟩ := h (y - f v) (by rw [map_sub, hv, sub_self])
  exact ⟨w + v, by rw [map_add, hw, sub_add_cancel]⟩

/-- Finite test using an auxiliary invertible operator `B`. If the range of
our family contains the `B`-image of a fixed finite-codimension subspace,
then we are reduced to testing onto a finite-dimensional target. -/
lemma detects_via {V : Type} [AddCommMonoid V] [Module ℂ V] [CompleteSpace E]
    [CompleteSpace I] [FiniteDimensional ℂ G]
    (hs : IsOpen s) (hx : x ∈ s) (e : X → V →ₗ[ℂ] E)
    (d : ∀ v, DifferentiableOn ℂ (fun y => e y v) s)
    {B : X → I →L[ℂ] E} (dB : DifferentiableOn ℂ B s)
    (bij : Bijective (B x)) (P : I →L[ℂ] G) (hp : Surjective P)
    (le : ∀ y ∈ s, ∀ a, P a = 0 → ∃ v, e y v = B y a) :
    ∃ t ⊆ s, IsOpen t ∧ x ∈ t ∧ Detects t (fun y => Surjective (e y)) := by
  obtain ⟨t, sub, ht, xt, di, hi⟩ := neighborhood_inverse hs dB hx bij
  let N y := P ∘P (B y).inverse
  have dN : DifferentiableOn ℂ N t := diff_chain (differentiableOn_const _) di
  refine ⟨_, sub, ht, xt, (detects_finite (fun y => (N y).toLinearMap ∘ₗ e y)
    (fun v => dN.clm_apply ((d v).mono sub))).congr ?_⟩
  intro y hy
  apply surjective_test
  · have sur : Surjective (B y).inverse :=
      fun a => ⟨_, (hi y hy).inverse_apply_eq.mpr rfl⟩
    exact hp.comp sur
  · intro w hw
    have eq : w = B y ((B y).inverse w) := (hi y hy).inverse_apply_eq.mp rfl
    exact eq.symm ▸ le y (sub hy) _ hw

lemma detects_local [CompleteSpace E] {B : X → I →L[ℂ] E}
    (hs : IsOpen s) (d : DifferentiableOn ℂ B s) (hx : x ∈ s)
    (j : E →L[ℂ] I) (h : Fred (B x ∘P j)) :
    ∃ t ⊆ s, IsOpen t ∧ x ∈ t ∧ Detects t (fun y => Surjective (B y)) := by
  obtain ⟨U, fu, M, P, hp, bij⟩ := Toolbox.tweak h
  refine detects_via hs hx (fun y => (B y).toLinearMap)
    (fun v => d.clm_apply (differentiableOn_const v))
    ((diff_chain d (differentiableOn_const j)).fun_add (differentiableOn_const (M ∘P P)))
    bij P hp ?_
  intro y _ a ha
  refine ⟨j a, ?_⟩
  change B y (j a) = B y (j a) + M (P a)
  rw [ha, map_zero, add_zero]

/-! ## Finite blocks -/

lemma split_id :
    ContinuousLinearMap.id ℂ (G × E) =
      inl ℂ G E ∘P fst ℂ G E + inr ℂ G E ∘P snd ℂ G E := by
  refine ContinuousLinearMap.ext (fun x => Prod.ext ?_ ?_)
  · exact (add_zero x.1).symm
  · exact (zero_add x.2).symm

lemma compact_source [FiniteDimensional ℂ G] (f : G × E →L[ℂ] I)
    (h : KOp (f ∘P inr ..)) : KOp f := by
  change KOp (f ∘P .id _ _)
  rw [split_id, comp_add, ← comp_assoc, ← comp_assoc f (inr ..)]
  exact ((KOp.of_target _).left _).add (h.right _)

lemma compact_target [FiniteDimensional ℂ G] (f : I →L[ℂ] G × E)
    (h : KOp (snd .. ∘P f)) : KOp f := by
  change KOp (.id _ _ ∘P f)
  rw [split_id, add_comp, comp_assoc, comp_assoc]
  exact ((KOp.of_target _).left _).add (h.left _)

lemma fred_pad [FiniteDimensional ℂ G] (T : G × E →L[ℂ] G × E)
    (h : Fred (snd .. ∘P T ∘P inr ..)) : Fred T := by
  obtain ⟨B, hb, k⟩ := h
  let C := (ContinuousLinearMap.id ℂ G).prodMap B
  refine ⟨C, Function.bijective_id.prodMap hb, ?_⟩
  refine compact_source _ (compact_target _ ?_)
  rw [sub_comp, comp_sub]
  exact k

lemma fred_square {T : m.Input →L[ℂ] m.Out} (h : Fred (m.block T)) :
    Fred (T ∘P m.square) :=
  fred_pad _ h

namespace Form

variable (f : Form I E) {p : Pair}

lemma compact (p : Pair) : KOp (f.eval p - f.A p) := by
  rw [eval, add_sub_cancel_left, ← smul_comp]
  exact (KOp.of_target _).left _

-- Lift to a holomorphic matrix family; surjectivity is equivalent off resonance.

def lift (p : Pair) : f.S × I →L[ℂ] f.S × E :=
  inl ℂ f.S E ∘P (f.V p ∘P snd ℂ f.S I - f.δ p • fst ℂ f.S I) +
    inr ℂ f.S E ∘P (f.A p ∘P snd ℂ f.S I + f.U p ∘P fst ℂ f.S I)

lemma lift_apply (u : f.S × I) :
    f.lift p u = (f.V p u.2 - f.δ p • u.1, f.A p u.2 + f.U p u.1) :=
  Prod.ext (add_zero _) (zero_add _)

lemma Regular.lift {f : Form I E} {s} (h : f.Regular s) :
    DifferentiableOn ℂ f.lift s :=
  (diff_chain (differentiableOn_const _) ((diff_chain h.V (differentiableOn_const _)).fun_sub
      (h.δ.fun_smul (differentiableOn_const _)))).fun_add
    (diff_chain (differentiableOn_const _) ((diff_chain h.A (differentiableOn_const _)).fun_add
      (diff_chain h.U (differentiableOn_const _))))

lemma fred_lift (j : E →L[ℂ] I) (h : Fred (f.A p ∘P j)) :
    Fred (f.lift p ∘P (inr .. ∘P j ∘P snd ..)) := by
  apply fred_pad
  refine (congrArg Fred ?_).mpr h
  refine ContinuousLinearMap.ext (fun x => ?_)
  change (f.lift p (0, j x)).2 = f.A p (j x)
  simp only [lift_apply, map_zero, add_zero]

lemma eval_apply (x : I) :
    f.eval p x = f.A p x + (f.δ p)⁻¹ • f.U p (f.V p x) := rfl

lemma lift_surj (h : f.δ p ≠ 0) : Surjective (f.lift p) ↔ Surjective (f.eval p) := by
  constructor
  · intro hs y
    obtain ⟨⟨u, x⟩, e⟩ := hs (0, y)
    obtain ⟨e₁, e₂⟩ := (Prod.mk.injEq ..).mp ((lift_apply f (u, x)).symm.trans e)
    refine ⟨x, ?_⟩
    rw [eval_apply, sub_eq_zero.mp e₁, map_smul, inv_smul_smul₀ h]
    exact e₂
  · rintro hs ⟨v, y⟩
    obtain ⟨x, e⟩ := hs (y + (f.δ p)⁻¹ • f.U p v)
    refine ⟨((f.δ p)⁻¹ • (f.V p x - v), x), ?_⟩
    simp only [lift_apply]
    rw [smul_inv_smul₀ h, sub_sub_cancel, map_smul, map_sub, smul_sub, ← add_sub_assoc,
      ← eval_apply, e, add_sub_cancel_right]

lemma Regular.detects [CompleteSpace E] {f : Form I E} {s} (h : f.Regular s)
    (hs : IsOpen s) (hp : p ∈ s) (j : E →L[ℂ] I) (hf : Fred (f.A p ∘P j)) :
    ∃ t ⊆ s, IsOpen t ∧ p ∈ t ∧
      Detects t (fun q => f.δ q ≠ 0 ∧ Surjective (f.eval q)) := by
  obtain ⟨t, sub, ht, pt, d⟩ := detects_local hs h.lift hp _ (f.fred_lift j hf)
  refine ⟨_, sub, ht, pt, (d.and_nonzero (h.δ.mono sub)).congr (fun q _ => ?_)⟩
  exact and_congr_right (fun hn => (f.lift_surj hn).symm)

end Form

lemma block_eval {f : Form m.Input m.Out} {p : Pair}
    (h : Fred (m.block (f.A p))) :
    Fred (m.block (f.eval p)) := by
  apply fred_shift h
  rw [block_eq, block_eq, ← comp_sub, ← sub_comp]
  exact ((f.compact p).right _).left _

theorem alternative (h : Schedule A b W) (ha : a ∈ Icc 0 A) (hre : 0 ≤ z.re) :
    (Injective ((W a z).comp m.square) ↔ Surjective ((W a z).comp m.square)) ∧
      (Injective (m.block (W a z)) ↔ Surjective (m.block (W a z))) := by
  obtain ⟨R, hr⟩ := exists_gt ‖z‖
  obtain ⟨c, hc⟩ := chart h ((norm_nonneg z).trans_lt hr) ha
  have hz := mem_ball_zero_iff.mpr hr
  rw [← (c.agrees _ ha hc _ hz hre).2]
  have hf := block_eval (c.fred _ ha hc _ hz)
  exact ⟨Toolbox.alternative (fred_square hf), Toolbox.alternative hf⟩

/-! ## The exceptional set as local common zeros -/

/-- On an open neighborhood `O` in `ℂ × ℂ`, we consider holomorphic tests
vanishing at the exceptional points (over real amplitudes in range). -/
structure Test (A : ℝ) (Z : ℝ → ℂ → Prop) (O : Set Pair) (f : Pair → ℂ) : Prop where
  diff : DifferentiableOn ℂ f O
  vanishes : ∀ a ∈ Icc 0 A, ∀ z, ((a : ℂ), z) ∈ O → Z a z → f (a, z) = 0

/-- `Z` is cut out (over real amplitudes in range) by common zeros of such tests. -/
def Cut (A : ℝ) (Z : ℝ → ℂ → Prop) (O : Set Pair) : Prop :=
  ∀ a ∈ Icc 0 A, ∀ z, ((a : ℂ), z) ∈ O → ¬ Z a z →
    ∃ f, Test A Z O f ∧ f (a, z) ≠ 0

def LocalZeros (A R : ℝ) (Z : ℝ → ℂ → Prop) : Prop :=
  ∀ a ∈ Icc 0 A, ∀ z ∈ ball 0 R,
    ∃ O, IsOpen O ∧ ((a : ℂ), z) ∈ O ∧ Cut A Z O

theorem localZeros (h : Schedule A b W) (hR : 0 < R) :
    LocalZeros A R (Bad A b W R) := by
  intro a ha z hz
  obtain ⟨c, hc⟩ := chart h hR ha
  obtain ⟨t, sub, ht, pt, d⟩ := c.regular.detects (c.isOpen.prod isOpen_ball)
    ⟨hc, hz⟩ m.square (fred_square (c.fred _ ha hc _ hz))
  refine ⟨_, ht, pt, ?_⟩
  intro x hx w hp good
  rw [c.bad hx (sub hp).1 (sub hp).2, not_not] at good
  obtain ⟨f, df, nz, test⟩ := d _ hp good
  refine ⟨f, ⟨df, ?_⟩, nz⟩
  intro y hy u hq bad
  exact not_ne_iff.mp fun hn =>
    (c.bad hy (sub hq).1 (sub hq).2).mp bad (test _ hq hn)

end Bridge

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-! ## Local reduction of an ideal membership problem -/

/-- Injective, finite codimension. -/
def Filled (f : X →L[ℂ] X) : Prop :=
  ∃ (U : Space) (_ : FiniteDimensional ℂ U) (g : U →L[ℂ] X), Bijective (f.coprod g)

namespace Filled

variable {f g : X →L[ℂ] X}

lemma of_bijective (h : Bijective f) : Filled f := by
  refine ⟨.of PUnit, inferInstance, 0, ?_⟩
  refine (congrArg Bijective ?_).mpr (h.comp (Equiv.prodPUnit X).bijective)
  funext x; exact add_zero (f x.1)

lemma comp (hf : Filled f) (hg : Filled g) : Filled (f ∘P g) := by
  obtain ⟨U, fu, a, ha⟩ := hf
  obtain ⟨V, fv, b, hb⟩ := hg
  refine ⟨.of (V × U), inferInstance, (f ∘P b).coprod a, ?_⟩
  apply (Function.Bijective.of_comp_iff _ (Equiv.prodAssoc X V U).bijective).mp
  refine (congrArg Bijective ?_).mpr (ha.comp (hb.prodMap Function.bijective_id))
  funext ⟨⟨x, v⟩, u⟩
  change f (g x) + (f (b v) + a u) = f (g x + b v) + a u
  rw [map_add, add_assoc]

end Filled

lemma zeros {s : Set ℂ} {x : ℂ} {r : ℝ} (hr : 0 < r) (h : ball x r ⊆ s)
    {f : ℂ → ℂ} (d : DifferentiableOn ℂ f s) (acc : ∃ᶠ y in 𝓝[≠] x, f y = 0) :
    EqOn f 0 (ball x r) :=
  ((d.mono h).analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball ..).isPreconnected (mem_ball_self hr) acc

lemma Detects.spread {s : Set ℂ} {x : ℂ} {P : ℂ → Prop} (h : Detects s P)
    (hs : s ∈ 𝓝 x) (acc : ∃ᶠ y in 𝓝[≠] x, ¬ P y) :
    ∀ᶠ y in 𝓝 x, ¬ P y := by
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [ball_mem_nhds x hr] with y hy py
  obtain ⟨f, d, nz, test⟩ := h y (sub hy) py
  refine nz (zeros hr sub d ?_ hy)
  refine (acc.and_eventually (eventually_mem_set.mpr (nhdsWithin_le_nhds hs))).mono ?_
  rintro z ⟨p, hz⟩
  exact not_ne_iff.mp fun n => p (test z hz n)

open ContinuousLinearMap (fst snd)

/-- Spread non-surjectivity across a neighborhood from an accumulation
in one complex parameter. Use the same finite test as before.
Here to get the invertible operator it's enough that a holomorphic part
of our range is "filled" at a point. -/
lemma Filled.spread [CompleteSpace X] {s : Set ℂ} {x : ℂ}
    {V : Type} [AddCommMonoid V] [Module ℂ V]
    (hs : IsOpen s) (hx : x ∈ s) (e : ℂ → V →ₗ[ℂ] X)
    (d : ∀ v, DifferentiableOn ℂ (fun y => e y v) s)
    {f : ℂ → X →L[ℂ] X} (df : DifferentiableOn ℂ f s) (h : Filled (f x))
    (le : ∀ y ∈ s, ∀ a, ∃ v, e y v = f y a)
    (acc : ∃ᶠ y in 𝓝[≠] x, ¬ Surjective (e y)) :
    ∀ᶠ y in 𝓝 x, ¬ Surjective (e y) := by
  obtain ⟨U, fu, b, hb⟩ := h
  let B y := (f y).coprod b
  have dB : DifferentiableOn ℂ B s :=
    (diff_chain df (differentiableOn_const (fst ℂ X U))).fun_add
      (differentiableOn_const (b ∘P snd ℂ X U))
  have le' : ∀ y ∈ s, ∀ a : X × U, a.2 = 0 → ∃ v, e y v = B y a := by
    intro y hy a h
    have eq : B y a = f y a.1 := by
      change f y a.1 + b a.2 = _
      rw [h, map_zero, add_zero]
    rw [eq]
    exact le y hy _
  obtain ⟨t, -, ht, xt, tests⟩ := detects_via hs hx e d dB hb (snd ℂ X U)
    (fun u => ⟨(0, u), rfl⟩) le'
  exact tests.spread (ht.mem_nhds xt) acc

section Algebra

variable {Y : Type} [NormedCommRing Y] [NormedAlgebra ℂ Y]
  {ι : Type}

def Common (v : ι → Y) : Prop :=
  ∃ φ : Y →ₐ[ℂ] ℂ, ∀ i, φ (v i) = 0

def multiplier : Y →L[ℂ] Y →L[ℂ] Y := ContinuousLinearMap.mul ℂ Y

lemma Filled.pow_mul {a b : Y} (ha : Filled (multiplier a)) (hb : IsUnit b) (n : ℕ) :
    Filled (multiplier (a^n * b)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    obtain ⟨u, rfl⟩ := hb
    exact .of_bijective u.mulLeft.bijective
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    refine (congrArg Filled ?_).mpr (ha.comp ih)
    exact ContinuousLinearMap.ext (fun x => mul_assoc a _ x)

lemma Filled.simple {a : Y} (φ : Y →ₐ[ℂ] ℂ) (h : φ a = 0)
    (inj : ∀ x, a * x = 0 → x = 0)
    (div : ∀ x, ∃ y, a * y = x - algebraMap ℂ Y (φ x)) : Filled (multiplier a) := by
  refine ⟨.of ℂ, inferInstance, (Algebra.linearMap ℂ Y).toContinuousLinearMap,
    (injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · rintro ⟨x, z⟩ (e : a * x + algebraMap ℂ Y z = 0)
    have hz := congrArg φ e
    rw [map_add, map_mul, φ.commutes, h, zero_mul, zero_add, map_zero] at hz
    have hz' : z = 0 := hz
    rw [hz', map_zero, add_zero] at e
    exact Prod.ext (inj x e) hz'
  · intro x
    obtain ⟨y, hy⟩ := div x
    exact ⟨(y, φ x), eq_sub_iff_add_eq.mp hy⟩

variable [CompleteSpace Y]

lemma common_iff (v : ι → Y) : Common v ↔ ¬ Surjective (Finsupp.linearCombination Y v) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
  change Common v ↔ Ideal.span (range v) ≠ ⊤
  constructor
  · rintro ⟨φ, h⟩
    apply ne_top_of_le_ne_top (RingHom.ker_ne_top φ)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  · intro h
    obtain ⟨M, hm, le⟩ := Ideal.exists_le_maximal _ h
    refine ⟨WeakDual.CharacterSpace.equivAlgHom M.toCharacterSpace, fun i => ?_⟩
    exact M.toCharacterSpace_apply_eq_zero_of_mem (Ideal.span_le.mp le (mem_range_self i))

/-- A local projection lemma in a holomorphic parameter. If at the center
one of our algebra elements has a finite-dimensional complement to its
multiplication map, the existence of a common vanishing character behaves
like a zero-set constraint on the parameter. -/
lemma Common.spread {s : Set ℂ} (hs : IsOpen s) {x : ℂ} (hx : x ∈ s)
    {v : ℂ → ι → Y} (d : ∀ j, DifferentiableOn ℂ (v · j) s)
    {i : ι} (h : Filled (multiplier (v x i)))
    (acc : ∃ᶠ y in 𝓝[≠] x, Common (v y)) :
    ∀ᶠ y in 𝓝 x, Common (v y) := by
  simp only [common_iff] at acc ⊢
  refine Filled.spread hs hx
    (fun y => (Finsupp.linearCombination Y (v y)).restrictScalars ℂ)
    ?_ (multiplier.differentiable.comp_differentiableOn (d i)) h ?_ acc
  · intro l
    simp only [LinearMap.restrictScalars_apply, Finsupp.linearCombination_apply, Finsupp.sum,
      smul_eq_mul]
    exact DifferentiableOn.fun_sum (fun j _ => (d j).const_mul _)
  · intro y _ a
    exact ⟨_, (Finsupp.linearCombination_single Y (v := v y) a i).trans (mul_comm a _)⟩

end Algebra

/-! ## The disk algebra

Here a disk has an open interior `U` and a closed version `K`. We realize
the algebra as a closed subalgebra of continuous functions on `K`.
For convenience in the proofs we give values outside, clamping to
the center; criteria for equality, norms etc. use only values on `K`.
`ev` means evaluation of an element of this algebra; `lift` restricts
a function of a complex variable to this disk.

We show that multiplication by the centered coordinate has a
one-dimensional complement. Also, for functions coming from a larger
disk, we check that characters act by evaluation. Both use division
by a linear factor. -/

structure Disk where
  c : ℂ
  r : ℝ
  pos : 0 < r

namespace Disk

variable (D : Disk)

abbrev K := closedBall D.c D.r
abbrev U := ball D.c D.r

lemma center : D.c ∈ D.U := mem_ball_self D.pos

lemma sub : D.U ⊆ D.K := ball_subset_closedBall

open Classical in
noncomputable def clamp (z : ℂ) : D.K :=
  if h : z ∈ D.K then ⟨z, h⟩ else ⟨D.c, D.sub D.center⟩

lemma clamp_eq {z} (hz : z ∈ D.K) : D.clamp z = ⟨z, hz⟩ := dite_eq_left hz

noncomputable def S : Subalgebra ℂ C(D.K, ℂ) where
  carrier := {u | DifferentiableOn ℂ (fun z => u (D.clamp z)) D.U}
  mul_mem' hu hv := DifferentiableOn.fun_mul hu hv
  add_mem' hu hv := DifferentiableOn.fun_add hu hv
  algebraMap_mem' w := differentiableOn_const w

lemma closed : IsClosed (D.S : Set C(D.K, ℂ)) := by
  apply isClosed_iff_forall_filter.mpr
  intro u l hl h t
  refine Holo.of_tendstoLocallyUniformlyOn (l := l) (g := fun (v : C(D.K, ℂ)) z => v (D.clamp z))
    isOpen_ball (le_principal_iff.mp h) ?_
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [t (ball_mem_nhds u hε)] with v hv z _
  rw [dist_comm]
  exact (ContinuousMap.dist_apply_le_dist _).trans_lt hv

-- Alias keeps instance search cheap.

def A := ↥D.S

noncomputable instance : NormedCommRing D.A :=
  (inferInstance : NormedCommRing D.S)
noncomputable instance : NormedAlgebra ℂ D.A :=
  (inferInstance : NormedAlgebra ℂ D.S)
instance : CompleteSpace D.A := D.closed.completeSpace_coe

noncomputable def ev (z : ℂ) : D.A →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ (D.clamp z)).comp D.S.val

lemma norm_ev (z) (u : D.A) : ‖D.ev z u‖ ≤ ‖u‖ :=
  ContinuousMap.norm_coe_le_norm u.1 (D.clamp z)

lemma val_eq (u : D.A) (z : D.K) : u.1 z = D.ev z u := by
  change _ = u.1 (D.clamp z)
  rw [D.clamp_eq z.property]

lemma norm_le (u : D.A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z ∈ D.K, ‖D.ev z u‖ ≤ C) : ‖u‖ ≤ C := by
  refine (u.1.norm_le hC).mpr (fun z => ?_)
  rw [D.val_eq]
  exact h z z.property

lemma ext {u v : D.A} (h : ∀ z ∈ D.K, D.ev z u = D.ev z v) : u = v := by
  refine Subtype.ext (ContinuousMap.ext (fun z => ?_))
  rw [D.val_eq, D.val_eq]; exact h z z.property

lemma regular (u : D.A) : DiffContOnCl ℂ (fun z => D.ev z u) D.U := by
  refine DiffContOnCl.mk_ball u.2 ?_
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  exact u.1.continuous.congr (D.val_eq u)

open Classical in
noncomputable def lift (f : ℂ → ℂ) : D.A :=
  if h : DiffContOnCl ℂ f D.U then
    ⟨⟨D.K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp h.continuousOn_ball⟩,
      h.differentiableOn.congr (by
        intro z hz
        change f (D.clamp z) = _
        rw [D.clamp_eq (D.sub hz)])⟩
  else 0

lemma ev_lift {f} (h : DiffContOnCl ℂ f D.U)
    {z} (hz : z ∈ D.K) : D.ev z (D.lift f) = f z := by
  erw [lift, dite_eq_left h]
  change f (D.clamp z) = _
  rw [D.clamp_eq hz]

lemma unit {u : D.A} (h : ∀ z ∈ D.K, D.ev z u ≠ 0) : IsUnit u := by
  have d := (D.regular u).inv (fun z hz => h z (closure_ball_subset_closedBall hz))
  refine isUnit_iff_exists_inv.mpr ⟨D.lift ((fun z => D.ev z u)⁻¹), D.ext (fun z hz => ?_)⟩
  rw [map_mul, map_one, D.ev_lift d hz]
  exact mul_inv_cancel₀ (h z hz)

def coord : D.A := D.lift id

def factor (w : ℂ) := D.coord - algebraMap ℂ D.A w

lemma ev_factor (w : ℂ) {z} (hz : z ∈ D.K) :
    D.ev z (D.factor w) = z - w := by
  rw [factor, coord, map_sub, (D.ev z).commutes, D.ev_lift differentiable_id.diffContOnCl hz]
  rfl

lemma factor_zero (φ : D.A →ₐ[ℂ] ℂ) : φ (D.factor (φ D.coord)) = 0 := by
  rw [factor, map_sub, φ.commutes]; exact sub_self _

lemma inside (φ : D.A →ₐ[ℂ] ℂ) : φ D.coord ∈ D.K := by
  by_contra h
  have u : IsUnit (D.factor (φ D.coord)) := by
    refine D.unit (fun z hz => ?_)
    rw [D.ev_factor _ hz]
    exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz h)
  exact (u.map φ).ne_zero (D.factor_zero φ)

lemma divide {u : D.A} {f} (e : EqOn (fun z => D.ev z u) f D.K)
    {w} (d : DiffContOnCl ℂ (dslope f w) D.U) :
    ∃ v, D.factor w * v = u - algebraMap ℂ D.A (f w) := by
  refine ⟨D.lift (dslope f w), D.ext (fun z hz => ?_)⟩
  rw [map_mul, D.ev_factor _ hz, D.ev_lift d hz, map_sub, (D.ev z).commutes,
    show D.ev z u = f z from e hz]
  exact sub_smul_dslope f w z

lemma filled_factor : Filled (multiplier (D.factor D.c)) := by
  have nh : D.U ∈ 𝓝 D.c := ball_mem_nhds _ D.pos
  refine .simple (D.ev D.c) ((D.ev_factor _ (D.sub D.center)).trans (sub_self _)) ?_ ?_
  · intro u h
    have hzero : ∀ z ∈ D.K, z ≠ D.c → D.ev z u = 0 := by
      intro z hz ne
      have e := congrArg (D.ev z) h
      rw [map_mul, D.ev_factor _ hz, map_zero] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
    refine D.ext (fun z hz => ?_)
    rw [map_zero]
    rcases eq_or_ne z D.c with rfl | ne
    · refine tendsto_nhds_unique_of_frequently_eq
        (((D.regular u).differentiableAt' nh).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := {D.c}ᶜ))) tendsto_const_nhds ?_
      apply Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds nh, self_mem_nhdsWithin] with z hz ne
      exact hzero z (D.sub hz) ne
    · exact hzero z hz ne
  · intro u
    refine D.divide (f := fun z => D.ev z u) (fun _ _ => rfl) ?_
    have h := D.regular u
    exact ⟨(Complex.differentiableOn_dslope nh).mpr h.differentiableOn,
      (continuousOn_dslope (mem_of_superset nh subset_closure)).mpr
        ⟨h.continuousOn, h.differentiableAt' nh⟩⟩

lemma eval (φ : D.A →ₐ[ℂ] ℂ) {T : Set ℂ} (ht : IsOpen T) (sub : D.K ⊆ T)
    {f} (h : DifferentiableOn ℂ f T) :
    φ (D.lift f) = f (φ D.coord) := by
  have d := (Complex.differentiableOn_dslope (ht.mem_nhds (sub (D.inside φ)))).mpr h
  obtain ⟨v, hv⟩ := D.divide (fun _ hz => D.ev_lift (h.diffContOnCl_ball sub) hz)
    (d.diffContOnCl_ball sub)
  have e := congrArg φ hv
  rw [map_mul, D.factor_zero, zero_mul, map_sub, φ.commutes] at e
  exact sub_eq_zero.mp e.symm

lemma filled {f g : ℂ → ℂ} (df : DiffContOnCl ℂ f D.U) (dg : DiffContOnCl ℂ g D.U)
    (nz : ∀ z ∈ D.K, g z ≠ 0) (n : ℕ) (e : ∀ z ∈ D.K, f z = (z - D.c)^n * g z) :
    Filled (multiplier (D.lift f)) := by
  have eq : D.lift f = D.factor D.c ^ n * D.lift g := by
    refine D.ext (fun z hz => ?_)
    rw [map_mul, map_pow, D.ev_factor _ hz, D.ev_lift df hz, D.ev_lift dg hz]
    exact e z hz
  rw [eq]
  refine D.filled_factor.pow_mul (D.unit (fun z hz => ?_)) n
  rw [D.ev_lift dg hz]
  exact nz z hz

variable {S T : Set ℂ} {x : ℂ}

lemma fiber {f : Pair → ℂ} (d : DifferentiableOn ℂ f (S ×ˢ T)) (hx : x ∈ S) :
    DifferentiableOn ℂ (fun z => f (x, z)) T :=
  d.comp ((differentiableOn_const x).prodMk differentiableOn_id) (fun _ hz => ⟨hx, hz⟩)

lemma diff (hs : IsOpen S) (sub : D.K ⊆ T)
    {f : Pair → ℂ} (d : DifferentiableOn ℂ f (S ×ˢ T)) :
    DifferentiableOn ℂ (fun x => D.lift (fun z => f (x, z))) S := by
  let evL (z : D.K) : D.A →L[ℂ] ℂ :=
    (D.ev z).toLinearMap.mkContinuous 1 (fun u => (D.norm_ev z u).trans (one_mul _).symm.le)
  refine Holo.of_test evL (fun z => D.norm_ev z)
    (fun u _ hC h => D.norm_le u hC (fun z hz => h ⟨z, hz⟩)) hs ?_ ?_
  · intro x hx
    obtain ⟨r, hr, sub'⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
    obtain ⟨M, hM⟩ := ((isCompact_closedBall ..).prod
      (isCompact_closedBall ..)).exists_bound_of_continuousOn
        (d.continuousOn.mono (prod_mono sub' sub))
    refine ⟨max M 0, ?_⟩
    filter_upwards [closedBall_mem_nhds x hr] with y hy
    refine D.norm_le _ (le_max_right ..) (fun z hz => ?_)
    rw [D.ev_lift ((fiber d (sub' hy)).diffContOnCl_ball sub) hz]
    exact (hM _ ⟨hy, hz⟩).trans (le_max_left ..)
  · intro z
    refine (d.comp (differentiableOn_id.prodMk (differentiableOn_const (z : ℂ)))
      (fun _ hx => ⟨hx, sub z.property⟩)).congr ?_
    exact fun _ hx => D.ev_lift ((fiber d hx).diffContOnCl_ball sub) z.property

/-- Common vanishing character iff common zero in our disk. -/
lemma common_disk {ι : Type} (ht : IsOpen T) (sub : D.K ⊆ T)
    (f : ι → ℂ → ℂ) (d : ∀ i, DifferentiableOn ℂ (f i) T) :
    Common (fun i => D.lift (f i)) ↔ ∃ z ∈ D.K, ∀ i, f i z = 0 := by
  constructor
  · rintro ⟨φ, h⟩
    exact ⟨_, D.inside φ, fun i => (D.eval φ ht sub (d i)).symm.trans (h i)⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨D.ev z, fun i => (D.ev_lift ((d i).diffContOnCl_ball sub) hz).trans (h i)⟩

/-- Choose a small disk so our algebra element comes with a finite
complement. -/
lemma exists_filled {f : ℂ → ℂ} (d : DifferentiableOn ℂ f T)
    (ht : IsOpen T) (conn : IsPreconnected T) (hx : x ∈ T)
    {w} (hw : w ∈ T) (nz : f w ≠ 0) :
    ∃ D : Disk, D.K ∈ 𝓝 x ∧ D.K ⊆ T ∧ Filled (multiplier (D.lift f)) := by
  have a := d.analyticOnNhd ht
  obtain ⟨n, g, dg, ng, e⟩ := (a x hx).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun h => nz (a.eqOn_zero_of_preconnected_of_eventuallyEq_zero conn hx h hw))
  obtain ⟨r, hr, b⟩ := nhds_basis_closedBall.eventually_iff.mp <|
    ((eventually_mem_set.mpr (ht.mem_nhds hx)).and dg.eventually_analyticAt).and
      ((dg.continuousAt.eventually_ne ng).and e)
  let D : Disk := ⟨x, r, hr⟩
  have sub : D.K ⊆ T := fun _ hz => (b hz).1.1
  have dd : DifferentiableOn ℂ g D.K :=
    fun _ hz => (b hz).1.2.differentiableAt.differentiableWithinAt
  exact ⟨D, closedBall_mem_nhds _ hr, sub, D.filled (d.diffContOnCl_ball sub)
    (dd.diffContOnCl_ball Subset.rfl) (fun _ hz => (b hz).2.1) n (fun _ hz => (b hz).2.2)⟩

end Disk

/-! ## Germs -/

variable {α : Type} [TopologicalSpace α]

/-- Locally behaves like a one-variable zero set, relative to a base locus. -/
def Germ (S : Set α) (x : α) (P : α → Prop) : Prop :=
  (∃ᶠ y in 𝓝 x, y ≠ x ∧ y ∈ S ∧ P y) → ∀ᶠ y in 𝓝 x, y ∈ S → P y

variable {S : Set α} {x : α} {P : α → Prop}

namespace Germ

lemma not_full (conn : IsPreconnected S) (h : ∀ y ∈ S, Germ S y P)
    (hole : ∃ y ∈ S, ¬ P y) (hx : x ∈ S) :
    ¬ (∀ᶠ y in 𝓝 x, y ∈ S → P y) := by
  let U := {z | ∀ᶠ y in 𝓝 z, y ∈ S → P y}
  let V := (closure (S ∩ U))ᶜ
  have op : IsOpen U := isOpen_iff_mem_nhds.mpr (fun _ hu => eventually_eventually_nhds.mpr hu)
  have good {y} (hy : y ∈ S) (hu : y ∈ U) : P y := mem_of_mem_nhds hu hy
  have cover : S ⊆ U ∪ V := by
    intro z hz
    refine or_iff_not_imp_left.mpr (fun n c => n (h z hz ?_))
    exact (mem_closure_iff_frequently.mp c).mono (fun y hy =>
      ⟨ne_of_mem_of_not_mem hy.2 n, hy.1, good hy.1 hy.2⟩)
  obtain ⟨y, hy, n⟩ := hole
  intro p
  obtain ⟨z, hz, zu, zv⟩ := conn U V op isClosed_closure.isOpen_compl cover
    ⟨x, hx, p⟩ ⟨y, hy, Or.resolve_left (cover hy) (fun u => n (good hy u))⟩
  exact zv (subset_closure ⟨hz, zu⟩)

lemma finite (conn : IsPreconnected S) (h : ∀ y ∈ S, Germ S y P)
    (hole : ∃ y ∈ S, ¬ P y) {K : Set α} (c : IsCompact K) (sub : K ⊆ S) :
    Set.Finite {y | y ∈ K ∧ P y} := by
  by_contra! inf
  obtain ⟨y, hy, acc⟩ := inf.exists_accPt_of_subset_isCompact c (fun _ hz => hz.1)
  exact not_full conn h hole (sub hy) (h y (sub hy) <|
    (accPt_iff_frequently.mp acc).mono (fun _ hz => ⟨hz.1, sub hz.2.1, hz.2.2⟩))

lemma of_complex (g : α → ℂ) (c : Continuous g) (i : Injective g)
    (Q : ℂ → Prop) (spread : (∃ᶠ z in 𝓝[≠] (g x), Q z) → ∀ᶠ z in 𝓝 (g x), Q z)
    (e : ∀ᶠ y in 𝓝 x, y ∈ S → (P y ↔ Q (g y))) :
    Germ S x P := by
  intro acc
  have a := spread (frequently_nhdsWithin_iff.mpr <| c.continuousAt.tendsto.frequently <|
    (acc.and_eventually e).mono (fun _ ⟨⟨ne, hy, p⟩, h⟩ => ⟨(h hy).mp p, i.ne ne⟩))
  filter_upwards [e, c.continuousAt.eventually a] with y h q hy
  exact (h hy).mpr q

lemma compact_project {K Z : Set ℂ} {R : α → ℂ → Prop} (c : IsCompact K)
    (bound : ∀ y ∈ S, ∀ z ∈ Z, R y z → z ∈ K)
    (patch : ∀ z ∈ K, ∃ L ∈ 𝓝 z, L ⊆ Z ∧ Germ S x (fun y => ∃ w ∈ L, R y w)) :
    Germ S x (fun y => ∃ w ∈ Z, R y w) := by
  intro acc
  by_contra n
  let avoid (y : α) (z : ℂ) := ¬ (y ≠ x ∧ y ∈ S ∧ R y z)
  have h : ∀ᶠ y in 𝓝 x, ∀ z ∈ K, avoid y z := by
    apply c.eventually_forall_of_forall_eventually
    intro z hz
    obtain ⟨L, hl, sub, g⟩ := patch z hz
    have h : ∀ᶠ y in 𝓝 x, ¬ (y ≠ x ∧ y ∈ S ∧ ∃ w ∈ L, R y w) := by
      by_contra nh
      apply n
      filter_upwards [g nh] with y py hy
      obtain ⟨w, hw, pw⟩ := py hy
      exact ⟨w, sub hw, pw⟩
    filter_upwards [continuous_fst.continuousAt.eventually h, continuous_snd.continuousAt.eventually
      (eventually_mem_set.mpr hl)] with p hp hw
    exact fun ⟨ne, hy, r⟩ => hp ⟨ne, hy, _, hw, r⟩
  obtain ⟨y, ⟨ne, hy, z, hz, r⟩, hn⟩ := (acc.and_eventually h).exists
  exact hn z (bound y hy z hz r) ⟨ne, hy, r⟩

end Germ

/-! ## Slicing analytic zero sets -/

variable {A R a : ℝ} {Z : ℝ → ℂ → Prop} {z : ℂ} {O : Set Pair}

lemma Cut.iff (h : Cut A Z O) (ha : a ∈ Icc 0 A) (hp : ((a : ℂ), z) ∈ O) :
    Z a z ↔ ∀ i : {f // Test A Z O f}, i.val (a, z) = 0 := by
  refine ⟨fun b i => i.property.vanishes _ ha _ hp b, fun all => ?_⟩
  by_contra n
  obtain ⟨f, hf, nz⟩ := h _ ha _ hp n
  exact nz (all ⟨f, hf⟩)

lemma slice (g : α → ℂ) (c : Continuous g) (i : Injective g)
    (p : ℂ → Pair) (d : Differentiable ℂ p) (hp : O ∈ 𝓝 (p (g x)))
    (e : ∀ y ∈ S, p (g y) ∈ O →
      (P y ↔ ∀ j : {f // Test A Z O f}, j.val (p (g y)) = 0)) :
    Germ S x P := by
  have nh : p ⁻¹' O ∈ 𝓝 (g x) := d.continuous.continuousAt.preimage_mem_nhds hp
  refine Germ.of_complex g c i (fun w => ∀ j : {f // Test A Z O f}, j.val (p w) = 0) ?_ ?_
  · intro acc
    obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp nh
    filter_upwards [ball_mem_nhds _ hr] with w hw j
    exact zeros hr sub (j.property.diff.comp d.differentiableOn (mapsTo_preimage ..))
      (acc.mono (fun _ h => h j)) hw
  · filter_upwards [c.continuousAt.preimage_mem_nhds nh] with y h hy
    exact e y hy h

lemma LocalZeros.vertical (h : LocalZeros A R Z) (ha : a ∈ Icc 0 A) :
    ∀ z ∈ ball 0 R, Germ (ball 0 R) z (Z a) := by
  intro z hz
  obtain ⟨O, ho, hp, cut⟩ := h a ha z hz
  exact slice id continuous_id Function.injective_id _
    ((differentiable_const (a : ℂ)).prodMk differentiable_id)
    (ho.mem_nhds hp) (fun _ _ => cut.iff ha)

lemma LocalZeros.horizontal (h : LocalZeros A R Z) (hz : z ∈ ball 0 R) :
    ∀ a ∈ Icc 0 A, Germ (Icc 0 A) a (Z · z) := by
  intro a ha
  obtain ⟨O, ho, hp, cut⟩ := h a ha z hz
  exact slice _ Complex.continuous_ofReal Complex.ofReal_injective _
    (differentiable_id.prodMk (differentiable_const z))
    (ho.mem_nhds hp) (fun _ hy => cut.iff hy)

/-! ## Projection -/

/-- Local zero-set behavior for the projection "there is a frequency
in a specified disk." Here we choose that disk around any given frequency,
provided the vertical slice at our base amplitude is not full in our patch.

Indeed choose a test not identically vanishing there. We then have all
ingredients in place: disk on which this test has `Filled` multiplication
map; disk-algebra-valued holomorphic functions from *all* tests; spreading
of existence of common vanishing character (`Common.spread`); equivalence
with existence of a common zero in that disk (`Disk.common_disk`). -/
lemma Cut.patch (h : Cut A Z O) {B T : Set ℂ}
    (hb : IsOpen B) (ht : IsOpen T) (conn : IsPreconnected T) (box : B ×ˢ T ⊆ O)
    (ha : a ∈ Icc 0 A) (hab : (a : ℂ) ∈ B) (hz : z ∈ T)
    {w} (hw : w ∈ T) (hole : ¬ Z a w) :
    ∃ K ∈ 𝓝 z, K ⊆ T ∧ Germ (Icc 0 A) a (fun y => ∃ u ∈ K, Z y u) := by
  obtain ⟨f, hf, nz⟩ := h _ ha _ (box ⟨hab, hw⟩) hole
  obtain ⟨D, nh, sub, filled⟩ := Disk.exists_filled
    (Disk.fiber (hf.diff.mono box) hab) ht conn hz hw nz
  let v (x : ℂ) (i : {f // Test A Z O f}) := D.lift (fun u => i.val (x, u))
  refine ⟨_, nh, sub, .of_complex _ Complex.continuous_ofReal Complex.ofReal_injective
    (fun x => Common (v x)) ?_ ?_⟩
  · exact Common.spread (v := v) hb hab (fun i => D.diff hb sub (i.property.diff.mono box))
      (i := ⟨f, hf⟩) filled
  · filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
      (eventually_mem_set.mpr (hb.mem_nhds hab))] with y hy hya
    refine Iff.trans ?_ (D.common_disk ht sub _
      (fun i => Disk.fiber (i.property.diff.mono box) hy)).symm
    exact exists_congr (fun _ => and_congr_right (fun hu => h.iff hya (box ⟨hy, sub hu⟩)))

/-- Projection lemma. The set of amplitudes with a frequency in the
zero set, under a compact frequency bound. -/
lemma LocalZeros.project (h : LocalZeros A R Z) {K : Set ℂ} (c : IsCompact K)
    (sub : K ⊆ ball 0 R) (bound : ∀ y ∈ Icc 0 A, ∀ z ∈ ball 0 R, Z y z → z ∈ K)
    (ha : a ∈ Icc 0 A) (hole : ∃ u ∈ ball 0 R, ¬ Z a u) :
    Germ (Icc 0 A) a (fun y => ∃ u ∈ ball 0 R, Z y u) := by
  apply Germ.compact_project c bound
  intro z hz
  obtain ⟨O, ho, hp, cut⟩ := h a ha z (sub hz)
  obtain ⟨r, hr, b⟩ := Metric.mem_nhds_iff.mp
    ((ho.inter (isOpen_ball.preimage continuous_snd)).mem_nhds ⟨hp, sub hz⟩)
  have hab : (a : ℂ) ∈ ball (a : ℂ) r := mem_ball_self hr
  have box : ball (a : ℂ) r ×ˢ ball z r ⊆ O ∩ Prod.snd ⁻¹' ball 0 R :=
    fun _ hu => b (max_lt (mem_ball.mp hu.1) (mem_ball.mp hu.2))
  obtain ⟨w, hw, n⟩ : ∃ w ∈ ball z r, ¬ Z a w := by
    by_contra! full
    refine Germ.not_full (convex_ball ..).isPreconnected (h.vertical ha) hole (sub hz) ?_
    filter_upwards [ball_mem_nhds z hr] with w hw _
    exact full w hw
  obtain ⟨L, nh, loc, germ⟩ := cut.patch isOpen_ball isOpen_ball (convex_ball ..).isPreconnected
    (box.trans inter_subset_left) ha hab (mem_ball_self hr) hw n
  exact ⟨L, nh, fun u hu => (@box (a, u) ⟨hab, loc hu⟩).2, germ⟩

/-! ## Reflection -/

def mirror (z : ℂ) := -star z

def flip (p : Pair) : Pair := (p.1, -p.2)

def swap (p : Pair) := flip (star p)

lemma mirror_re (z : ℂ) : (mirror z).re = -z.re := rfl

lemma mirror_eq (h : z.re = 0) : mirror z = z := by
  apply Complex.ext
  · rw [mirror_re, h, neg_zero]
  · exact neg_neg z.im

lemma mirror_norm (z : ℂ) : ‖mirror z‖ = ‖z‖ := (norm_neg _).trans (norm_star _)

lemma mirror_mem (hz : z ∈ ball 0 R) : mirror z ∈ ball 0 R := by
  rw [mem_ball_zero_iff, mirror_norm]
  exact mem_ball_zero_iff.mp hz

lemma swap_eq (a : ℝ) (z : ℂ) :
    swap (a, z) = ((a : ℂ), mirror z) := Prod.ext (Complex.conj_ofReal a) rfl

def Both (Z : ℝ → ℂ → Prop) (a : ℝ) (z : ℂ) := Z a z ∧ Z a (mirror z)

lemma LocalZeros.both (h : LocalZeros A R Z) : LocalZeros A R (Both Z) := by
  have df : Differentiable ℂ flip := differentiable_fst.prodMk differentiable_snd.neg
  have cs : Continuous swap := df.continuous.comp continuous_star
  intro a ha z hz
  obtain ⟨O, ho, hp, c⟩ := h _ ha _ hz
  obtain ⟨T, ht, hm, d⟩ := h _ ha _ (mirror_mem hz)
  refine ⟨_, ho.inter (ht.preimage cs), ⟨hp, ?_⟩, ?_⟩
  · rw [mem_preimage, swap_eq]; exact hm
  intro b hb w hw n
  rcases not_and_or.mp n with n1 | n2
  · obtain ⟨f, hf, nz⟩ := c _ hb _ hw.1 n1
    exact ⟨f, ⟨hf.diff.mono inter_subset_left, fun _ hy _ hu v =>
      hf.vanishes _ hy _ hu.1 v.1⟩, nz⟩
  · have htm {y : ℝ} {u : ℂ} (e : ((y : ℂ), u) ∈ swap ⁻¹' T) :
        ((y : ℂ), mirror u) ∈ T := swap_eq y u ▸ (show swap _ ∈ T from e)
    obtain ⟨f, hf, nz⟩ := d _ hb _ (htm hw.2) n2
    refine ⟨fun p => star (f (swap p)), ⟨?_, ?_⟩, ?_⟩
    · intro p ep
      have m : flip (star p) ∈ T := ep.2
      have a' := ((hf.diff.differentiableAt (ht.mem_nhds m)).comp _ (df _)).star_star
      rw [star_star] at a'
      exact a'.differentiableWithinAt
    · intro y hy u hu v
      rw [swap_eq, hf.vanishes _ hy _ (htm hu.2) v.2, star_zero]
    · beta_reduce
      rw [swap_eq]
      exact star_ne_zero.mpr nz

/-- On the right assume a frequency bound, and non-exception at amplitude
zero. Then only finitely many exceptions on slices on the right, and only
finitely many amplitudes with an exception on the imaginary axis. For the
last conclusion we intersect our zero set with its reflection. This new
zero set fits the global projection lemma. -/
lemma LocalZeros.sparse {Exc : ℝ → ℂ → Prop} {M : ℝ}
    (h : LocalZeros A R Z) (hA : 0 ≤ A) (hR : 0 < R) (hM : M < R)
    (right : ∀ a ∈ Icc 0 A, ∀ z ∈ ball 0 R, 0 ≤ z.re → (Z a z ↔ Exc a z))
    (bound : ∀ a ∈ Icc 0 A, ∀ z, 0 ≤ z.re → Exc a z → ‖z‖ ≤ M)
    (vac : ∀ z, 0 ≤ z.re → ¬ Exc 0 z) :
    Sparse A Exc := by
  have sub : closedBall (0 : ℂ) M ⊆ ball 0 R := closedBall_subset_ball hM
  have start : 0 ∈ Icc 0 A := ⟨le_rfl, hA⟩
  have loc {a} (ha : a ∈ Icc 0 A) {z} (hre : 0 ≤ z.re) (bad : Exc a z) :
      z ∈ closedBall 0 M ∧ Z a z := by
    have hz := mem_closedBall_zero_iff.mpr (bound _ ha _ hre bad)
    exact ⟨hz, (right _ ha _ (sub hz) hre).mpr bad⟩
  have hole {a} (ha : a ∈ Icc 0 A) : ∃ z ∈ ball 0 R, ¬ Z a z := by
    obtain ⟨r, pos, hr⟩ := exists_between (max_lt hR hM)
    obtain ⟨hr0, hm⟩ := max_lt_iff.mp pos
    have e := Complex.norm_of_nonneg hr0.le
    have hz := mem_ball_zero_iff.mpr (e.trans_lt hr)
    exact ⟨_, hz, fun n => (hm.trans_eq e.symm).not_ge
      (bound _ ha (r : ℂ) hr0.le ((right _ ha _ hz hr0.le).mp n))⟩
  constructor
  · intro a ha
    exact (Germ.finite (convex_ball ..).isPreconnected (h.vertical ha) (hole ha)
      (isCompact_closedBall ..) sub).subset (fun _ hz => loc ha hz.1 hz.2)
  · intro z hre
    by_cases hz : z ∈ ball 0 R
    · have good : ¬ Z 0 z := fun n => vac z hre ((right _ start _ hz hre).mp n)
      exact (Germ.finite isPreconnected_Icc (h.horizontal hz) ⟨0, start, good⟩
        isCompact_Icc Subset.rfl).subset (fun _ ha => ⟨ha.1, (loc ha.1 hre ha.2).2⟩)
    · exact finite_empty.subset (fun _ ha => (hz (sub (loc ha.1 hre ha.2).1)).elim)
  · have witness {a} (ha : a ∈ Icc 0 A) {z} (hz : z ∈ ball 0 R) (b : Both Z a z) :
        ∃ u, ‖u‖ = ‖z‖ ∧ 0 ≤ u.re ∧ Exc a u := by
      rcases le_total 0 z.re with hre | hre
      · exact ⟨z, rfl, hre, (right _ ha _ hz hre).mp b.1⟩
      · have hm : 0 ≤ (mirror z).re := neg_nonneg.mpr hre
        exact ⟨_, mirror_norm z, hm, (right _ ha _ (mirror_mem hz) hm).mp b.2⟩
    have small : ∀ a ∈ Icc 0 A, ∀ z ∈ ball 0 R, Both Z a z → z ∈ closedBall 0 M := by
      intro a ha z hz b
      obtain ⟨u, e, hr, n⟩ := witness ha hz b
      exact mem_closedBall_zero_iff.mpr (e.symm.trans_le (bound _ ha _ hr n))
    let P (a : ℝ) := ∃ z ∈ ball 0 R, Both Z a z
    have good : ¬ P 0 := by
      rintro ⟨z, hz, b⟩
      obtain ⟨u, -, hr, n⟩ := witness start hz b
      exact vac _ hr n
    have germ : ∀ a ∈ Icc 0 A, Germ (Icc 0 A) a P := by
      intro a ha
      obtain ⟨z, hz, n⟩ := hole ha
      exact h.both.project (isCompact_closedBall ..) sub small ha ⟨z, hz, fun b => n b.1⟩
    refine (Germ.finite isPreconnected_Icc germ ⟨0, start, good⟩ isCompact_Icc Subset.rfl).subset ?_
    rintro a ⟨ha, z, e, n⟩
    obtain ⟨hz, zbad⟩ := loc ha e.ge n
    exact ⟨ha, z, sub hz, zbad, (mirror_eq e).symm ▸ zbad⟩

/-! ## Conclusion -/

public theorem exception : ExceptionTheory where
  fred h _ ha _ hz := alternative h ha hz
  sparse h high vac := by
    obtain ⟨K, hk⟩ := high
    obtain ⟨R, hr⟩ := exists_gt (max 0 K)
    obtain ⟨hR, hK⟩ := max_lt_iff.mp hr
    refine (localZeros h hR).sparse h.nonneg hR hK (fun _ ha _ => bad_right h ha) ?_
      (fun z hz n => n (vac z hz))
    intro a ha z hz n
    by_contra! gt
    have onto := (alternative h ha hz).1.mp (hk _ ha _ hz gt)
    exact n (Surjective.of_comp onto)

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Polaris.Outer.Euler.ready
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Polaris.Outer.exception

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Outer
