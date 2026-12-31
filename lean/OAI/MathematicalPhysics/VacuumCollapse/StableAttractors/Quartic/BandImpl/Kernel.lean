module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLeibniz
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierEuclid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight

/-!
# Fourier band reproduction and Taylor filtering

An elementary calculus of Fourier support for continuous polynomial-growth
fields. Focus: closed balls; formulation (`FS`) via exact reproduction by
convolution, avoiding distribution theory entirely.

* Kernel bounds.
* Basic rules, product rule `FS.mul`.
* `Mult.estimate`: Taylor filtering when the multiplier is locally constant
  (also order-one estimate when not). Key tool for passage to caps later.
* Band rules on slabs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl

set_option autoImplicit false
open scoped Accelerate

open scoped Dominance Price

open Set Filter Topology Function MeasureTheory Torus

open Gauge
open scoped ContDiff

/-! ## Integrable envelopes -/

section
variable {I E : Type*} [Nonempty I] [NormedAddCommGroup E]
variable [MeasurableSpace I] {μ : Measure I} {b : I → ℝ}

theorem envelope (hb : Integrable b μ) {u : I → E}
    (hu : AEStronglyMeasurable u μ)
    (h : ∀ i : ℋ I, ordinary.Dom (u i) (b i)) : Integrable u μ := by
  obtain ⟨c, _, hc⟩ := Dom.uniform (p := fun _ => True) (fun i _ => h i)
  apply Ev.const_iff.mp
  evt [hc] with hc
  exact (hb.abs.const_mul c).mono' hu (.of_forall (fun i => hc.2 i trivial))

variable [NormedSpace ℝ E]

theorem dom_integral (hb : Integrable b μ) {G : Gauge} {u : ℋ (I → E)} {s : ℋ ℝ}
    (h : ∀ i : ℋ I, G.Dom (u i) (s * b i)) :
    G.Dom (∫ i, u i ∂μ) s := by
  obtain ⟨c, hc, hu⟩ := Dom.uniform (p := fun _ => True) (a := fun i => s * b i)
    (fun i _ => h i)
  apply (hc.const_mul (∫ i, |b i| ∂μ)).apply
  evt [hu] with hu
  rw [mul_assoc, mul_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hb.abs.const_mul _) (.of_forall fun i => ?_)
  rw [mul_assoc, ← abs_mul]
  exact hu.2 i trivial

end

/-- Our standard integrable envelope. -/
abbrev dcy (x : V) := (br x ^ 4)⁻¹

theorem integrable_dcy : Integrable dcy := by
  convert integrable_br (d := 3) (s := -(4 : ℕ)) (by norm_num) using 1
  ext x
  rw [Real.rpow_neg (br_nonneg x), Real.rpow_natCast]

theorem br_lower (x : ℋ V) : Ev (1 ≤ br x) := .all (one_le_br x)

theorem br_norm (x : ℋ V) : ordinary.Dom x (br x) :=
  .of_le (.all ((norm_le_br x).trans (le_abs_self _)))

theorem br_len (x : ℋ V) : ordinary.Dom (len x) (br x) :=
  .of_le (.all (by
    intro; rw [Real.norm_of_nonneg (len_nonneg x)]
    exact (len_le_br x).trans (le_abs_self _)))

theorem br_upper (x : ℋ V) : ordinary.Dom (br x) (1 + ‖x‖) :=
  .of_const (C := ((3 : ℕ) : ℝ) + 1) (.all (by
    intro _
    rw [abs_of_nonneg (by positivity), Real.norm_of_nonneg (br_nonneg _)]
    exact br_le_norm x))

theorem br_upper_len (x : ℋ V) : ordinary.Dom (br x) (1 + len x) :=
  .of_le (.all (by
    intro; rw [Real.norm_of_nonneg (br_nonneg _)]
    exact (br_le x).trans (le_abs_self _)))

theorem br_diff (x y : ℋ V) : ordinary.Dom (br (x - y)) (br x * br y) := by
  dominance only [br_lower x, br_lower y, br_norm x, br_norm y, br_upper (x - y)]

theorem decay (f : V → ℂ)
    (hf : AEStronglyMeasurable f)
    (h : ∀ x : ℋ V, ordinary.Dom (f x) (br x ^ 4)⁻¹) :
    Integrable f :=
  envelope integrable_dcy hf h

/-! ### Polynomial growth -/

namespace Poly
variable {f g : V → ℂ}

theorem zero : Poly (fun _ => 0) :=
  ⟨continuous_const, 0, fun _ => Dom.zero⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨h, m, hm⟩ := hf
  obtain ⟨h', n, hn⟩ := hg
  refine ⟨h.add h', max m n, fun x => ?_⟩
  dominance only [hm x, hn x, br_lower x]

theorem neg (hf : Poly f) : Poly (fun x => -f x) := by
  obtain ⟨h, m, hm⟩ := hf
  exact ⟨h.neg, m, fun x => (hm x).neg⟩

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨h, m, hm⟩ := hf
  obtain ⟨h', n, hn⟩ := hg
  refine ⟨h.mul h', m + n, fun x => ?_⟩
  exact ((hm x).mul (hn x)).congr_right (.all (pow_add _ _ _).symm)

theorem subLeft (hf : Poly f) (x : V) : Poly (fun y => f (x - y)) := by
  obtain ⟨h, m, hm⟩ := hf
  refine ⟨h.comp (continuous_const.sub continuous_id'), m, fun y => ?_⟩
  dominance only [hm (x - y), br_diff x y]

end Poly

/-! ## Smooth compact frequency multipliers -/

namespace Mult

variable (m : Mult)

theorem cont : Continuous m := m.smooth.continuous

theorem lower (n : ℕ) : ContDiff ℝ n m :=
  m.smooth.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))

theorem int : Integrable m := m.cont.integrable_of_hasCompactSupport m.compact

theorem cker : Continuous m.ker := continuous_ift m.int

theorem ft_ker : ft m.ker = m := ft_ift_compact (m.lower _) m.compact

/-- Rapid decay of the kernel. -/
theorem rapid (n : ℕ) (y : ℋ V) : ordinary.Dom (m.ker y) (br y ^ n)⁻¹ := by
  obtain ⟨C, _, h⟩ := norm_ft_decay_compact (m.lower n) m.compact
  apply Dom.of_const (C := ‖cvol 3‖ * C)
  evt []
  rw [ker, ift_eq, norm_smul, mul_assoc, abs_of_pos (inv_pos.mpr (pow_pos (br_pos _) _)),
    ← br_neg]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem iker : Integrable m.ker := integrable_ift_compact (m.lower _) m.compact

theorem int_mul {f : V → ℂ} (hf : Poly f) : Integrable (fun y => m.ker y * f y) := by
  obtain ⟨n, hn⟩ := hf.growth
  refine decay _ (m.cker.mul hf.cont).aestronglyMeasurable fun y => ?_
  dominance only [m.rapid (n + 4) y, hn y, br_lower y]

theorem int_op {f : V → ℂ} (hf : Poly f) (x : V) :
    Integrable (fun y => m.ker y * f (x - y)) := m.int_mul (hf.subLeft x)

theorem op_add {f g : V → ℂ} (hf : Poly f) (hg : Poly g) (x : V) :
    m.op (fun y => f y + g y) x = m.op f x + m.op g x := by
  unfold op
  simp_rw [mul_add]
  exact integral_add (m.int_op hf x) (m.int_op hg x)

theorem op_zero (x : V) : m.op (fun _ => 0) x = 0 := by simp [op]

theorem op_neg (f : V → ℂ) (x : V) :
    m.op (fun y => -f y) x = -m.op f x := by simp [op, integral_neg]

end Mult

/-! ## Reproduction -/

namespace Adapted

variable {c : V} {r s : ℝ} {m : Mult}

/-- Cutoff adapted to the smaller ball and vanishing near and beyond
the radius of the larger one. -/
theorem cutoff (c : V) (h : r < s) :
    ∃ m : Mult, Adapted c r m ∧
      ∀ w, s ≤ len (w - c) → m.val =ᶠ[𝓝 w] fun _ => 0 := by
  obtain ⟨a, ha, ha'⟩ := exists_between h
  have hc : Continuous (fun w => len (w - c)) :=
    continuous_len.comp (continuous_id'.sub continuous_const)
  have hK : IsCompact {w | len (w - c) ≤ a} := by
    refine (isCompact_closedBall c a).of_isClosed_subset (isClosed_le hc continuous_const)
      fun w hw => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_len _).trans hw
  obtain ⟨f, hf, hf', hu, he, -⟩ := cutoff_compact hK
    (isOpen_lt hc continuous_const) (fun _ hw => lt_of_le_of_lt hw ha')
  refine ⟨⟨_, Complex.ofRealCLM.contDiff.comp hf, hf'.comp_left (map_zero _)⟩,
    ⟨a, ha, fun w hw => ?_⟩, fun w hw => ?_⟩
  · change ↑(f w) = (1 : ℂ)
    rw [(he w hw).self_of_nhds, Complex.ofReal_one]
  · have hn : w ∉ tsupport f := fun h => hw.not_gt (hu h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with x hx
    exact Complex.ofReal_eq_zero.mpr hx

theorem germ (hm : Adapted c r m) {w : V} (h : len (w - c) ≤ r) :
    m.val =ᶠ[𝓝 w] fun _ => 1 := by
  obtain ⟨a, ha, hm⟩ := hm
  have hc : Continuous (fun w => len (w - c)) :=
    continuous_len.comp (continuous_id'.sub continuous_const)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (h.trans_lt ha))]
    with v hv using hm v hv.le

theorem germ_zero (hm : Adapted 0 0 m) : m.val =ᶠ[𝓝 0] fun _ => 1 :=
  hm.germ (by simp)

end Adapted

namespace FS
variable {c : V} {r s : ℝ} {f g : V → ℂ}

theorem zero : FS c r (fun _ => 0) :=
  ⟨.zero, fun m _ => funext m.op_zero⟩

theorem add (hf : FS c r f) (hg : FS c r g) : FS c r (fun x => f x + g x) where
  poly := hf.poly.add hg.poly
  reproduce m hm := by
    funext x
    rw [m.op_add hf.poly hg.poly, hf.reproduce m hm, hg.reproduce m hm]

theorem neg (hf : FS c r f) : FS c r (fun x => -f x) where
  poly := hf.poly.neg
  reproduce m hm := by
    funext x
    rw [m.op_neg, hf.reproduce m hm]

theorem mono (hf : FS c r f) (h : r ≤ s) : FS c s f :=
  ⟨hf.poly, fun m ⟨t, ht, hm⟩ => hf.reproduce m ⟨t, h.trans_lt ht, hm⟩⟩

end FS

/-! ## Product rule

For `f*g`, insert a reproducing kernel for `g`: now it's enough to check
reproduction of `f` times a kernel translate. For that, in turn it's enough
to reproduce `f` times each plane wave in its synthesis.
-/

private theorem envelope2 (f : V → V → ℂ) (cf : Continuous (uncurry f))
    (h : ∀ y z : ℋ V, ordinary.Dom (f y z) ((br y ^ 4)⁻¹ * (br z ^ 4)⁻¹)) :
    Integrable (uncurry f) (volume.prod volume) :=
  envelope (integrable_dcy.mul_prod integrable_dcy) cf.aestronglyMeasurable (fun _ => h _ _)

theorem dom_wave (w x : ℋ V) : ordinary.Dom (wave w x) 1 :=
  .of_le (.all (by simp [norm_wave]))

/-- Rapid decay of a continuous compactly supported function. -/
theorem compact_rapid {f : V → ℂ} (cf : Continuous f) (hf : HasCompactSupport f)
    (n : ℕ) (x : ℋ V) : ordinary.Dom (f x) (br x ^ n)⁻¹ := by
  obtain ⟨C, hC⟩ := (hf.smul_left (f := fun x => br x ^ n)).exists_bound_of_continuous
    ((continuous_br.pow n).smul cf)
  have hd : ordinary.Dom (br x ^ n • f x) 1 :=
    Dom.of_const (C := C) (.all (by intro; rw [abs_one, mul_one]; exact hC x))
  dominance only [hd, br_lower x]

namespace Mult

theorem bounded (m : Mult) (x : ℋ V) : ordinary.Dom (m x) 1 := by
  simpa using compact_rapid m.cont m.compact 0 x

variable {f : V → ℂ}

/-- Reduction to reproducing each field in a superposition. -/
private theorem superposition (m : Mult) (F : V → V → ℂ)
    (cf : Continuous (uncurry F))
    (h : ∀ x : V, ∀ y z : ℋ V, ordinary.Dom
      (m.ker y * F z (x - y)) ((br y ^ 4)⁻¹ * (br z ^ 4)⁻¹))
    (hi : ∀ z, m.op (F z) = F z) (he : ∀ x, f x = ∫ z, F z x) : m.op f = f := by
  funext x
  unfold op
  simp_rw [he, ← integral_const_mul]
  rw [integral_integral_swap]
  · exact integral_congr_ae (.of_forall fun z => congrFun (hi z) x)
  · exact envelope2 _ ((m.cker.comp continuous_fst).mul (cf.comp
      (continuous_snd.prodMk (continuous_const.sub continuous_fst)))) (h x)

private theorem fixed_mul {m : Mult} (hf : m.op f = f) (a : ℂ) :
    m.op (fun x => f x * a) = fun x => f x * a := by
  funext x
  have h := congrFun hf x
  simp only [op] at h
  simp only [op, ← mul_assoc, integral_mul_const, h]

private def shift (m : Mult) (w : V) : Mult where
  val := fun u => m (u + w)
  smooth := m.smooth.comp (contDiff_id.add contDiff_const)
  compact := m.compact.comp_homeomorph (.addRight w)

private theorem shift_ker (m : Mult) (w y : V) :
    (m.shift w).ker y = wave (-w) y * m.ker y := by
  simp only [ker, ift_eq]
  rw [show (m.shift w).val = (fun u => m (u + w)) from rfl]
  simp only [ft_translate, wave_comm (-y), wave_neg, mul_smul_comm]

private theorem modulate (m : Mult) (w z : V) (f : V → ℂ) (x : V) :
    m.op (fun y => f y * wave w (y - z)) x = (m.shift w).op f x * wave w (x - z) := by
  rw [op, op, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [wave_sub, shift_ker]
  ring

/-- Reproduce products with kernel translates. -/
private theorem fixed_ker (m n : Mult) (hf : Poly f)
    (hi : ∀ w, n w ≠ 0 → (m.shift w).op f = f) (z : V) :
    m.op (fun x => f x * n.ker (x - z)) = fun x => f x * n.ker (x - z) := by
  apply superposition m (fun w x => (f x * wave w (x - z)) * n w * (cvol 3 : ℂ))
  · exact (((hf.cont.comp continuous_snd).mul
      (continuous_wave continuous_fst (continuous_snd.sub continuous_const))).mul
      (n.cont.comp continuous_fst)).mul continuous_const
  · intro x y w
    obtain ⟨p, hp⟩ := (hf.subLeft x).growth
    dominance only [m.rapid (p + 4) y, br_lower y, hp y, dom_wave w (x - y - z),
      compact_rapid n.cont n.compact 4 w]
  · intro w
    by_cases hz : n w = 0
    · simp only [hz, mul_zero, zero_mul]
      exact funext m.op_zero
    apply fixed_mul
    apply fixed_mul
    funext x
    rw [modulate, hi w hz]
  · intro x
    simp_rw [ker, ift, integral_mul_const, mul_assoc, integral_const_mul, Complex.real_smul]
    rw [mul_comm ((cvol 3 : ℝ) : ℂ), mul_assoc]

private theorem fixed_product (m n : Mult) (hf : Poly f)
    (hi : ∀ w, n w ≠ 0 → (m.shift w).op f = f)
    {g : V → ℂ} (hg : Poly g) (hj : n.op g = g) :
    m.op (fun x => f x * g x) = fun x => f x * g x := by
  apply superposition m (fun z x => (f x * n.ker (x - z)) * g z)
  · exact ((hf.cont.comp continuous_snd).mul (n.cker.comp (continuous_snd.sub continuous_fst))).mul
      (hg.cont.comp continuous_fst)
  · intro x y z
    obtain ⟨p, hp⟩ := (hf.subLeft x).growth
    obtain ⟨q, hq⟩ := hg.growth
    have hz : ordinary.Dom (br z) (br y * br (x - y - z)) := by
      have hx := br_diff (x - y) (x - y - z)
      simp only [sub_sub_cancel] at hx
      dominance only [hx, br_diff x y]
    dominance only [m.rapid (p + 4 + (q + 4)) y, n.rapid (q + 4) (x - y - z), hp y, hq z,
      hz, br_lower y, br_lower z, br_lower (x - y - z)]
  · exact fun z => fixed_mul (fixed_ker m n hf hi z) _
  · intro x
    simp_rw [mul_assoc, integral_const_mul]
    rw [← congrFun hj x, op, ← integral_sub_left_eq_self _ _ x]
    simp only [sub_sub_cancel]

end Mult

/-- Product adds the bands. -/
theorem FS.mul {c d : V} {r s : ℝ} {f g : V → ℂ} (hf : FS c r f) (hg : FS d s g) :
    FS (c + d) (r + s) (fun x => f x * g x) where
  poly := hf.poly.mul hg.poly
  reproduce m hm := by
    obtain ⟨t, ht, hm⟩ := hm
    obtain ⟨b, hb, hb'⟩ := exists_between (show s < t - r by price only [ht])
    obtain ⟨n, hn, hz⟩ := Adapted.cutoff d hb
    refine m.fixed_product n hf.poly (fun w hw => ?_) hg.poly (hg.reproduce n hn)
    have hw : len (w - d) < b :=
      lt_of_not_ge (fun h => hw (hz w h).self_of_nhds)
    refine hf.reproduce _ ⟨t - b, by price only [hb'], fun u hu => hm (u + w) ?_⟩
    rw [add_sub_add_comm]
    exact (len_add_le _ _).trans ((add_le_add hu hw.le).trans_eq (sub_add_cancel _ _))

/-! ## Taylor filtering -/

theorem int_mul_const {f : V → ℂ} {x : ℂ} (h : HasIntegral volume f x) (a : ℂ) :
    HasIntegral volume (fun y => f y * a) (x * a) :=
  ⟨h.int.mul_const _, by rw [integral_mul_const, h.eq]⟩

namespace Mult
open HasIntegral.Extensions

variable (m : Mult)

theorem moment_zero (w : V) :
    HasIntegral volume (fun y => wave (-w) y * m.ker y) (m w) :=
  ⟨integrable_wave m.iker _, congrFun m.ft_ker w⟩

theorem weighted (n : ℕ) : Integrable (fun y => br y ^ n • m.ker y) := by
  refine decay _ (((continuous_br.pow _).smul m.cker).aestronglyMeasurable) fun y => ?_
  dominance only [m.rapid (n + 4) y, br_lower y]

private theorem monomial {n : ℕ} (a : Fin n → Fin 3) (y : ℋ V) :
    ordinary.Dom (∏ j, y (a j)) (br y ^ n) := by
  apply Dom.of_le
  evt []
  rw [norm_prod, abs_of_nonneg (pow_nonneg (br_nonneg y) _)]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
    (fun j _ => (norm_le_pi_norm y (a j)).trans (norm_le_br _))

/-- Higher moments vanish when the multiplier is locally constant. -/
theorem moment {n : ℕ} (hn : 0 < n) (a : Fin n → Fin 3)
    (w : V) (hc : m.val =ᶠ[𝓝 w] fun _ => m w) :
    HasIntegral volume (fun y => (∏ j, y (a j)) • (wave (-w) y * m.ker y)) 0 where
  int := by
    refine decay _ (Continuous.aestronglyMeasurable ?_) fun y => ?_
    · refine Continuous.smul (show Continuous (fun y : V => ∏ j, y (a j)) from ?_)
        ((continuous_wave continuous_const continuous_id').mul m.cker)
      fun_prop
    · dominance only [dom_wave (-w) y, monomial a y, br_lower y, m.rapid (n + 4) y]
  eq := by
    have hz := pds_congr (List.ofFn a) hc
    have hne : List.ofFn a ≠ [] := List.length_pos_iff.mp (by simpa using hn)
    rw [pds_const_of_ne_nil _ hne, ← m.ft_ker, pds_ft _ (m.weighted _)] at hz
    apply (mul_eq_zero.mp (show (-Complex.I) ^ n * _ = (0 : ℂ) from ?_)).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
    rw [← integral_const_mul]
    refine Eq.trans ?_ hz
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [List.map_ofFn, comp_def, List.prod_ofFn, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.real_smul, Complex.ofReal_prod]
    ring

variable {n : ℕ} {g : V → ℂ}

private theorem coeff (hg : ContDiff ℝ ∞ g) (y : V) (t : ℝ) :
    pathCoeff n (fun s => g (s • y)) t = ∑ a : Fin n → Fin 3,
      (∏ j, y (a j)) • pds (List.ofFn a) g (t • y) := by
  simpa only [zero_add] using! pathCoeff_affine (n := n) (f := g) (b := 0) (t := t) (v := y)
    ((hg.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt)

/-- The `n`th Taylor term integrates out for positive orders. -/
private theorem coeff_integral (hg : ContDiff ℝ ∞ g) (w : V)
    (hc : 0 < n → m.val =ᶠ[𝓝 w] fun _ => m w) :
    HasIntegral volume (fun y => (wave (-w) y * m.ker y) * pathCoeff n (fun s => g (s • y)) 0)
      (if n = 0 then m w * g 0 else 0) := by
  split
  · subst n
    simpa [pathCoeff] using int_mul_const (m.moment_zero w) (g 0)
  · have hn : 0 < n := by omega
    have h := HasIntegral.sum (s := Finset.univ) fun a _ =>
      int_mul_const (m.moment hn a w (hc hn)) (pds (List.ofFn a) g 0)
    simpa only [coeff hg, zero_smul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
      zero_mul, Finset.sum_const_zero] using h

private theorem remainder (hn : 0 < n) (hg : ContDiff ℝ ∞ g)
    (hp : Poly g) (w : V) (hc : 1 < n → m.val =ᶠ[𝓝 w] fun _ => m w) :
    (∫ y, (wave (-w) y * m.ker y) * pathRem n (fun s => g (s • y))) =
      (∫ y, (wave (-w) y * m.ker y) * g y) - m w * g 0 := by
  have h := HasIntegral.sum (s := Finset.range n) fun j hj =>
    (m.coeff_integral (n := j) hg w (fun hj' => hc (by have := Finset.mem_range.mp hj; omega))).smul
      (j.factorial : ℝ)⁻¹
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn) (by intro i _ hi; simp [hi])] at h
  have hi : Integrable (fun y => wave (-w) y * m.ker y * g y) := by
    simpa only [mul_assoc] using integrable_wave (m.int_mul hp) (-w)
  simp only [pathRem, mul_sub, Finset.mul_sum, mul_smul_comm, one_smul]
  simpa using (hi.hasIntegral.sub h).eq

/-- Taylor filtering lemma. If `n`th derivatives are `O(s)` up to polynomial loss,
the filter at `w` acts as multiplication by `m w` up to error `O(s)`. For `n > 1`
we assume the multiplier locally constant there. -/
theorem estimate (hn : 0 < n) (w : ℋ V) (g : ℋ (V → ℂ)) {s : ℋ ℝ}
    (hc : Ev (1 < n → m.val =ᶠ[𝓝 w] fun _ => m w))
    (hg : Ev (ContDiff ℝ ∞ g)) (hp : Ev (Poly g))
    (hb : ∀ x : ℋ V, ∀ v : List (Fin 3), v.length = n →
      ∃ p : ℕ, ordinary.Dom (pds v g x) (s * br x ^ p)) :
    ordinary.Dom ((∫ y, wave (-w) y * m.ker y * g y) - m w * g 0) s := by
  -- Reduce to Taylor remainder against the kernel.
  refine Dom.congr (dom_integral integrable_dcy
    (u := fun y => wave (-w) y * m.ker y * pathRem n (fun t => g (t • y))) (fun y => ?_)) ?eq
  case eq =>
    evt [hc, hg, hp] with hc hg hp
    exact m.remainder hn hg hp w hc

  -- Use an intermediate point `t • y`.
  obtain ⟨t, ht⟩ := Ev.exists_dep.mp (show Ev (∃ t ∈ Icc (0 : ℝ) 1,
      ‖pathRem n (fun r => g (r • y))‖ ≤ 2 * ‖pathCoeff n (fun r => g (r • y)) t‖) from by
    evt [hg] with hg
    apply pathRem_bound
    exact fun _ _ => (((hg.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).comp
      (by fun_prop)).contDiffAt))
  obtain ⟨ht, rem⟩ := Ev.and_iff.mp ht
  have ht' : ordinary.Dom t 1 := Dom.of_le (by
    evt [ht] with ht
    rw [Real.norm_of_nonneg ht.1, abs_one]
    exact ht.2)
  have hy : ordinary.Dom (br (t • y)) (br y) := by
    dominance only [br_upper (t • y), ht', br_norm y, br_lower y]

  -- Estimate using derivative bounds and rapid kernel decay.
  have hk : ordinary.Dom (m.ker y * pathCoeff n (fun r => g (r • y)) t) (s * (br y ^ 4)⁻¹) := by
    refine (Dom.sum Finset.univ (f := fun a : Fin n → Fin 3 => m.ker y * ((∏ j, y (a j)) •
      pds (List.ofFn a) g (t • y))) (fun a _ => ?_)).congr ?_
    · obtain ⟨p, hb'⟩ := hb (t • y) (List.ofFn a) (by simp)
      dominance only [hb', hy, br_lower y, monomial a y, m.rapid (4 + p + n) y]
    · evt [hg] with hg
      rw [coeff hg, Finset.mul_sum]
  unfold dcy
  dominance only [hk, rem, dom_wave (-w) y]

end Mult

/-! ## More band rules -/

namespace FS

theorem congr {c : V} {r : ℝ} {f g : V → ℂ} (hf : FS c r f) (h : ∀ x, f x = g x) :
    FS c r g := (funext h : f = g) ▸ hf

theorem const (a : ℂ) : FS 0 0 (fun _ => a) where
  poly := ⟨continuous_const, 0, fun _ => by simpa using Dom.const (G := ordinary) a⟩
  reproduce m hm := by
    funext x
    rw [Mult.op, integral_mul_const, ← ft_zero, m.ft_ker, hm.germ_zero.self_of_nhds, one_mul]

theorem coord (i : Fin 3) : FS 0 0 (fun x => (x i : ℂ)) where
  poly := ⟨by fun_prop, 1, fun x => Dom.of_le (.all (by
    intro
    rw [Complex.norm_real, pow_one]
    exact (norm_le_pi_norm x i).trans ((norm_le_br _).trans (le_abs_self _))))⟩
  reproduce m hm := by
    have h0 := hm.germ_zero.self_of_nhds
    have he : m.val =ᶠ[𝓝 0] fun _ => m 0 := h0.symm ▸ hm.germ_zero
    funext x
    have hi := (int_mul_const (m.moment_zero 0) (x i)).sub
      (m.moment (by decide : 0 < 1) (fun _ => i) 0 he)
    unfold Mult.op
    simpa [wave, h0, sub_mul, mul_comm (m.ker _)] using hi.eq

theorem list_sum {c : V} {r : ℝ} {α : Type*} (l : List α) (f : α → V → ℂ)
    (hf : ∀ i, FS c r (f i)) :
    FS c r (fun x => (l.map (fun i => f i x)).sum) := by
  induction l with
  | nil => exact zero
  | cons i _ ih => simpa using (hf i).add ih

end FS

/-! ## Slab versions -/

open Corner
variable {S : Set ℝ} {c d : V} {r s : ℝ} {u v : W} {t : ℝ}

theorem cyl_open (hS : IsOpen S) : IsOpen (cyl S) := hS.preimage (continuous_apply 0)

theorem cyl_cons (ht : t ∈ S) (y : V) : X.cons t y ∈ cyl S := by
  simpa [cyl]

theorem slice_smooth (hu : COn ⊤ u (cyl S)) (ht : t ∈ S) :
    ContDiff ℝ ∞ (slice u t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h : ContDiff ℝ ∞ (X.cons t : V → Pt) :=
    X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)
  exact CAt.chain (g := u) (f := X.cons t) (hu _ (cyl_cons ht x)) h.contDiffAt

theorem pds_translate (f : W) (x y : Pt) (hf : CAt ⊤ f (x + y)) (w : List (Fin 4)) :
    pds w (fun z => f (z + y)) x = pds w f (x + y) := by
  simpa using (AxisMap.translate y).pds_eq w (hf.lower le_top)

theorem band_zero : Band S c r (fun _ => 0) :=
  ⟨fun _ _ => .const _, fun w _ _ => FS.zero.congr (fun _ => (pds_zero w).symm)⟩

theorem band_mono (hu : Band S c r u) (h : r ≤ s) : Band S c s u :=
  ⟨hu.regular, fun w _ ht => (hu.fs w ht).mono h⟩

theorem band_pd (hu : Band S c r u) (i : Fin 4) : Band S c r (pd i u) := by
  refine ⟨hu.regular.pd i le_top, fun w _ ht => ?_⟩
  simpa only [pds_snoc] using hu.fs (w ++ [i]) ht

theorem band_neg (hu : Band S c r u) : Band S c r (-u) :=
  ⟨fun x hx => (hu.regular x hx).neg,
    fun w _ ht => (hu.fs w ht).neg.congr (fun _ => (pds_neg ..).symm)⟩

theorem band_congr (hu : Band S c r u) (hS : IsOpen S) (e : EqOn u v (cyl S)) :
    Band S c r v := by
  have ey (y) (hy : y ∈ cyl S) : u =ᶠ[𝓝 y] v := mem_of_superset ((cyl_open hS).mem_nhds hy) e
  exact ⟨fun x hx => (hu.regular x hx).congr (ey x hx).symm,
    fun w _ ht => (hu.fs w ht).congr (fun x => pds_congr w (ey _ (cyl_cons ht x)))⟩

theorem band_add (hu : Band S c r u) (hv : Band S c r v) : Band S c r (u + v) :=
  ⟨fun x hx => (hu.regular x hx).add (hv.regular x hx), fun w _ ht =>
    ((hu.fs w ht).add (hv.fs w ht)).congr fun x =>
      (pds_add w ((hu.regular _ (cyl_cons ht x)).lower le_top)
        ((hv.regular _ (cyl_cons ht x)).lower le_top)).symm⟩

theorem band_mul (hu : Band S c r u) (hv : Band S d s v) : Band S (c + d) (r + s) (u * v) := by
  refine ⟨fun x hx => (hu.regular x hx).mul (hv.regular x hx), ?_⟩
  intro w t ht
  have h := FS.list_sum (splits w) (fun p x => slice (pds p.1 u) t x * slice (pds p.2 v) t x)
    (fun p => (hu.fs _ ht).mul (hv.fs _ ht))
  exact h.congr fun x => (pds_mul w ((hu.regular _ (cyl_cons ht x)).lower le_top)
    ((hv.regular _ (cyl_cons ht x)).lower le_top)).symm

theorem band_time (a : ℝ → ℂ) (ha : COn ⊤ a S) :
    Band S 0 0 (fun x => a (x 0)) := by
  let f : W := fun x => a (x 0)
  have hf : COn ⊤ f (cyl S) := fun x hx =>
    CAt.chain (f := fun x : Pt => x 0) (g := a) (ha _ hx) (contDiff_apply ℝ ℝ _).contDiffAt
  refine ⟨hf, ?_⟩
  intro w t ht
  refine (FS.const (pds w f (X.cons t 0))).congr fun x => ?_
  let v : Pt := X.cons t x - X.cons t 0
  have he : X.cons t (0 : V) + v = X.cons t x := add_sub_cancel _ _
  have eq : (fun y => f (y + v)) = f := funext fun y => by simp [f, v]
  simpa only [he, eq] using! pds_translate f (X.cons t 0) v
    (hf _ (by rw [he]; exact cyl_cons ht x)) w

theorem band_coord (i : Fin 4) : Band S 0 0 (fun x => (x i : ℂ)) := by
  let A : Pt →L[ℝ] ℂ := Complex.ofRealCLM.comp (.proj i)
  change Band S 0 0 A
  refine ⟨fun _ _ => A.contDiff.contDiffAt, ?_⟩
  intro w t _
  cases w using List.reverseRecOn with
  | nil =>
    change FS 0 0 (fun x => (X.cons t x i : ℂ))
    cases i using Fin.cases with
    | zero => simpa using (FS.const t)
    | succ j => simpa using (FS.coord j)
  | append_singleton w j =>
    have h : pd j A = fun _ => A (axis Pt j) := funext fun _ => pd_of j A.hasFDerivAt
    rw [pds_snoc, h]
    by_cases hw : w = []
    · subst w; exact FS.const _
    · exact FS.zero.congr (fun _ => (pds_const_of_ne_nil w hw _).symm)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl
