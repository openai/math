module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TraceDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.FluxVolterraEquation
import OAI.Analysis.HeatKernel.Action
import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicDuhamel
import OAI.Analysis.Volterra.Duhamel
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.HeatKernel OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus OAI.Analysis.Volterra
open scoped OAI.Analysis.NormEstimates

open OAI.Analysis.AsymptoticField.Tropical

open OAI.Analysis.AsymptoticField

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set _root_.MeasureTheory Filter
open scoped Real FastVector Analysis.NormEstimates.FastNormed
open scoped Analysis.Calculus.JetBounds.FastVorticity

namespace VorticityPreparation.LocalizedVorticity.Transport

open Chamber

variable {L K a b t s : ℝ} {ν : ℝ → ℂ}
  {v v' w w' : ℝ → VF} {u : VF} {φ : ℝ → R3 → ℝ}

namespace Replace

/-- Spacetime exponent. -/
structure Weight (K : ℝ) (φ : ℝ → R3 → ℝ) (a b : ℝ) : Prop where
  inc {s t : ℝ} : a ≤ s → s ≤ t → t ≤ b → ∀ x y,
    φ t x - φ s y ≤ K ^ 5 * ((t - s) + dist x y)
  bound : ∃ C, ∀ t ∈ Icc a b, ∀ x, φ t x ≤ C

structure Large (K : ℝ) : Prop where
  big : 2 ^ 100 ≤ K
  gauss : ∀ i : Fin 3, ∀ z : ℂ, 0 < z.re → z ∈ heatSector 4 → ∀ y,
    ‖partialDeriv i (gaussianKernel z) y‖ ≤ K *
      (√z.re ^ 4)⁻¹ * Real.exp (-‖y‖ ^ 2 / (5 * 4 ^ 2 * z.re))

abbrev Short (K : ℝ) := K ^ (-100 : ℝ)

abbrev Viscosity (K : ℝ) (ν : ℝ → ℂ) := Chamber.Near ν univ (K ^ 2)⁻¹ (1 / 2)

abbrev Speed (K : ℝ) (v : ℝ → VF) (a b : ℝ) := ∀ t ∈ Icc a b, SupLe (v t) (K ^ 2)

theorem eventually_large : ∀ᶠ K in atTop, Large K := by
  have hg (i : Fin 3) := norm_iteratedPartialDeriv_gaussianKernel_le
    (𝕜 := ℂ) [i] (by norm_num : (1 : ℝ) ≤ 4)
  choose C hC he using hg
  filter_upwards [eventually_ge_atTop (2 ^ 100 : ℝ),
    eventually_all.mpr fun i => eventually_ge_atTop (C i)]
    with K hK hi
  refine ⟨hK, fun i z hz hs y => (he i hz hs y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hi i) (by positivity))
    (Real.exp_pos _).le

private theorem absorb {d r D α : ℝ} (hb : 2 ^ 100 ≤ K) (hd : 0 ≤ d)
    (hs : d ≤ Short K) (hr : 0 < r) (hrd : r ≤ d) (hD : 0 ≤ D)
    (ha : α ≤ K ^ 5 * (d + D)) :
    Real.exp α * Real.exp (-D ^ 2 / (5 * 4 ^ 2 * r)) ≤
      Real.exp 1 * Real.exp (-D ^ 2 / (4 * (128 * r))) := by
  suffices hp : K ^ 5 * (d + D) + D ^ 2 / (4 * (128 * r)) ≤ D ^ 2 / (5 * 4 ^ 2 * r) + 1 by
    rw [← Real.exp_add, ← Real.exp_add, neg_div, neg_div]
    exact Real.exp_le_exp.mpr (by linarith only [ha, hp])
  pay [hb, hd, hs, hr, hrd, hD]

private theorem re_bound (hb : 2 ^ 100 ≤ K) (hv : Viscosity K ν) (hst : s ≤ t) :
    let r := (Chamber.elapsed ν t s).re
    t - s ≤ 2 * K ^ 2 * r ∧ r ≤ t - s := by
  intro r
  have hm := hv.mono (subset_univ (Icc s t))
  have hd := sub_nonneg.mpr hst
  constructor
  · have h : (t - s) * (2 * K ^ 2)⁻¹ ≤ r :=
      hm.visc.diffusive.lower_elapsed hst (hm.toLower (by pay [hb]) (by pay [hb]))
    pay [hb, hd, h]
  · unfold r
    apply (Complex.re_le_norm _).trans
    apply (norm_le_norm_sub_add _ (((t - s) * (K ^ 2)⁻¹ : ℝ) : ℂ)).trans
    rw [Complex.norm_of_nonneg (by pay [hb, hd])]
    apply (add_le_add_left (hm.norm_elapsed_sub hst) _).trans
    pay [hb, hd]

variable {A B : ℝ} {f g : VF}

/-- One heat step in exponential weight, paying one spatial derivative. -/
private theorem curl_bound (hk : Large K) (hv : Viscosity K ν)
    (hw : Weight K φ a b) (ha : a ≤ s) (hst : s < t) (hb : t ≤ b) (hs : t - s ≤ Short K)
    (hf : MemLp f ⊤ volume) (hg : MemLp g ⊤ volume)
    (h : ∀ y, Real.exp (φ s y) * ‖f y - g y‖ ≤ A) (x : R3) :
    let z := Chamber.elapsed ν t s
    ‖curl (heat z f) x - curl (heat z g) x‖ ≤
      (K ^ 5 * A / Real.exp (φ t x)) * (t - s) ^ (-0.5 : ℝ) := by
  intro z
  let cost := K ^ 4 * (t - s) ^ (-0.5 : ℝ)
  have hc := (hv.mono (subset_univ (Icc s t))).visc.diffusive
  have hp : 0 < RCLike.re z := hc.pos_elapsed hst
  have hd := sub_pos.mpr hst
  let r := 128 * z.re
  have hr : 0 < r := mul_pos (by norm_num) hp

  have envelope (i) (y : R3) : Real.exp (φ t x) * ‖partialDeriv i (gaussianKernel z) y‖ ≤
      cost * gaussianKernel r y * Real.exp (φ s (x - y)) := by
    have hi := hw.inc ha hst.le hb x (x - y)
    rw [dist_eq_norm, sub_sub_cancel] at hi
    obtain ⟨hl, ht⟩ := re_bound hk.big hv hst.le
    have hp' : 0 < z.re := hp
    have he := absorb hk.big hd.le hs hp' ht (norm_nonneg y) hi
    rw [Real.exp_sub] at he
    rw [gaussianKernel_real]
    pay [hk.big, hk.gauss i z hp (hc.elapsed_mem hst.le) y, hp', hd, hl, he,
      Real.pi_pos, Real.pi_le_four, Real.exp_one_lt_three]

  have gradient (i) :
      ‖partialDeriv i (heat z f) x - partialDeriv i (heat z g) x‖ ≤ cost * A / Real.exp (φ t x) := by
    have hi : Integrable (gaussianKernel (d := 3) r) :=
      memLp_one_iff_integrable.mp (memLp_iteratedPartialDeriv_gaussianKernel (z := r) [] hr 1)
    change ‖iteratedPartialDeriv [i] (heat z f) x - iteratedPartialDeriv [i] (heat z g) x‖ ≤ _
    rw [iteratedPartialDeriv_heat hp le_top hf, iteratedPartialDeriv_heat hp le_top hg,
      ← integral_sub (integrable_heat hp le_top hf [i] x) (integrable_heat hp le_top hg [i] x)]
    refine (norm_integral_le_of_norm_le (hi.const_mul (cost * A / Real.exp (φ t x)))
      (.of_forall fun y => ?_)).trans ?_
    · rw [← smul_sub, norm_smul]
      change ‖partialDeriv i (gaussianKernel z) y‖ * _ ≤ _
      pay [hk.big, hd, envelope i y, h (x - y), gaussianKernel_nonneg r y]
    · rw [integral_const_mul, integral_gaussianKernel hr, mul_one]

  rw [curl_op.apply, curl_op.apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => cost * A / Real.exp (φ t x)) ?_).trans ?_
  · intro i _
    rw [← map_sub]
    have coef (p) : ‖curlCoeff (𝕜 := ℂ) i p‖ ≤ ‖p‖ := by
      simpa using norm_cross_le (unitVec i) p
    exact (coef _).trans (gradient i)
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    pay [hk.big, h 0, hd]

private theorem flux_mem (h : Ride L ν v a b u w) (ht : t ∈ Icc a b) :
    MemLp (fun x => cross (v t x) (w t x)) ⊤ volume := by
  have hp := (h.course.reg.slice t ht).bil0 (h.reg.slice t ht) h.course.pos .cross
  exact memLp_top_of_bound hp.1.continuous.aestronglyMeasurable _
    (.of_forall ((perX_infty_iff.mp hp 0).norm_le h.course.pos))

abbrev Source (φ : ℝ → R3 → ℝ) (a b : ℝ) (v v' w : ℝ → VF) (A : ℝ) :=
  ∀ t ∈ Icc a b, ∀ x, Real.exp (φ t x) * ‖v t x - v' t x‖ * ‖w t x‖ ≤ A

private theorem flux_bound (hk : Large K) {α : ℝ} {x y p q : C3}
    (ha : Real.exp α * ‖x - y‖ * ‖p‖ ≤ B) (hs : ‖y‖ ≤ K ^ 2)
    (hd : Real.exp α * ‖p - q‖ ≤ B) :
    Real.exp α * ‖cross x p - cross y q‖ ≤ K ^ 3 * B := by
  have e : cross x p - cross y q = cross (x - y) p + cross y (p - q) := by
    rw [cross_sub_left, cross_sub_right, sub_add_sub_cancel]
  rw [e]
  pay [hk.big, ha, hs, hd, norm_cross_le (x - y) p, norm_cross_le y (p - q)]



/-- One short ride. If the velocity difference costs A in the weighted
source norm, the riding discrepancy costs ≤ A in the weighted output
norm: apply Duhamel, absorbing the drift term using the short duration. -/
private theorem piece [KernelTheory] [Chamber.ExistCore] (hk : Large K) (hv : Viscosity K ν)
    (hφ : Weight K φ a b) (hd : b - a ≤ Short K)
    (h : Ride L ν v a b u w) (h' : Ride L ν v' a b u w')
    (hs : Speed K v' a b) (ha : Source φ a b v v' w A) (x : R3) :
    Real.exp (φ b x) * ‖w b x - w' b x‖ ≤ A := by
  let D : Set ℝ := {m | ∃ t ∈ Icc a b, ∃ y, m = Real.exp (φ t y) * ‖w t y - w' t y‖}
  have hb : BddAbove D := by
    obtain ⟨C, hC⟩ := hφ.bound
    have hr := cxPer_infty_iff.mp (h.reg.sub h'.reg) 0
    obtain ⟨m, hm⟩ := hr.bdd h.course.pos isCompact_Icc
    refine ⟨Real.exp C * m, ?_⟩
    rintro _ ⟨t, ht, y, rfl⟩
    exact mul_le_mul (Real.exp_le_exp.mpr (hC t ht y))
      (((hr.slice t ht).norm_le h.course.pos y).trans (hm t ht))
      (norm_nonneg _) (Real.exp_pos _).le
  let M := sSup D
  have hx : _ ∈ D := ⟨_, h.course.right, x, rfl⟩
  refine (le_csSup hb hx).trans ?_
  by_contra! hM
  have mp : 0 < M := by pay [ha b h.course.right x, hM]
  suffices M ≤ M / 2 by pay [mp, this]
  apply csSup_le ⟨_, hx⟩
  rintro _ ⟨t, ht, y, rfl⟩
  rw [mul_comm, ← le_div_iff₀ (Real.exp_pos _)]
  obtain ⟨f, i⟩ := h.flux.eqn a h.course.left t ht ht.1 y
  obtain ⟨f', i'⟩ := h'.flux.eqn a h.course.left t ht ht.1 y
  rw [f, f', h.start, h'.start, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub i i']
  have hp : (-1 : ℝ) < -0.5 := by norm_num
  refine (norm_integral_le_Ioo ht.1
    (majorant_integrable hp (K ^ 5 * (K ^ 3 * M) / Real.exp (φ t y)) a t t) ?_).trans ?_
  · intro s hs'
    have hs'' : s ∈ Icc a b := ⟨hs'.1.le, hs'.2.le.trans ht.2⟩
    exact curl_bound hk hv hφ hs'.1.le hs'.2 ht.2
      ((sub_le_sub ht.2 hs'.1.le).trans hd)
      (flux_mem h hs'') (flux_mem h' hs'')
      (fun z => flux_bound hk ((ha s hs'' z).trans hM.le) (hs s hs'' z)
        (le_csSup hb ⟨_, hs'', z, rfl⟩)) y
  · rw [integral_majorant hp, cost, show (-0.5 : ℝ) + 1 = 1 / 2 by norm_num]
    pay [mp, hk.big, sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 a), hd]

private theorem chain (hk : Large K) (hab : a ≤ b) (hd : b - a ≤ 1) (p : ℝ → C3)
    (h : ∀ s t, a ≤ s → s ≤ t → t ≤ b → t - s ≤ Short K → dist (p t) (p s) ≤ B) :
    dist (p b) (p a) ≤ K ^ 101 * B := by
  let n := ⌈K ^ 100⌉₊
  have hn : K ^ 100 ≤ (n : ℝ) := Nat.le_ceil _
  have hk' : 0 < K ^ 100 := by pay [hk.big]
  let d := (b - a) / (n : ℝ)
  have hd₀ := sub_nonneg.mpr hab
  have dd : 0 ≤ d ∧ d ≤ Short K := by constructor <;> pay [hk.big, hd₀, hd, hn]
  let t (i : ℕ) := a + i * d
  have mon : Monotone t := by intro i j hij; dsimp only [t]; gcongr
  have l : t 0 = a := by simp [t]
  have r : t n = b := by simp [t, d, mul_div_cancel₀ _ (hk'.trans_le hn).ne']
  rw [dist_comm, ← l, ← r]
  refine (dist_le_range_sum_of_dist_le (f := fun i => p (t i)) n (d := fun _ => B) ?_).trans ?_
  · intro i hi
    rw [dist_comm]
    refine h _ _ (l ▸ mon (Nat.zero_le i)) (mon (Nat.le_succ i)) (r ▸ mon hi) ?_
    simpa [t, add_mul, add_assoc] using dd.2
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    pay [h a a le_rfl le_rfl hab (by simpa using dd.1.trans dd.2), hk.big,
      Nat.ceil_lt_add_one hk'.le]

/-- Change drifts by telescoping. For each discrepancy made at time t,
only pay for its evolution to the target `(b,x)` — through the hypothesis
`read`. -/
theorem compare [KernelTheory] [Chamber.ViscousTheory] (hk : Large K) (hv : Viscosity K ν)
    (hφ : Weight K φ a b) (hd : b - a ≤ 1)
    (h : Ride L ν v a b u w) (h' : Ride L ν v' a b u w')
    (hs : Speed K v' a b) (ha : Source φ a b v v' w A) (x : R3)
    (read : ∀ t ∈ Icc a b, ∀ f z, Ride L ν v' t b f z →
      (∀ y, Real.exp (φ t y) * ‖f y‖ ≤ A) → ‖z b x‖ ≤ B) :
    ‖w b x - w' b x‖ ≤ K ^ 101 * B := by
  let p t := move L ν v' t (w t)
  have hr t (ht : t ∈ Icc a b) : Ride L ν v' t b (w t) (p t) :=
    (h'.course.mono ht.1 ht.2 le_rfl).ride (h.slice ht)
  have he : w' b = p a b :=
    (h'.eq_move h.course.right).trans
      (congrArg (fun f => move L ν v' a f b) h.start.symm)
  rw [← dist_eq_norm, he, ← (hr b h.course.right).start]
  refine chain hk h.course.le hd (fun t => p t b x) ?_
  intro s t has hst htb ht
  have s0 := hr s ⟨has, hst.trans htb⟩
  have ht' : t ∈ Icc a b := ⟨has.trans hst, htb⟩
  have t0 := hr t ht'
  rw [dist_eq_norm]
  have rd := read t ht' _ _ (t0.sub (s0.mono hst htb le_rfl))
  simp only [Pi.sub_apply] at rd
  apply rd
  have sub := Icc_subset_Icc has htb
  exact piece hk hv
    ⟨fun a1 a2 a3 => hφ.inc (has.trans a1) a2 (a3.trans htb),
      hφ.bound.imp fun _ hh _ hm => hh _ (sub hm)⟩ ht
    (h.mono has hst htb) (s0.prefix' ⟨hst, htb⟩)
    (fun _ hm => hs _ (sub hm))
    (fun _ hm => ha _ (sub hm))

/-- No weight needed if just using passive gain to control the readout. -/
theorem uniform [KernelTheory] [Chamber.ViscousTheory] (hk : Large K) (hv : Viscosity K ν)
    (hd : b - a ≤ 1) (h : Ride L ν v a b u w) (h' : Ride L ν v' a b u w')
    (hs : Speed K v' a b)
    (ha : ∀ t ∈ Icc a b, ∀ y, ‖v t y - v' t y‖ * ‖w t y‖ ≤ A)
    (hg : Gain L ν v' a b B) :
    SupLe (w b - w' b) (K ^ 101 * (B * A)) := by
  have hφ : Weight K (fun _ _ => 0) a b :=
    ⟨fun _ hst _ x y => by pay [hk.big, sub_nonneg.mpr hst, sub_self (0 : ℝ)],
      0, fun _ _ _ => le_rfl⟩
  exact fun x => compare hk hv hφ hd h h' hs (A := A)
    (fun t ht y => by simpa using ha t ht y) x
    fun _ ht _ _ hz hf => hg.bound ht.1 ht.2 le_rfl hz.toAdvects
      (hz.start ▸ fun y => by simpa using hf y) x

end Replace

end VorticityPreparation.LocalizedVorticity.Transport

end

end OAI.MathematicalPhysics.NavierStokes
