module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Tail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Numbers
public import Mathlib.Analysis.Meromorphic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Reflection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Interpolation of positive samples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open _root_.CategoryTheory CategoryTheory Common P4 P5 P3.Potential
open Filter Set MeasureTheory
open Chart Real

variable {B : Basin} {Y : Primary} {E : Euler Nat.Primes} {S : Finset Nat.Primes}
  {σ : ℝ} {P : ℂ → ℝ}

lemma section_atomic (B : Basin) (hs : Guarded S) (hy : Entry S Y) :
    Atomic (sectionPotential B S hs Y hy) :=
  (sectionPotential_sparse ..).1

lemma section_tail (B : Basin) (hs : Guarded S) (hy : Entry S Y) :
    Tail (sectionPotential B S hs Y hy) := by
  apply Tail.normalized (sectionPotential_series B S hs Y hy).normalized
    (Eventually.of_forall (fun _ => reflection ..))
  obtain ⟨_,hΔ,h⟩ := harmonicity B (fun _ : Unit => Y) (fun _ => S)
    (fun _ => hs) (fun _ => hy)
  obtain ⟨s,_,hsub⟩ := hΔ.right
  filter_upwards [eventually_ge_atTop s] with t ht using
    (h ()).mono ((region_anti ht).trans hsub)

def IsDiscrepancy (f : ℂ → ℝ) : Prop :=
  ∃ (B : Basin) (Y : Primary) (S : Finset Nat.Primes) (hs : Guarded S) (hy : Entry S Y)
    (E : Euler Nat.Primes) (L : ℂ → ℂ) (σ a : ℝ),
    E.Good σ ∧ E.IsReal ∧ MeromorphicOn L (region (1/2)) ∧
    EqOn L E.L (region (1/2) ∩ {z | a < z.re}) ∧
    f = (fun z => log ‖L z‖) - (2⁻¹:ℝ) • sectionPotential B S hs Y hy

lemma IsDiscrepancy.conditions {f} (hf : IsDiscrepancy f) :
    AtomicOn f (region (1/2)) ∧ Tail f := by
  obtain ⟨B,Y,S,hs,hy,E,L,σ,a,h,hr,hm,he,rfl⟩ := hf
  refine ⟨(atomicOn_log_norm hm).sub (((section_atomic B hs hy).smul _).mono (subset_univ _)),
    Tail.sub ?_ ((section_tail B hs hy).smul _)⟩
  apply (Tail.euler h hr).congr
  filter_upwards [eventually_half a,eventually_ge_atTop (1/2:ℝ)] with s hs hs'
  exact .of_eqOn (isOpen_region (by linarith : 0 ≤ s)) (fun z hz =>
    by rw [he ⟨region_anti hs' hz,hs hz⟩])

open scoped Topology in
theorem sampling {I : Type*} [Fintype I] (r : I → ℝ) (g : I → ℂ → ℝ)
    (h : ∀ i, IsDiscrepancy (g i)) :
    let f := ∑ i, r i • g i
    (∀ᶠ s in atTop, HasHarmonicRep f (region s)) ∧
    Tendsto (fun x : ℝ => regular f x) atTop (𝓝 0) ∧
    (∀ (a b : ℝ), 0 < b → (∀ᶠ n : ℕ in atTop, regular f ((a+b*n:ℝ):ℂ) = 0) →
      AEOn f 0 (region (1/2))) := by
  intro f
  have hf : Tail f := Tail.sum fun i _ => (h i).conditions.2.smul _
  have hat : AtomicOn f (region (1/2)) := AtomicOn.sum fun i _ => (h i).conditions.1.smul _
  exact ⟨hf.good,hf.decay,fun _ _ hb he => hf.unique (isOpen_region (by norm_num))
    (isPathConnected_region (by norm_num)).isConnected.isPreconnected
    ((eventually_ge_atTop _).mono (fun _ ht => region_anti ht)) hat hb he⟩


namespace Restores

lemma atomic (h : Restores B S Y E σ P) : Atomic P := by
  obtain ⟨hs,hy,he⟩ := h.picks
  exact (atomic_restore (section_atomic B hs hy) _ _).congr isOpen_univ
    (ae_restrict_of_ae he)

lemma tail (h : Restores B S Y E σ P) : Tail P := by
  obtain ⟨hs,hy,he⟩ := h.picks
  exact ((section_tail B hs hy).restore h.good h.real _).congr
    (Eventually.of_forall (fun _ => ae_restrict_of_ae he))

lemma right (h : Restores B S Y E σ P) {n : ℕ} (hn : 0 < n) :
    σ+1 < (n:ℂ).re := by
  rw [Complex.natCast_re]
  linarith [h.neg, show (1:ℝ) ≤ n by exact_mod_cast hn]


lemma ratio_pos (h : Restores B S Y E σ P) {n : ℕ} (hn : 0 < n) :
    0 < ratio P E n :=
  div_pos (norm_pos_iff.mpr (h.good.L_ne_zero (h.right hn))) (exp_pos _)

open scoped Topology in
lemma ratio_tendsto (h : Restores B S Y E σ P) :
    Tendsto (ratio P E) atTop (𝓝 1) := by
  have hl := (h.good.tendsto_L_real.comp tendsto_natCast_atTop_atTop).norm
  have hp := h.tail.decay.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using! hl.div hp.rexp (exp_ne_zero _)

lemma ratio_eq_one (h : Restores B S Y E σ P) (hr : Realizes P E.L (σ+1))
    {n : ℕ} (hn : 0 < n) :
    ratio P E n = 1 := by
  rw [ratio,div_eq_one_iff_eq (exp_ne_zero _),hr.regular_eq (h.right hn),
    exp_log (norm_pos_iff.mpr (h.good.L_ne_zero (h.right hn)))]

/-- If the positive sample ratios have bounded denominator on some
progression, then the restored potential matches the Euler product on
the half-plane of absolute convergence. -/
theorem realizes (h : Restores B S Y E σ P) (hd : BoundedDenom (ratio P E)) :
    Realizes P E.L (σ+1) := by
  refine ⟨h.atomic, ?_, h.good.analyticOnNhd_L, fun _ hz => h.good.L_ne_zero hz⟩
  obtain ⟨a,b,hb,he⟩ := hd.progression h.ratio_tendsto
  let Q (z : ℂ) := log ‖E.L z‖
  have hQ : AtomicOn Q {z | σ+1 < z.re} :=
    atomicOn_log_norm fun z hz => (h.good.analyticAt_L hz).meromorphicAt
  have ht : Tail (Q-P) := (Tail.euler h.good h.real).sub h.tail
  have hz : AEOn (Q-P) 0 {z | σ+1 < z.re} := by
    refine ht.unique (isOpen_half _)
      (isPathConnected_half _).isConnected.isPreconnected (eventually_half _)
      (hQ.sub (h.atomic.mono (subset_univ _)))
      (a := a) (b := b) (by positivity) ?_
    filter_upwards [he,eventually_gt_atTop 0] with n he hn
    have hr := h.right (n := a + b*n) (by positivity)
    have hq : regular Q (a + b*n : ℕ) = _ :=
      regular_log_norm_of_ne (h.good.analyticAt_L hr) (h.good.L_ne_zero hr)

    rw [ratio,div_eq_one_iff_eq (exp_ne_zero _)] at he
    rw [show (((a:ℝ) + b*n : ℝ):ℂ) = (a + b*n : ℕ) by push_cast; rfl,
      (hQ _ hr).regular_sub (h.atomic.at_point _), hq, he, log_exp, sub_self]
  filter_upwards [hz] with z he using (sub_eq_zero.mp he).symm

end Restores

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
