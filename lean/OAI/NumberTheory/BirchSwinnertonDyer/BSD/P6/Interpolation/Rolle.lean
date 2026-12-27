module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Unique.Gradient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Blaschke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.ChartDomain
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniqueness from samples by Rolle
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open InnerProductSpace Chart P5.Unique
open scoped Topology ComplexConjugate


lemma eventually_ray {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ x : ℝ in atTop, (x:ℂ) ∈ region s := by
  filter_upwards [eventually_closedBall_subset hs zero_lt_one] with x h
  exact h (by simp)

private lemma preimage_ray {s x : ℝ} (hs : 0 ≤ s)
    (hx : (x:ℂ) ∈ region (s+3)) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ x+1 ∧ phi (t + ((s+2:ℝ):ℂ)) = x := by
  obtain ⟨z, hz : s+3 < z.re, he⟩ := hx
  have hc : (z.re:ℂ) = z :=
    Complex.conj_eq_iff_re.mp (injOn_phi (a := s+3) (by positivity)
      (show s+3 < (conj z).re from hz) hz (by rw [phi_conj (by linarith), he, Complex.conj_ofReal]))
  have := re_phi_lower z
  rw [he, Complex.ofReal_re] at this
  exact ⟨_, by linarith, by linarith,
    show phi (((z.re - (s+2):ℝ):ℂ) + _) = _ by rw [Complex.ofReal_sub,sub_add_cancel,hc,he]⟩

variable {h : ℂ → ℝ} {U : Set ℂ} {s a b : ℝ}

private lemma rolle (ho : IsOpen U) (hd : ∀ z ∈ U, DifferentiableAt ℝ h z)
    (hr : ∀ z ∈ U, h (conj z) = h z)
    (hab : a < b) (hU : ∀ x ∈ Icc a b, (x:ℂ) ∈ U) (he : h a = h b) :
    ∃ x ∈ Ioo a b, grad h x = 0 := by
  have hd' (x) (hx : x ∈ Icc a b) :
      HasDerivAt (h ∘ (↑) : ℝ → ℝ) (fderiv ℝ h x 1) x :=
    (hd _ (hU x hx)).hasFDerivAt.comp_hasDerivAt _ (Complex.ofRealCLM.hasDerivAt)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_zero hab
    (fun x hx => (hd' x hx).continuousAt.continuousWithinAt) he
    (fun x hx => hd' x (Ioo_subset_Icc_self hx))
  have hx' := hU _ (Ioo_subset_Icc_self hx)
  have hdx := (hd _ hx').hasFDerivAt
  have hdc : HasFDerivAt h (fderiv ℝ h x) (Complex.conjCLE x) := by simpa
  have := hdx.unique ((hdc.comp _ Complex.conjCLE.hasFDerivAt).congr_of_eventuallyEq
    ((ho.eventually_mem hx').mono fun z hz => (hr z hz).symm))
  have := DFunLike.congr_fun this Complex.I
  simp at this
  refine ⟨x,hx,?_⟩
  rw [grad, he, show fderiv ℝ h x Complex.I = 0 by linarith]
  simp

lemma progression_tendsto (hb : 0 < b) (a : ℝ) :
    Tendsto (fun n : ℕ => a + b*n) atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hb)

/-- Uniqueness of a harmonic function on a right chart, of
polynomial growth, by samples on an infinite progression. -/
lemma uniqueness (hs : 0 ≤ s) (hh : HarmonicOnNhd h (region s))
    (hr : ∀ z ∈ region s, h (conj z) = h z)
    (growth : UnitGrowth h (region s))
    (hb : 0 < b) (he : ∀ᶠ n : ℕ in atTop, h ((a + b*n : ℝ) : ℂ) = 0) :
    EqOn h 0 (region s) := by
  have hd : ∀ z ∈ region s, DifferentiableAt ℝ h z :=
    fun z hz => (hh z hz).1.differentiableAt (by norm_num)
  let u (n : ℕ) := a + b*n
  have hu : StrictMono u := fun _ _ e =>
    add_lt_add_right (mul_lt_mul_of_pos_left (by exact_mod_cast e) hb) _
  have hu' : Tendsto u atTop atTop := progression_tendsto hb a
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hu'.eventually (eventually_forall_ge_atTop.mpr (eventually_ray (s := s+3) (by positivity)))).and he)

  have sub : region (s+3) ⊆ region s := region_anti (by linarith)
  choose x hx hg using fun n : ℕ => rolle (isOpen_region hs) hd hr
    (hu (Nat.lt_succ_self (N+n)))
    (fun _ he => sub ((hN _ (by omega)).1 _ he.1))
    ((hN _ (by omega)).2.trans (hN _ (by omega)).2.symm)
  have hm : StrictMono x := strictMono_nat_of_lt_succ fun n =>
    (hx n).2.trans (hx (n+1)).1
  choose t ht ht' hφ using fun n => preimage_ray hs ((hN _ (by omega)).1 _ (hx n).1.le)
  have hi : Function.Injective t := fun n m e => hm.injective
    (Complex.ofReal_injective (by rw [← hφ, ← hφ, e]))
  have hb' n : t n ≤ (|u N| + 1 + b) * (n + 1:ℝ) := by
    have heq : u (N+n+1) = u N + b*(n+1:ℝ) := by unfold u; push_cast; ring
    linarith [ht' n, (hx n).2, le_abs_self (u N), show 0 ≤ (|u N|+1) * n by positivity]
  obtain ⟨c,hc⟩ := constant_of_pull hs hh growth (fun g M _ _ _ ha hbnd _ hgz => by
    exact fun z hz => half_unique ha hbnd hi ht hb'
      (fun n => hgz _ ((congrArg _ (hφ n)).trans (hg n))) hz)
  have hcz := hc (sub ((hN N le_rfl).1 _ le_rfl))
  exact fun z hz => (hc hz).trans (hcz.symm.trans (hN N le_rfl).2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
