module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Master.PhasesForKStage
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.VectorCalculus.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spectral palette and basis (Paper III, minting carriers)
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Split carrier palette and indexing

As in RM.p, use a rectangular harmonic box as palette; carriers indexed
by their multi-angle harmonics, even after taking sums. The `Master` gap
estimate in Col lifts directly to separation on representatives.
-/

namespace PressureFeedback.FourierSynthesis

open Analysis.AsymptoticField VortexLayer Filter
open scoped FastCol

abbrev Plane := Fin 19
abbrev Wave := Plane → ℤ

variable [Scale] [p : Params]

abbrev fee (q : ℚ) (i : ℕ) := scalePower (p.B q) i

def pitch : RepresentativeSequence (Plane → ℝ) := reprSeq FinalInsertion.Master.freq

lemma pitch_represents : Represents pitch FinalInsertion.Master.freq := represents_reprSeq _

variable (i : ℕ)

def span (j : Plane) : ℝ :=
  if j = 18 then 1
  else if j = 17 then fee 769 i
  else scalePower (0.9802 * p.B 800) i

def cost (j : Plane) : ℝ :=
  if j = 17 ∨ j = 18 then p.B 795.1 else 0.981 * p.B 800

abbrev span' (j : Plane) := scalePower (cost j) i

/-- Own read budget and the larger one after forming sums. -/
def Admit (t : Wave) : Prop := ∀ j, |(t j : ℝ)| ≤ span i j

def Robust (t : Wave) : Prop := ∀ j, |(t j : ℝ)| ≤ span' i j

def freq (t : Wave) : ℝ :=
  2 * Real.pi * ∑ j, (t j : ℝ) * pitch i j

def index (a : ℝ) : Wave :=
  Classical.epsilon fun t => Robust i t ∧ a = freq i t

def integerBox (r : Plane → ℝ) : Finset Wave :=
  Fintype.piFinset (fun j => Finset.Icc (-⌊r j⌋) ⌊r j⌋)

def spectrum : Carriers where
  base := (integerBox (span i)).image (freq i)
  probe a := index i a 18

structure Clear : Prop where
  freq_le {t} : Robust i t → |freq i t| ≤ fee 860 i
  freq_gap {t u} : Robust i t → Robust i u → t ≠ u →
    fee 800 i ^ 3 ≤ |freq i t - freq i u|

variable {i}

omit p in
lemma represents_turn : Represents (fun _ => 2 * Real.pi) (2 * cpi) :=
  (Represents.ofNat 2).mul represents_cpi

lemma freq_represents {t : RepresentativeSequence Wave}
    {m : Plane → 𝓡} (hm : ∀ j, RepInt (fun i => t i j) (m j)) :
    Represents (fun i => freq i (t i)) (2 * cpi * (m ⬝ᵥ FinalInsertion.Master.freq)) :=
  represents_turn.mul (Represents.sum (fun j => Represents.mul (hm j) (pitch_represents j)) _)

lemma lift_wave {t : RepresentativeSequence Wave} (ht : Ev i, Robust i (t i)) :
    ∃ m : Plane → 𝓡, (∀ j, RepInt (fun i => t i j) (m j)) ∧
      ∀ j, ‖m j‖ ≤ Real.exp (cost j) := by
  have g (j : Plane) : (fun i => (t i j : ℝ)) ≼ scalePower (cost j) :=
    Growth.of_le_scalePower (ht.mono fun _ h => h j)
  choose m hm using fun j => (poly_iff_represents (X := 𝓡)).mp (g j).polyGrowth
  exact ⟨m, hm, fun j => (hm j).norm_le_exp_iff.mpr (g j)⟩

lemma clear_ev [Separated p] [FinalInsertion.Master.Law] : Ev i, Clear i := by
  have ord := FinalInsertion.Master.Law.order
  refine holds_mp ?_ (holds_mp ?_ (holds_of_all fun _ => Clear.mk))
  · refine holds_all.mpr fun t => holds_all.mpr fun u =>
      holds_imp.mpr fun ht => holds_imp.mpr fun hu => holds_imp.mpr fun ne => ?_
    obtain ⟨m, hm, cm⟩ := lift_wave ht
    obtain ⟨n, hn, cn⟩ := lift_wave hu
    have d : m ≠ n := by
      rintro rfl
      obtain ⟨i, e, h⟩ := (ne.and (eventually_all.mpr fun j =>
        ((hm j).eq_iff (hn j)).mp rfl)).exists
      exact e (funext h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp d
    have sub (k) : (m - n) k ∈ cInt :=
      cInt.sub_mem (hm k).mem (hn k).mem
    have big := ord.pair (m - n) sub (fun k => by
      rw [Pi.sub_apply]
      refine (show ‖m k - n k‖ ≤ Real.exp (cost k) by trop [cm k, cn k]).trans ?_
      unfold cost FinalInsertion.Master.ceiling
      split_ifs with a b c
      · trop []
      · trop []
      · change ¬ (k = (17 : Fin 19) ∨ k = 18) at a
        change (17 : Fin 19) ≤ k at c
        exfalso
        omega
      · trop []) j
    have unit := one_le_norm_int (sub j) (sub_ne_zero.mpr hj)
    have gap : cpowN (p.B 800) ^ 3 <
        |2 * cpi * (m ⬝ᵥ FinalInsertion.Master.freq) - 2 *
          cpi * (n ⬝ᵥ FinalInsertion.Master.freq)| := by
      rw [← mul_sub, ← sub_dotProduct]
      apply col_lt (abs_nonneg _)
      rw [norm_abs_eq_norm]
      trop [big, unit, ord.lo j, norm_cpi]
    exact (((represents_cpowN _).pow 3).lt
      ((freq_represents hm).sub (freq_represents hn)).abs gap).mono
      fun _ h => h.le
  · refine holds_all.mpr fun t => holds_imp.mpr fun ht => ?_
    obtain ⟨m, hm, cm⟩ := lift_wave ht
    have h : ‖m ⬝ᵥ FinalInsertion.Master.freq‖ ≤ Real.exp (p.B 850) := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      · positivity
      · intro j _
        have c := cm j
        unfold cost at c
        split at c <;> trop [c, ord.hi j]
    exact ((freq_represents hm).eventually_lt (r := p.B 860)
      (by trop [h, norm_cpi])).mono fun _ h => h.le

omit p [Scale] in
lemma mem_box (r : Plane → ℝ) (t : Wave) :
    t ∈ integerBox r ↔ ∀ j, |(t j : ℝ)| ≤ r j := by
  simp only [integerBox, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
  simp only [Int.le_floor, Int.cast_abs]

/-! ### Adding carrier frequencies -/

variable {t u : Wave} {m n : ℕ} {a : ℝ}

lemma freq_neg (t : Wave) : freq i (-t) = -freq i t := by simp [freq]

lemma freq_add (t u : Wave) : freq i (t + u) = freq i t + freq i u := by
  simp [freq, mul_add, add_mul, Finset.sum_add_distrib]

lemma span_nn (j : Plane) : 0 ≤ span i j := by
  unfold span
  split_ifs
  · exact zero_le_one
  all_goals exact (scalePower_pos ..).le

lemma admit_zero : Admit i 0 := by
  intro j
  simpa using span_nn (i := i) j

lemma Admit.mem (ht : Admit i t) :
    freq i t ∈ (spectrum i).base :=
  Finset.mem_image_of_mem _ ((mem_box _ _).mpr ht)

lemma exists_admit (ha : a ∈ (spectrum i).base) :
    ∃ t, Admit i t ∧ a = freq i t := by
  obtain ⟨t, ht, e⟩ := Finset.mem_image.mp ha
  exact ⟨_, (mem_box _ _).mp ht, e.symm⟩

/-- Budget for a sum of `n` carriers. -/
def Fits (i n : ℕ) (t : Wave) : Prop :=
  ∀ j, |(t j : ℝ)| ≤ n * span i j

lemma Fits.add (ht : Fits i n t) (hu : Fits i m u) :
    Fits i (n + m) (t + u) := by
  intro j
  rw [Pi.add_apply, Int.cast_add, Nat.cast_add, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht j) (hu j))

lemma exists_fits (ha : a ∈ (spectrum i).sums n) :
    ∃ t, Fits i n t ∧ a = freq i t := by
  refine (spectrum i).sums_induction
    (motive := fun n a => ∃ t, Fits i n t ∧ a = freq i t) ?_ ?_ ha
  · exact ⟨0, fun j => by simp, by simp [freq]⟩
  rintro l x y _ hy ⟨t, ht, rfl⟩
  obtain ⟨u, hu, rfl⟩ := exists_admit hy
  have : Fits i 1 u := fun j => by simpa using hu j
  exact ⟨_, ht.add this, (freq_add _ _).symm⟩

/-! ### Verifying the carrier estimates and indexing -/

variable [sep : Separated p] [fund : Funded i]
include sep fund

lemma span_mul (j : Plane) :
    (fee 795 i + 1) * span i j ≤ span' i j := by
  unfold span span' cost
  split_ifs <;> first | contradiction | bank [] | aesop

lemma span_le (j : Plane) : span i j ≤ span' i j :=
  (le_mul_of_one_le_left (span_nn j) (le_add_of_nonneg_left (by bank []))).trans
    (span_mul j)

omit fund in
lemma span'_le (j : Plane) : span' i j ≤ fee 800 i := by
  unfold span' cost
  split <;> exact scalePower_mono (by separate) i

lemma Admit.robust (ht : Admit i t) : Robust i t := fun j =>
  (ht j).trans (span_le j)

lemma Fits.robust (ht : Fits i n t) (hn : (n : ℝ) ≤ fee 795 i + 1) :
    Robust i t := fun j =>
  ((ht j).trans (mul_le_mul_of_nonneg_right hn (span_nn j))).trans (span_mul j)

lemma exists_robust (hn : (n : ℝ) ≤ fee 795 i + 1)
    (ha : a ∈ (spectrum i).sums n) : ∃ t, Robust i t ∧ a = freq i t := by
  obtain ⟨t, ht, rfl⟩ := exists_fits ha
  exact ⟨_, ht.robust hn, rfl⟩

lemma card_box : ((integerBox (span' i)).card : ℝ) ≤ fee 860 i := by
  rw [integerBox, Fintype.card_piFinset, Nat.cast_prod]
  apply le_trans (b := ∏ _ : Plane, fee 801 i)
  · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
    let a := span' i j
    have ha : 0 ≤ ⌊a⌋ := Int.floor_nonneg.mpr ((span_nn j).trans (span_le j))
    have hn := Int.card_Icc_of_le (-⌊a⌋) ⌊a⌋ (by omega)
    have hn' : ((Finset.Icc (-⌊a⌋) ⌊a⌋).card : ℝ) = ⌊a⌋ + 1 + (⌊a⌋ : ℝ) := by
      rw [sub_neg_eq_add] at hn
      exact_mod_cast hn
    rw [hn']
    bank [(Int.floor_le a).trans (span'_le j)]
  · rw [Finset.prod_const, Finset.card_univ]
    simp only [Plane, Fintype.card_fin]
    bank []

namespace Clear
variable (h : Clear i)
include h

omit sep fund in
lemma index_freq (ht : Robust i t) : index i (freq i t) = t := by
  let a := index i (freq i t)
  have ha : Robust i a ∧ freq i t = freq i a :=
    Classical.epsilon_spec (p := fun u => Robust i u ∧ freq i t = freq i u) ⟨_, ht, rfl⟩
  by_contra e
  have hm := h.freq_gap ht ha.1 (Ne.symm e)
  rw [ha.2, sub_self, abs_zero] at hm
  exact hm.not_gt (pow_pos (scalePower_pos ..) _)

lemma index_zero : index i 0 = 0 := by
  simpa [freq] using h.index_freq admit_zero.robust

omit sep fund in
lemma probe_freq (ht : Robust i t) :
    (spectrum i).probe (freq i t) = t 18 :=
  congrFun (h.index_freq ht) 18

lemma carrierOK (hn : (n : ℝ) ≤ fee 795 i + 1) :
    CarrierOK (spectrum i) (fee 800 i) (fee 860 i) n where
  zero_mem := by simpa [freq] using (admit_zero (i := i)).mem
  neg_mem ha := by
    obtain ⟨t, ht, rfl⟩ := exists_admit ha
    have : Admit i (-t) := fun j => by simpa using ht j
    simpa only [freq_neg] using this.mem
  freq _ ha := by
    obtain ⟨_, ht, rfl⟩ := exists_admit ha
    exact h.freq_le ht.robust
  card := by
    apply le_trans _ card_box
    norm_cast
    apply le_trans _ (Finset.card_image_le (f := freq i))
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨_, ht, rfl⟩ := exists_robust hn ha
    exact Finset.mem_image_of_mem _ ((mem_box _ _).mpr ht)
  gap_base ha hb ne := by
    obtain ⟨_, ht, rfl⟩ := exists_admit ha
    obtain ⟨_, hu, rfl⟩ := exists_admit hb
    exact h.freq_gap ht.robust hu.robust (fun e => ne (congrArg _ e))
  gap ha hb ne := by
    obtain ⟨_, ht, rfl⟩ := exists_robust hn ha
    obtain ⟨_, hu, rfl⟩ := exists_robust hn hb
    exact le_trans (by bank []) (h.freq_gap ht hu (fun e => ne (congrArg _ e)))
  probe_base ha := by
    obtain ⟨t, ht, rfl⟩ := exists_admit ha
    rw [h.probe_freq ht.robust]
    have he := ht 18
    rw [span, ite_eq_left rfl] at he
    exact_mod_cast he
  probe_zero := congrFun h.index_zero 18
  probe_neg ha := by
    obtain ⟨t, ht, rfl⟩ := exists_robust hn ha
    have hm : Robust i (-t) := fun j => by simpa using ht j
    rw [← freq_neg, h.probe_freq ht, h.probe_freq hm, Pi.neg_apply]
  probe_add le ha hb := by
    have le' (m : ℕ) (hm : m ≤ n) : (m : ℝ) ≤ fee 795 i + 1 :=
      le_trans (by exact_mod_cast hm) hn
    obtain ⟨_, ht, rfl⟩ := exists_fits ha
    obtain ⟨_, hu, rfl⟩ := exists_fits hb
    rw [← freq_add, h.probe_freq ((ht.add hu).robust (le' _ le)),
      h.probe_freq (ht.robust (le' _ (by omega))), h.probe_freq (hu.robust (le' _ (by omega)))]
    rfl

end Clear
end PressureFeedback.FourierSynthesis

/-!
## Spectral mint basis functions on real split space

A tensor product of exponentials at a spatial frequency, with
Gevrey horizontal room cutoffs. Eventually used with spatial
periods chosen to ensure no ambiguity via aliasing (except the
desired longitudinal period).
-/

namespace PressureFeedback.FourierSynthesis

open Analysis.AsymptoticField VortexLayer
open scoped ContDiff FastNormed FastVector

abbrev Ax := Fin 3 ⊕ Plane

def center {R : Type} [Field R] (w : R) (b : Bool) := if b then 4 * w else 0

def shutter (w c x : ℝ) : ℝ := cutBall c (0.9 * w) w x

def mask (w : ℝ) (b : Bool) (x : R3) : ℝ :=
  shutter w (center w b) (x 0) * shutter w 0 (x 1)

def tone (v x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑((2 * Real.pi * v) * x))

def basis (w : ℝ) (b : Bool) (v : Fin 3 → ℝ) (x : R3) : ℂ :=
  mask w b x * (tone (v 0) (x 0) * tone (v 1) (x 1) * tone (v 2) (x 2))

variable {w per : ℝ} {b : Bool} {v : Fin 3 → ℝ}

lemma mask_unit (w : ℝ) (b : Bool) (x : R3) : |mask w b x| ≤ 1 := by
  have aux (c x : ℝ) : |shutter w c x| ≤ 1 := by
    rw [shutter, abs_of_nonneg cutBall_nonneg]
    exact cutBall_le_one
  rw [mask, abs_mul]
  exact ProductBound.le_one (aux _ _) (abs_nonneg _) (aux _ _)

lemma mask_on (hw : 0 < w) {x : R3} (h₀ : |x 0 - center w b| ≤ 0.9 * w)
    (h₁ : |x 1| ≤ 0.9 * w) : mask w b x = 1 := by
  have e : 0.9 * w < w := by linarith
  rw [mask, shutter, shutter, cutBall_one e (by rwa [Real.dist_eq]),
    cutBall_one e (by rwa [Real.dist_eq, sub_zero]), one_mul]

lemma mask_room (hw : 0 < w) {x : R3} (hx : mask w b x ≠ 0) :
    |x 0 - center w b| ≤ w ∧ |x 1| ≤ w := by
  have e : 0.9 * w < w := by linarith
  rw [mask, shutter, shutter, ne_eq, mul_eq_zero, not_or] at hx
  constructor
  · exact le_of_not_ge fun h => hx.1 (cutBall_zero (by positivity) e (by rwa [Real.dist_eq]))
  · exact le_of_not_ge fun h => hx.2 (cutBall_zero (by positivity) e
      (by rwa [Real.dist_eq, sub_zero]))

lemma tone_unit (v x : ℝ) : ‖tone v x‖ = 1 := by
  rw [tone, Complex.norm_exp, Complex.mul_re]
  simp

lemma basis_periodic (w : ℝ) (b : Bool) (n : ℤ) (h : v 2 * per = n) :
    Function.Periodic (basis w b v) (per • ez) := by
  intro x
  have h₁ : tone (v 2) (x 2 + per) = tone (v 2) (x 2) := by
    have e : Complex.I * ↑(2 * Real.pi * v 2 * per) = n * (2 * Real.pi * Complex.I) := by
      rw [mul_assoc (2 * Real.pi), h]
      push_cast
      ring
    rw [tone, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add, e,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, tone]
  simp [basis, mask, h₁]

section
variable {d : ℕ} {r : ℝ}

private lemma tone_coord (hr : 0 ≤ r) {v : ℝ} (hv : |2 * Real.pi * v| * r ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (j : Fin d) :
    JetBoundAt k 2 r (fun y => tone v (y j)) x 3 := by
  refine (jetAt_wave (EuclideanSpace.proj j) ?_).weaken Real.exp_one_lt_three.le
  rw [max_eq_right hr, ← mul_assoc]
  exact ProductBound.le_one hv (norm_nonneg _) (norm_euc_proj_le _)

private lemma shutter_pair (hr : 0 ≤ r) (hr' : r ≤ 1) (hw : 100000 ≤ w)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (j l : Fin d) (c : ℝ) :
    JetBoundAt k 2 r (fun y => (↑(shutter w c (y j) * shutter w 0 (y l)) : ℂ))
      x (36 * 36) := by
  have each (j : Fin d) (c : ℝ) :
      JetBoundAt k 2 r (fun y => shutter w c (y j)) x 36 :=
    (jetAt_cutBall (by linarith) (by linarith)).precomp (EuclideanSpace.proj j)
      ((mul_le_of_le_one_left hr (norm_euc_proj_le _)).trans (by linarith))
  apply ((each j c).mul (each l 0)).map_of_le_one Complex.ofRealCLM
  exact Complex.ofRealCLM.opNorm_le_bound zero_le_one fun _ => by simp

end

variable [Scale] [p : Params] {i : ℕ}

def widthX (i : ℕ) := fee 800 i ^ (-0.98051 : ℝ)
def widthAll (i : ℕ) := (fee 857 i)⁻¹

def rate (i : ℕ) (j : Fin 3) :=
  if j = 2 then fee 856 i else scalePower (0.9802 * p.B 800) i

/-- We track both wide horizontal and narrow full spatial jets.
From the latter we need smoothness and a rough but uniform mixed
bound at order sufficient for Ascent. -/
structure PairJet (i : ℕ) (f : R3 → ℂ) (C : ℝ) : Prop where
  hor (z : ℝ) (y : R2) (k : ℕ) :
    JetBoundAt k 2 (widthX i) (fun y => f (put y z)) y C
  full (x : R3) (k : ℕ) : JetBoundAt k 2 (widthAll i) f x C

lemma basis_pair [sep : Separated p] [fund : Funded i] (hw : 100000 ≤ w)
    (b : Bool) (hv : ∀ j, |v j| ≤ rate i j) :
    PairJet i (basis w b v) 100000 where
  hor z x k := by
    have hr : 0 ≤ widthX i := by unfold widthX; bank []
    have vj (j : Fin 3) (hj : j ≠ 2) : |2 * Real.pi * v j| * widthX i ≤ 1 := by
      have h := hv j
      rw [rate, ite_eq_right hj] at h
      unfold widthX; bank [h, Real.pi_le_four, Real.pi_pos]
    apply ((shutter_pair hr (by unfold widthX; bank []) hw x k 0 1 (center w b)).mul
      (((tone_coord hr (vj 0 (by decide)) x k 0).mul (tone_coord hr (vj 1 (by decide)) x k 1)).mul
        (.const (tone (v 2) z)))).weaken
    rw [tone_unit]
    norm_num
  full x k := by
    have hr : 0 ≤ widthAll i := by unfold widthAll; bank []
    have vj (j : Fin 3) : |2 * Real.pi * v j| * widthAll i ≤ 1 := by
      have h := hv j
      unfold widthAll
      unfold rate at h
      split at h <;> bank [h, Real.pi_le_four, Real.pi_pos]
    have t (j : Fin 3) := tone_coord hr (vj j) x k j
    exact ((shutter_pair hr (by unfold widthAll; bank []) hw x k 0 1 (center w b)).mul
      (((t 0).mul (t 1)).mul (t 2))).weaken (by norm_num)

namespace PairJet

variable {f g : R3 → ℂ} {C D : ℝ}

lemma weaken (hf : PairJet i f C) (h : C ≤ D) : PairJet i f D where
  hor z x k := (hf.hor z x k).weaken h
  full x k := (hf.full x k).weaken h

lemma add (hf : PairJet i f C) (hg : PairJet i g D) : PairJet i (f + g) (C + D) where
  hor z x k := (hf.hor z x k).add (hg.hor z x k)
  full x k := (hf.full x k).add (hg.full x k)

lemma zero : PairJet i 0 0 where
  hor _ _ _ := .zero
  full _ _ := .zero

lemma scale (hf : PairJet i f C) (c : ℂ) :
    PairJet i (fun x => c * f x) (‖c‖ * C) where
  hor z x k := (JetBoundAt.const c).mul (hf.hor z x k)
  full x k := (JetBoundAt.const c).mul (hf.full x k)

lemma conj (hf : PairJet i f C) : PairJet i (fun x => star (f x)) C := by
  let L := Complex.conjCLE.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun _ => by simp [L]
  exact ⟨fun z x k => (hf.hor z x k).map_of_le_one L hL,
    fun x k => (hf.full x k).map_of_le_one L hL⟩

lemma smooth (hf : PairJet i f C) : ContDiff ℝ ∞ f :=
  contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => (hf.full x k).smooth

lemma mixed [sep : Separated p] [fund : Funded i] (hf : PairJet i f C)
    (hc : C ≤ fee 860 i) {k : ℕ} (hk : k ≤ 10 ^ 12) :
    JetBoundOn k 1 1 f Set.univ (fee 902 i) := by
  intro x _
  have ha : 1 ≤ fee 858 i := by bank []
  have hm := ((hf.full x k).lower 1).scale ha
  have hl : 1 ≤ fee 858 i * (widthAll i / (k + 1 : ℝ)) := by
    have hk' : (k : ℝ) ≤ 10 ^ 12 := by exact_mod_cast hk
    unfold widthAll
    bank [hk']
  apply (hm.shrink hl).weaken
  bank [pow_le_pow_right₀ ha hk, hc, pow_nonneg (zero_le_one.trans ha) k]

end PairJet
end PressureFeedback.FourierSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
