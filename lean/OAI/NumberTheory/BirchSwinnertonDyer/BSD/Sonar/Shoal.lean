module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Phase

/-!
# Spectral atoms and shell conventions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

def slice (m : ℂ → ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (m z : ℂ) / z * Complex.exp (z * y)

namespace Cut

/-- Depth one, vertical width `N ^ w`, at heights up to `exp (2*N)`. -/
def Bay (m : ℂ → ℝ) (d w : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ (j : ℕ) (s : Finset ℂ),
    (∀ z ∈ s, |z.re| ∈ Set.Ico (j : ℝ) (j+1) ∧ |z.im| ≤ Real.exp (2*N)) →
    (∀ z ∈ s, ∀ v ∈ s, |z.im - v.im| ≤ N ^ w) →
    ∑ z ∈ s, |m z| ≤ C * (N+j) ^ d

structure Taut (m : ℂ → ℝ) (d : ℝ) : Prop where
  lo : 1 ≤ d
  hi : d ≤ 2
  bay : Bay m d (d - 1)

structure Shoal (m : ℂ → ℝ) (d : ℝ) : Prop where
  finite (K : Set ℂ) (hK : IsCompact K) : (K ∩ Function.support m).Finite
  left (z : ℂ) (hz : m z ≠ 0) : z.re ≤ 0
  symm (z : ℂ) : m (conj z) = m z
  nonneg : 0 ≤ d
  bay : Bay m d 0

variable {d : ℝ}
variable {m : ℂ → ℝ} {z : ℂ} {n : ℕ}

lemma Taut.nonneg (k : Taut m d) : 0 ≤ d := zero_le_one.trans k.lo

lemma Taut.narrow (k : Taut m d) : Bay m d 0 := by
  obtain ⟨C,hC,h⟩ := k.bay
  exact ⟨C,hC,fun N hN j s b u => h N hN j s b (fun z hz v hv =>
    (u z hz v hv).trans (Real.rpow_le_rpow_of_exponent_le hN (sub_nonneg.mpr k.lo)))⟩

lemma Taut.one (h : Bay m 1 0) : Taut m 1 :=
  ⟨le_rfl, by norm_num, by simpa⟩

lemma Taut.mono {m' : ℂ → ℝ} (k : Taut m d) (h : ∀ z, |m' z| ≤ |m z|) : Taut m' d := by
  obtain ⟨C,hC,r⟩ := k.bay
  exact ⟨k.lo,k.hi,C,hC,fun N hN j s b u =>
    (Finset.sum_le_sum (fun z _ => h z)).trans (r N hN j s b u)⟩

lemma norm_lt_exp_shell (z : ℂ) : ‖z‖ < Real.exp (shell z + 1) := by
  by_cases hz : z = 0
  · rw [hz, norm_zero]; positivity
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz)).mp (Nat.lt_floor_add_one _)

@[simp] lemma shell_conj (z : ℂ) : shell (conj z) = shell z := by simp [shell]

namespace Shoal

variable (h : Shoal m d)

lemma finite_rib (h : Shoal m d) (n : ℕ) : Set.Finite {z | shell z = n ∧ m z ≠ 0} := by
  refine (h.finite _ (isCompact_closedBall (0:ℂ) (Real.exp (n+1)))).subset ?_
  rintro z ⟨rfl,hz⟩
  exact ⟨by simpa using (norm_lt_exp_shell z).le, hz⟩

def rib (n : ℕ) := (h.finite_rib n).toFinset
def through (n : ℕ) : Finset ℂ := (Finset.range n).biUnion h.rib

theorem mem_rib : z ∈ h.rib n ↔ shell z = n ∧ m z ≠ 0 := by simp [rib]
theorem mem_through : z ∈ h.through n ↔ shell z < n ∧ m z ≠ 0 := by simp [through, mem_rib]

lemma sum_through {E : Type} [AddCommMonoid E] (n : ℕ) (f : ℂ → E) :
    ∑ z ∈ h.through n, f z = ∑ j ∈ Finset.range n, ∑ z ∈ h.rib j, f z :=
  Finset.sum_biUnion (fun _ _ _ _ ne => Finset.disjoint_left.mpr fun _ u v =>
    ne (((h.mem_rib).mp u).1.symm.trans ((h.mem_rib).mp v).1))

lemma sum_rib_real {f : ℂ → ℂ} (hf : ∀ z, f (conj z) = conj (f z)) (n : ℕ) :
    ((∑ z ∈ h.rib n, f z).re : ℂ) = ∑ z ∈ h.rib n, f z := by
  rw [← Complex.conj_eq_iff_re, map_sum]
  apply Finset.sum_nbij' conj conj
  · simp [mem_rib, h.symm]
  · simp [mem_rib, h.symm]
  · simp
  · simp
  · simp [hf]

/-- Shell-summed value, used as a measurable representative. -/
def swell (f : ℂ → ℂ) : ℂ := ∑' n, ∑ z ∈ h.rib n, f z

lemma measurable_swell {α : Type} [MeasurableSpace α] {f : ℂ → α → ℂ}
    (hf : ∀ z, Measurable (f z)) : Measurable (fun x => h.swell (fun z => f z x)) := by
  unfold swell; fun_prop

/-- Representative of the full spectral series. -/
def ocean (y : ℝ) : ℝ := (h.swell (fun z => slice m z y)).re

lemma measurable_ocean : Measurable h.ocean :=
  Complex.continuous_re.measurable.comp (h.measurable_swell (f := slice m) (fun _ => by unfold slice; fun_prop))

lemma ocean_cast (y : ℝ) : (h.ocean y : ℂ) = h.swell (fun z => slice m z y) := by
  rw [ocean, ← Complex.conj_eq_iff_re, swell, Complex.conj_tsum]
  refine tsum_congr (fun n => Complex.conj_eq_iff_re.mpr (h.sum_rib_real (fun z => ?_) n))
  simp [slice, h.symm, ← Complex.exp_conj]

end Shoal

/-- Critical-line part (same complex indexing). -/
def crest (m : ℂ → ℝ) (z : ℂ) (ω : Ω) : ℂ :=
  if z.re = 0 then (m z : ℂ) / z * coord z.im ω else 0

lemma crest_lineTerm (m : ℂ → ℝ) (t : ℝ) (ω : Ω) :
    crest m (t * Complex.I) ω = lineTerm m t ω := by simp [crest, lineTerm]

lemma crest_phase (m : ℂ → ℝ) (z : ℂ) (y : ℝ) :
    crest m z (phase y) = if z.re = 0 then slice m z y else 0 := by
  rw [crest, coord_phase, slice]
  split_ifs with hz
  · rw [show (z.im : ℂ) * Complex.I = z by apply Complex.ext <;> simp [hz]]
  · rfl

lemma continuous_crest (m : ℂ → ℝ) (z : ℂ) : Continuous (crest m z) := by
  by_cases hz : z.re = 0 <;> unfold crest <;> simp only [_root_.ite_true, _root_.ite_false, hz] <;> fun_prop

lemma axis_injective : Function.Injective (fun t : ℝ => t * Complex.I) :=
  fun _ _ e => by simpa using congrArg Complex.im e

lemma Shoal.Z_cast (h : Shoal m d) (ω : Ω) :
    (Z m ω : ℂ) = h.swell (fun z => crest m z ω) := by
  rw [Z, Complex.ofReal_tsum]
  refine tsum_congr (fun n => ?_)
  rw [← h.sum_rib_real (f := fun z => crest m z ω) (by
    intro z
    by_cases e : z.re = 0 <;> simp [crest, h.symm, coord_neg, e])]
  simp only [Complex.re_sum]
  apply congrArg (fun x : ℝ => (x:ℂ))
  simp_rw [← crest_lineTerm]
  let f z := if shell z = n then (crest m z ω).re else 0
  refine (axis_injective.tsum_eq (f := f) ?_).trans ?_
  · intro z hz
    have e : z.re = 0 := by
      by_contra e
      simp [f, crest, e] at hz
    exact ⟨z.im, Complex.ext (by simp [e]) (by simp)⟩
  · rw [tsum_eq_sum (s := h.rib n)]
    · exact Finset.sum_congr rfl (fun z hz => _root_.ite_eq_left ((h.mem_rib).mp hz).1)
    · intro z hz
      by_cases g : shell z = n
      · rw [h.mem_rib] at hz; push Not at hz
        simp [f, crest, hz g]
      · exact _root_.ite_eq_right g

lemma Shoal.Z_measurable (h : Shoal m d) : Measurable (Z m) := by
  have e : Z m = fun ω => (h.swell (fun z => crest m z ω)).re := by
    funext ω; rw [← h.Z_cast, Complex.ofReal_re]
  rw [e]
  exact Complex.continuous_re.measurable.comp (h.measurable_swell (fun z => (continuous_crest m z).measurable))

lemma slice_zero (hm : m z = 0) (y : ℝ) : slice m z y = 0 := by simp [slice, hm]
lemma crest_zero (hm : m z = 0) (ω : Ω) : crest m z ω = 0 := by simp [crest, hm]

lemma continuous_slice (m : ℂ → ℝ) (z : ℂ) : Continuous (slice m z) := by unfold slice; fun_prop

end Cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
