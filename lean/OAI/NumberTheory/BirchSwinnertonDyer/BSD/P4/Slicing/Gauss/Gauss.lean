module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Bound
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.LinearCombination

/-!
# Gauss norm on disk series and Hasse derivatives
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open PowerSeries Filter Topology

namespace BSD.P4.Slicing

namespace Gauss

variable {K : Type} [Field K]

/-- Hasse derivative of order n. -/
def hasse (n : ℕ) (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun m => ((n+m).choose n : K) * f.coeff (n+m)

lemma coeff_hasse (n : ℕ) (f : K⟦X⟧) (m : ℕ) :
    (hasse n f).coeff m = ((n+m).choose n : K) * f.coeff (n+m) := coeff_mk ..

@[simp] lemma hasse_zero (f : K⟦X⟧) : hasse 0 f = f := by
  ext; simp [coeff_hasse]


lemma hasse_add (n : ℕ) (f g : K⟦X⟧) :
    hasse n (f+g) = hasse n f + hasse n g := by
  ext; simp [coeff_hasse,mul_add]

lemma constant_hasse (n : ℕ) (f : K⟦X⟧) :
    constantCoeff (hasse n f) = f.coeff n := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_hasse]; simp

lemma hasse_deriv (n : ℕ) (f : K⟦X⟧) :
    hasse n (derivative f) = hasse (n+1) f * (n+1) := by
  have hc : (n+1 : K⟦X⟧) = C (n+1 : K) := by simp
  rw [hc]
  ext m
  rw [coeff_mul_C, coeff_hasse, coeff_hasse, coeff_derivative,
    show n+1+m = n+m+1 by omega]
  have h := congrArg (Nat.cast (R := K)) (Nat.add_one_mul_choose_eq (n+m) n)
  push_cast at *
  linear_combination f.coeff (n+m+1) * h

def expandSeries (f : K⟦X⟧) : PowerSeries K⟦X⟧ := mk fun n => hasse n f

@[simp] lemma coeff_expandSeries (f : K⟦X⟧) (n : ℕ) :
    (expandSeries f).coeff n = hasse n f := coeff_mk ..

lemma derivative_expandSeries (f : K⟦X⟧) :
    derivative (expandSeries f) = expandSeries (derivative f) := by
  ext1
  rw [coeff_derivative, coeff_expandSeries, coeff_expandSeries, hasse_deriv]

variable [CharZero K]

private lemma ps_deriv_mul {R : Type} [CommRing R] (f g : R⟦X⟧) :
    derivative (f*g) = f * derivative g + g * derivative f :=
  (derivative (R := R)).leibniz _ _

lemma expandSeries_mul (f g : K⟦X⟧) :
    expandSeries (f*g) = expandSeries f * expandSeries g := by

  ext1 n
  induction n generalizing f g with
  | zero => simpa only [← coeff_zero_eq_constantCoeff_apply,coeff_expandSeries,hasse_zero]
      using (map_mul constantCoeff (expandSeries f) (expandSeries g)).symm
  | succ n ih =>
    apply mul_right_cancel₀ (show (n+1 : K⟦X⟧) ≠ 0 by
      rw [← Nat.cast_add_one]
      apply ne_zero_of_map (f := constantCoeff)
      rw [map_natCast]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero)
    rw [← coeff_derivative, ← coeff_derivative, derivative_expandSeries,
      ps_deriv_mul,ps_deriv_mul,derivative_expandSeries,derivative_expandSeries]
    simp only [map_add, ← ih, coeff_expandSeries, hasse_add]

lemma expandSeries_pow_pos (f : K⟦X⟧) (q : ℕ) (hq : 0 < q) :
    expandSeries (f^q) = (expandSeries f)^q := by
  induction q, hq using Nat.le_induction with
  | base => simp
  | succ q h ih => rw [pow_succ,pow_succ,expandSeries_mul,ih]


end Gauss

namespace Gauss

open IsUltrametricDist DiskSeries

variable {K : Type} [NormedField K] {R : ℝ}

private lemma summable_max {f : ℕ → ℝ} (h : Summable f) (hf : ∀ i, 0 ≤ f i) :
    ∃ m, ∀ i, f i ≤ f m := by
  by_cases hz : ∀ i, f i ≤ 0
  · exact ⟨0,fun i => (hz i).trans (hf _)⟩
  obtain ⟨k,hk⟩ := not_forall.mp hz
  have he := h.tendsto_atTop_zero.eventually (gt_mem_nhds (lt_of_not_ge hk))
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  have hk' : k ∈ Finset.range n := Finset.mem_range.mpr (lt_of_not_ge fun h => (hn k h).false)
  obtain ⟨m,hm,w⟩ := Finset.exists_max_image _ f ⟨k,hk'⟩
  exact ⟨m,fun i => (lt_or_ge i n).elim (fun hi => w i (Finset.mem_range.mpr hi))
    (fun hi => (le_of_lt (hn i hi)).trans (w k hk'))⟩

abbrev Radius (R : ℝ) := Set.Ioo 0 R

variable (r : Radius R)

def N (x : DiskSeries K R) : ℝ :=
  ⨆ i : ℕ, ‖x.val.coeff i‖ * (r : ℝ)^i

lemma N_le {x : DiskSeries K R} {c : ℝ} (h : ∀ i, ‖x.val.coeff i‖ * (r : ℝ)^i ≤ c) :
    N r x ≤ c := ciSup_le h


lemma le_N (x : DiskSeries K R) (i : ℕ) : ‖x.val.coeff i‖ * (r : ℝ)^i ≤ N r x :=
  le_ciSup ((x.converges r.property.1.le r.property.2).tendsto_atTop_zero.bddAbove_range) _

lemma N_first (x : DiskSeries K R) :
    ∃ i, ‖x.val.coeff i‖ * (r : ℝ)^i = N r x ∧
      ∀ j < i, ‖x.val.coeff j‖ * (r : ℝ)^j < N r x := by
  classical
  have hr := r.property.1
  have ex : ∃ i, ‖x.val.coeff i‖ * (r : ℝ)^i = N r x := by
    obtain ⟨m,hm⟩ := summable_max (x.converges hr.le r.property.2) (by intro; positivity)
    exact ⟨m,le_antisymm (le_N ..) (N_le _ hm)⟩
  exact ⟨_,Nat.find_spec ex,fun _ h => lt_of_le_of_ne (le_N ..) (Nat.find_min ex h)⟩

lemma N_nonneg (x : DiskSeries K R) : 0 ≤ N r x := by
  have hr := r.property.1
  exact le_trans (by positivity) (le_N r x 0)

lemma N_algebraMap (x : K) : N r (algebraMap K (DiskSeries K R) x) = ‖x‖ := by
  apply le_antisymm
  · apply N_le
    intro i
    change ‖(C x).coeff i‖ * _ ≤ _
    cases i <;> simp
  · simpa using (le_N r (algebraMap K (DiskSeries K R) x) 0 :
      ‖(C x).coeff 0‖ * _ ≤ _)

lemma N_zero : N r (0 : DiskSeries K R) = 0 := by simpa using N_algebraMap r (0 : K)


lemma N_pos {x : DiskSeries K R} (h : x ≠ 0) : 0 < N r x := by
  have hr := r.property.1
  by_contra! hh
  apply h
  apply DiskSeries.val_injective
  ext i
  simp only [map_zero]
  by_contra hn
  exact (show 0 < ‖x.val.coeff i‖ * (r : ℝ)^i by positivity).not_ge ((le_N ..).trans hh)

variable [IsUltrametricDist K]

lemma N_add (x y : DiskSeries K R) :
    N r (x+y) ≤ max (N r x) (N r y) := by
  have hr := r.property.1
  apply N_le
  intro i
  rw [map_add,map_add]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le_max ..) (by positivity))
  rw [max_mul_of_nonneg _ _ (by positivity)]
  exact max_le_max (le_N ..) (le_N ..)

private lemma sole {ι : Type} {s : Finset ι} {f : ι → K} {i : ι} (hi : i ∈ s)
    (hp : 0 < ‖f i‖) (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  have he : ‖∑ j ∈ s.erase i, f j‖ < ‖f i‖ := by
    rcases (s.erase i).eq_empty_or_nonempty with e | e
    · simpa [e] using hp
    obtain ⟨j,hj,h'⟩ := exists_norm_finsetSum_le_of_nonempty e f
    rw [Finset.mem_erase] at hj
    exact h'.trans_lt (h j hj.2 hj.1)
  rw [← Finset.add_sum_erase _ _ hi, norm_add_eq_max_of_norm_ne_norm he.ne', max_eq_left he.le]


lemma N_mul (x y : DiskSeries K R) : N r (x*y) = N r x * N r y := by
  by_cases hx : x = 0
  · simp [hx,N_zero]
  by_cases hy : y = 0
  · simp [hy,N_zero]
  have hr := r.property.1
  let f (ij : ℕ × ℕ) := x.val.coeff ij.1 * y.val.coeff ij.2
  have e (i j : ℕ) : ‖f (i,j)‖ * (r : ℝ)^(i+j) =
      ‖x.val.coeff i‖ * (r : ℝ)^i * (‖y.val.coeff j‖ * (r : ℝ)^j) := by
    dsimp [f]
    rw [norm_mul,pow_add]
    ring
  apply le_antisymm
  · apply N_le
    intro k
    rw [map_mul,coeff_mul]
    obtain ⟨⟨i,j⟩,h,h'⟩ := exists_norm_finsetSum_le_of_nonempty
      (show (Finset.antidiagonal k).Nonempty from ⟨(k,0),by simp⟩) f
    have : i+j=k := Finset.mem_antidiagonal.mp h
    subst k
    apply (mul_le_mul_of_nonneg_right h' (show 0 ≤ (r : ℝ)^(i+j) by positivity)).trans
    rw [e]
    exact mul_le_mul (le_N ..) (le_N ..) (by positivity) (N_nonneg ..)
  obtain ⟨i,hi,lt_i⟩ := N_first r x
  obtain ⟨j,hj,lt_j⟩ := N_first r y
  have eij : ‖f (i,j)‖ * (r : ℝ)^(i+j) = N r x * N r y := by rw [e,hi,hj]

  have hpos := pos_of_mul_pos_left (eij.symm ▸ mul_pos (N_pos r hx) (N_pos r hy) :
    0 < ‖f (i,j)‖ * (r : ℝ)^(i+j)) (by positivity)
  apply le_trans _ (le_N r (x*y) (i+j))
  rw [map_mul,coeff_mul]
  change _ ≤ ‖∑ ij ∈ Finset.antidiagonal (i+j), f ij‖ * _
  rw [sole (Finset.mem_antidiagonal.mpr rfl) hpos, eij]
  rintro ⟨u,v⟩ huv h
  have he : u+v = i+j := Finset.mem_antidiagonal.mp huv
  apply (mul_lt_mul_iff_left₀ (pow_pos hr (i+j))).mp
  rw [eij, ← he,e]
  simp only [Ne,Prod.mk.injEq] at h
  rcases (show u < i ∨ v < j by omega) with hu|hv
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_i u hu) (le_N ..) (by positivity)
      (N_pos r hy)
  · rw [mul_comm,mul_comm (N r x)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (lt_j v hv) (le_N ..) (by positivity)
      (N_pos r hx)


def absVal (K : Type) [NormedField K] [IsUltrametricDist K] (r : Radius R) :
    AbsoluteValue (DiskSeries K R) ℝ where
  toFun := N r
  map_mul' := N_mul r
  nonneg' := N_nonneg r
  eq_zero' x := ⟨fun e => Classical.byContradiction fun h => (N_pos r h).ne' e,by rintro rfl; exact N_zero _⟩
  add_le' x y := (N_add r x y).trans (max_le (le_add_of_nonneg_right (N_nonneg ..))
    (le_add_of_nonneg_left (N_nonneg ..)))

lemma absVal_nonarch : IsNonarchimedean (absVal K r) := N_add r

lemma absVal_natCast (q : ℕ) : absVal K r q = ‖(q : K)‖ := by
  simpa [absVal] using N_algebraMap r (q : K)

lemma coeff_le (x : DiskSeries K R) (n : ℕ) :
    ‖x.val.coeff n‖ * (r : ℝ)^n ≤ absVal K r x := le_N ..

lemma constant_le (x : DiskSeries K R) : ‖x.val.constantCoeff‖ ≤ absVal K r x := by
  simpa using coeff_le r x 0

omit [IsUltrametricDist K] in
lemma converges_bound (f : K⟦X⟧)
    (h : ∀ r : Radius R, ∃ C, ∀ i, ‖f.coeff i‖ * (r : ℝ)^i ≤ C) : Converges f R := by
  apply converges_of_sparse_bound
  intro t ht ht'
  obtain ⟨r,hr,hr'⟩ := exists_between ht'
  exact (h ⟨r,ht.trans_lt hr,hr'⟩).imp fun _ g i =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hr.le i) (norm_nonneg _)).trans (g i)


lemma coeff_hasse_le (x : DiskSeries K R) (n m : ℕ) :
    ‖(hasse n x.val).coeff m‖ * (r : ℝ)^m ≤ absVal K r x / (r : ℝ)^n := by
  have hr := r.property.1
  rw [le_div_iff₀ (pow_pos hr n),mul_assoc,mul_comm _ ((r : ℝ)^n),← pow_add,coeff_hasse,norm_mul]
  refine le_trans ?_ (coeff_le r x (n+m))
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K _)

def diskHasse (n : ℕ) (x : DiskSeries K R) : DiskSeries K R :=
  ⟨hasse n x.val, converges_bound _ fun _ => ⟨_,coeff_hasse_le _ x n⟩⟩

lemma diskHasse_le (x : DiskSeries K R) (n : ℕ) :
    absVal K r (diskHasse n x) ≤ absVal K r x / (r : ℝ)^n :=
  N_le (x := diskHasse n x) r (coeff_hasse_le r x n)

@[simp] lemma diskHasse_val (n : ℕ) (x : DiskSeries K R) :
    (diskHasse n x).val = hasse n x.val := rfl

omit [IsUltrametricDist K] in
lemma derivative_eq_hasse (f : K⟦X⟧) : derivative f = hasse 1 f := by
  simpa using hasse_deriv 0 f


end Gauss
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
