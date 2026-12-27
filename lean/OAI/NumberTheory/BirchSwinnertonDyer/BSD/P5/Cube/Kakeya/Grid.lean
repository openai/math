module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Cost

/-!
Rounding a ridge approximation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι]

def form (m : ι → ℝ) (b : ℝ) : Score ι :=
  AffineMap.const ℝ _ b + (∑ i, m i • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

def Small (Z : ℝ) (q : Score ι) : Prop :=
  ∃ (m : ι → ℤ) (b : ℤ), q = form (fun i => (m i:ℝ)) b ∧ |(b:ℝ)| ≤ Z ∧
    ∀ i, |(m i:ℝ)| ≤ Z

inductive Grid (Z : ℝ) : ℕ → Output ι → Prop
  | zero : Grid Z 0 0
  | one (q : Score ι) (hne : q ≠ 0) (h : Small Z q) : Grid Z 1 (bit {x | 0 ≤ q x})
  | neg {n f} : Grid Z n f → Grid Z n (-f)
  | add {n m f g} : Grid Z n f → Grid Z m g → Grid Z (n+m) (f+g)

lemma Grid.ridge {Z : ℝ} {n} {f : Output ι} (h : Grid Z n f) : Ridge n f := by
  induction h with
  | zero => exact Ridge.zero
  | one _ hne => exact Ridge.one _ hne
  | neg _ ih => exact ih.neg
  | add _ _ ih ih' => exact ih.add ih'

private lemma value (m : ι → ℝ) (b : ℝ) (x : ι → ℝ) :
    form m b x = b + ∑ i, m i * x i := by
  simp [form]

private lemma exists_form (q : Score ι) : ∃ m b, q = form m b := by
  classical
  let e (i : ι) : ι → ℝ := Pi.single i 1
  refine ⟨fun i => q.linear (e i), q 0, ?_⟩
  ext x
  have u : ∑ i, x i • e i = x := by
    ext j; simp [e,Pi.single_apply]
  have h : ∑ i, q.linear (e i) * x i = q x - q 0 := calc
    _ = q.linear (∑ i, x i • e i) := by simp [mul_comm]
    _ = _ := by rw [u]; simpa using q.linearMap_vsub x 0
  rw [value,h]
  ring

open Function

private lemma diff [DecidableEq ι] (m : ι → ℝ) (b : ℝ) (x : ι → ℝ) (i : ι) (y z : ℝ) :
    form m b (update x i y) - form m b (update x i z) = m i * (y-z) := by
  rw [value,value,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · rw [update_self,update_self,mul_sub]
  · intro j _ hj
    rw [update_of_ne hj,update_of_ne hj,sub_self]
  · simp

local notation "k" => (Fintype.card ι : ℝ)

private lemma bound {m : ι → ℝ} {a : ℝ} (hm : ∀ i, |m i| ≤ a)
    (x : ι → ℝ) (hx : x ∈ region (full ι)) :
    |∑ i, m i * x i| ≤ k * a := by
  apply Finset.abs_sum_le_sum_abs _ _ |>.trans
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hx' : x i ∈ Ioc (0:ℝ) 1 := inside hx i
  rw [abs_mul,abs_of_pos hx'.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx'.2).trans (hm i)

variable [Nonempty ι] {M : ℝ}

private lemma normalize (q : Score ι) (hM : 0 < M) :
    ∃ m b i, |b| ≤ k*M ∧ (∀ j, |m j| ≤ M) ∧ |m i| = M ∧
      ∀ x ∈ region (full ι), (0 ≤ q x ↔ 0 ≤ form m b x) := by
  classical
  by_cases mix : (∃ x ∈ region (full ι), 0 ≤ q x) ∧ (∃ x ∈ region (full ι), q x < 0)
  · obtain ⟨m,b,rfl⟩ := exists_form q
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (fun i => |m i|) Finset.univ_nonempty
    let a := |m i|
    have hm (j) : |m j| ≤ a := hi _ (Finset.mem_univ j)
    obtain ⟨⟨x,hx,px⟩,⟨y,hy,py⟩⟩ := mix
    rw [value] at px py
    have u := abs_le.mp (bound hm _ hx)
    have v := abs_le.mp (bound hm _ hy)
    have hb : |b| ≤ k*a := by rw [abs_le]; constructor <;> linarith
    have ha : 0 < a := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k by positivity) hn
      linarith
    let t := M / a
    have ht : 0 < t := div_pos hM ha
    have e : a*t = M := mul_div_cancel₀ _ ha.ne'
    refine ⟨fun j => m j*t,b*t,i,?_,?_,?_,?_⟩
    · rw [abs_mul,abs_of_pos ht,← e,← mul_assoc]
      gcongr
    · intro j
      rw [abs_mul,abs_of_pos ht,← e]
      exact mul_le_mul_of_nonneg_right (hm j) ht.le
    · rw [abs_mul,abs_of_pos ht]; exact e
    · intro z _
      rw [value,value]
      have r : (∑ j, m j*t*z j) = (∑ j, m j*z j)*t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [r,← add_mul,mul_nonneg_iff_of_pos_right ht]
  let i : ι := Classical.ofNonempty
  let b := if ∃ x ∈ region (full ι), 0 ≤ q x then M else -M
  have hb : |b| = M := by unfold b; split <;> simp [abs_of_pos hM]
  refine ⟨Pi.single i b,0,i,by rw [abs_zero]; positivity,?_,by simpa,?_⟩
  · intro j
    by_cases e : j = i <;> simp [e,hb,hM.le]
  · intro x hx
    simp [value,Pi.single_apply]
    have hp : 0 < x i := (inside hx i).1
    rw [mul_nonneg_iff_of_pos_right hp]
    unfold b
    split <;> grind

private lemma snap (hM : 1 ≤ M) {Z : ℝ} (hZ : k*M + 1 ≤ Z) (q : Score ι) :
    ∃ f, Grid Z 1 f ∧ wrong (bit {x | 0 ≤ q x}) f ≤ (k+1)/M := by
  classical
  have hp : 0 < M := by linarith
  obtain ⟨m,b,i,hb,hm,e,eq⟩ := normalize q hp
  let m' (j : ι) := (⌊m j⌋:ℝ)
  let b' := (⌊b⌋:ℝ)
  let L := form m b
  let R := form m' b'
  refine ⟨_,Grid.one R ?_ ?_,?_⟩
  · intro h
    have d := diff m' b' 0 i 1 0
    change R _ - R _ = _ at d
    rw [h] at d
    change 0 - 0 = (⌊m i⌋:ℝ) * _ at d
    rcases abs_cases (m i) with hd|hd <;>
      linarith [Int.floor_le (m i),Int.lt_floor_add_one (m i)]
  · have key {z : ℝ} (hz : |z| ≤ k*M) : |(⌊z⌋:ℝ)| ≤ Z := by
      rw [abs_le] at *
      constructor <;> linarith [Int.floor_le z,Int.lt_floor_add_one z]
    refine ⟨_,_,rfl,key hb,fun j => key ((hm j).trans ?_)⟩
    exact le_mul_of_one_le_left hp.le (by exact_mod_cast Fintype.card_pos)
  have shift (x : ι → ℝ) (hx : x ∈ region (full ι)) :
      L x - R x ∈ Icc 0 (k+1) := by
    have u (j) : m j * x j - m' j * x j ∈ Icc 0 1 := by
      have h : m j - m' j ∈ Icc 0 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le _),by unfold m'; linarith [Int.lt_floor_add_one (m j)]⟩
      have hx' : x j ∈ Ioc (0:ℝ) 1 := inside hx j
      rw [← sub_mul]
      exact ⟨mul_nonneg h.1 hx'.1.le,(mul_le_of_le_one_right h.1 hx'.2).trans h.2⟩
    unfold L R
    rw [value,value,add_sub_add_comm,← Finset.sum_sub_distrib]
    refine ⟨add_nonneg (sub_nonneg.mpr (Int.floor_le _))
      (Finset.sum_nonneg fun j _ => (u j).1), ?_⟩
    rw [add_comm k]
    apply add_le_add (by unfold b'; linarith [Int.lt_floor_add_one b])
    exact (Finset.sum_le_sum (fun j _ => (u j).2)).trans (by simp)
  let S := L ⁻¹' Icc 0 (k+1)
  have hs : MeasurableSet S :=
    measurableSet_Icc.preimage (L.continuous_of_finiteDimensional.measurable)
  have h : (prob ι).real (region (full ι) ∩ S) ≤ (k+1)/M := by
    nth_rw 1 [← one_mul ((k+1)/M),← size_full ι]
    apply slice (v := i) rfl hs (by positivity)
    intro x _
    apply (Real.volume_le_diam _).trans
    refine Metric.ediam_le_of_forall_dist_le fun y hy z hz => ?_
    change L _ ∈ Icc 0 (k+1) at hy hz
    rw [Real.dist_eq,le_div_iff₀ hp,mul_comm,← e,← abs_mul,← diff m b x]
    change |L _ - L _| ≤ _
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
  apply le_trans _ h
  rw [wrong,measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine measure_mono_ae ?_
  filter_upwards [full_ae] with x hx ne
  refine ⟨hx,?_⟩
  change bit _ _ ≠ bit _ _ at ne
  have ne' : ¬ (0 ≤ L x ↔ 0 ≤ R x) :=
    fun e => ne (bit_congr ((eq x hx).trans e))
  change L x ∈ Icc 0 (k+1)
  obtain ⟨lo,hi⟩ := shift x hx
  constructor <;> grind

lemma round_grid (hM : 1 ≤ M) {Z : ℝ} (hZ : k*M + 1 ≤ Z)
    {n} {f : Output ι} (r : Ridge n f) :
    ∃ g, Grid Z n g ∧ wrong f g ≤ n * (k+1) / M := by
  induction r with
  | zero =>
    exact ⟨0,Grid.zero,by simp [wrong]⟩
  | one q =>
    simpa using snap hM hZ q
  | neg _ ih =>
    obtain ⟨g,hg,u⟩ := ih
    exact ⟨-g,hg.neg,by simpa [wrong]⟩
  | add _ _ ih ih' =>
    obtain ⟨g,hg,u⟩ := ih
    obtain ⟨g',hg',u'⟩ := ih'
    refine ⟨_,hg.add hg',?_⟩
    rw [Nat.cast_add,add_mul,add_div]
    apply le_trans _ (add_le_add u u')
    apply le_trans _ (measureReal_union_le _ _)
    refine measureReal_mono ?_
    intro x hx
    simp only [_root_.Set.mem_ofPred_eq,Pi.add_apply,mem_union] at *
    grind

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya
