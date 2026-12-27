module
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Group.Ultra

/-! Weighted Gauss norms, multiplicative by the highest dominant term. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window
open AddMonoidAlgebra IsUltrametricDist

structure Radius (Λ : Type*) [AddCommMonoid Λ] where
  w : Λ → ℝ
  pos (i) : 0 < w i
  zero : w 0 = 1
  add (i j) : w (i + j) = w i * w j

variable {K Λ : Type*} [NormedField K] [AddCommMonoid Λ] [LinearOrder Λ]

namespace Radius
variable (r : Radius Λ)

def gauss (f : K[Λ]) : ℝ :=
  (insert 0 f.coeff.support).sup' (by simp) fun i => ‖f.coeff i‖ * r.w i


lemma hit (f : K[Λ]) : ∃ i, ‖f.coeff i‖ * r.w i = r.gauss f := by
  have h : (insert 0 f.coeff.support).Nonempty := by simp
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' h (fun i => ‖f.coeff i‖ * r.w i)
  exact ⟨i, hi.symm⟩

lemma nonneg (f : K[Λ]) : 0 ≤ r.gauss f := by
  obtain ⟨i, hi⟩ := r.hit f
  rw [← hi]; exact mul_nonneg (norm_nonneg _) (r.pos i).le

lemma bound (f : K[Λ]) (i) : ‖f.coeff i‖ * r.w i ≤ r.gauss f := by
  by_cases h : f.coeff i = 0
  · simpa [h] using r.nonneg f
  exact Finset.le_sup' (fun i => ‖f.coeff i‖ * r.w i)
    (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr h))

lemma gauss_le {f : K[Λ]} {c : ℝ} (h : ∀ i, ‖f.coeff i‖ * r.w i ≤ c) : r.gauss f ≤ c := by
  obtain ⟨i, hi⟩ := r.hit f
  exact hi ▸ h i

lemma gauss_pos {f : K[Λ]} (hf : f ≠ 0) : 0 < r.gauss f := by
  by_contra! hh
  apply hf; ext i
  simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra h
  exact (mul_pos (norm_pos_iff.mpr h) (r.pos i)).not_ge ((r.bound f i).trans hh)

lemma single_gauss (i : Λ) (a : K) : r.gauss (single i a) = ‖a‖ * r.w i := by
  apply le_antisymm
  · refine r.gauss_le fun j => ?_
    rw [coeff_single, Finsupp.single_apply]
    split
    · next h => rw [h]
    · simpa using mul_nonneg (norm_nonneg a) (r.pos i).le
  · simpa using r.bound (single i a) i

lemma gauss_zero : r.gauss (0 : K[Λ]) = 0 := by
  simpa using r.single_gauss 0 (0 : K)

lemma gauss_one : r.gauss (1 : K[Λ]) = 1 := by
  change r.gauss (single 0 (1 : K)) = 1
  rw [single_gauss, norm_one, zero, mul_one]

lemma gauss_neg (f : K[Λ]) : r.gauss (-f) = r.gauss f := by
  apply le_antisymm <;> apply gauss_le <;> intro i
  · simpa using r.bound f i
  · simpa using r.bound (-f) i

variable [IsUltrametricDist K]

lemma gauss_add (f g : K[Λ]) : r.gauss (f+g) ≤ max (r.gauss f) (r.gauss g) := by
  refine r.gauss_le fun i => ?_
  rw [coeff_add, Finsupp.add_apply]
  refine (mul_le_mul_of_nonneg_right (norm_add_le_max _ _) (r.pos i).le).trans ?_
  rw [max_mul_of_nonneg _ _ (r.pos i).le]
  exact max_le_max (r.bound f i) (r.bound g i)


omit [IsUltrametricDist K] in
lemma eval_le {A : Type*} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A]
    (x : Multiplicative Λ →* A) (hx : ∀ i, ‖x (.ofAdd i)‖ ≤ r.w i)
    (f : K[Λ]) : ‖lift K A Λ x f‖ ≤ r.gauss f := by
  rw [lift_apply, Finsupp.sum]
  refine norm_sum_le_of_forall_le_of_nonneg (r.nonneg f) fun i _ => ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)).trans (r.bound f i)

private def summand (f g : K[Λ]) (k : Λ) (p : Λ × Λ) : K :=
  if p.1 + p.2 = k then f.coeff p.1 * g.coeff p.2 else 0

omit [IsUltrametricDist K] in
private lemma product (f g : K[Λ]) (k : Λ) :
    (f*g).coeff k = ∑ p ∈ f.coeff.support ×ˢ g.coeff.support, summand f g k p := by
  rw [Finset.sum_product, coeff_mul]; rfl

lemma witness (f g : K[Λ]) (k : Λ) :
    ∃ i j, i + j = k ∧ ‖(f*g).coeff k‖ ≤ ‖f.coeff i‖ * ‖g.coeff j‖ := by
  obtain ⟨⟨i,j⟩, -, h⟩ := exists_norm_finsetSum_le
    (f.coeff.support ×ˢ g.coeff.support) (summand f g k)
  rw [← product] at h
  simp only [summand] at h
  split at h
  · exact ⟨i,j, by assumption, h.trans_eq (norm_mul _ _)⟩
  · rw [norm_zero] at h
    exact ⟨0, k, zero_add k, h.trans (by positivity)⟩


lemma gauss_mul_le (f g : K[Λ]) : r.gauss (f*g) ≤ r.gauss f * r.gauss g := by
  apply gauss_le
  intro k
  obtain ⟨i, j, rfl, h⟩ := witness f g k
  refine (mul_le_mul_of_nonneg_right h (r.pos _).le).trans ?_
  rw [add, mul_mul_mul_comm]
  exact mul_le_mul (r.bound f i) (r.bound g j)
    (mul_nonneg (norm_nonneg _) (r.pos j).le) (r.nonneg f)

omit [IsUltrametricDist K] in
private lemma peak {f : K[Λ]} (hf : f ≠ 0) :
    ∃ i ∈ f.coeff.support, ‖f.coeff i‖ * r.w i = r.gauss f ∧
      ∀ j, i < j → ‖f.coeff j‖ * r.w j < r.gauss f := by
  let s := f.coeff.support.filter fun i => ‖f.coeff i‖ * r.w i = r.gauss f
  have hs (i) (hi : ‖f.coeff i‖ * r.w i = r.gauss f) : i ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun h => ?_, hi⟩
    rw [h, norm_zero, zero_mul] at hi
    exact (r.gauss_pos hf).ne hi
  obtain ⟨i, hi⟩ := r.hit f
  obtain ⟨hmem, he⟩ := Finset.mem_filter.mp (s.max'_mem ⟨i, hs i hi⟩)
  exact ⟨_, hmem, he, fun j hj => (r.bound f j).lt_of_ne
    (fun h => hj.not_ge (s.le_max' j (hs j h)))⟩


private lemma unique_peak {ι : Type*} {s : Finset ι} (f : ι → K) {i} (hi : i ∈ s)
    (hi' : 0 < ‖f i‖) (h : ∀ j, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  have hlt : ‖∑ j ∈ s.erase i, f j‖ < ‖f i‖ := by
    rcases (s.erase i).eq_empty_or_nonempty with he|hn
    · simpa [he] using hi'
    obtain ⟨j, hj, hh⟩ := exists_norm_finsetSum_le_of_nonempty hn f
    exact hh.trans_lt (h j (Finset.mem_erase.mp hj).1)
  rw [← Finset.sum_erase_add _ _ hi, norm_add_eq_max_of_norm_ne_norm hlt.ne,
    max_eq_right hlt.le]

lemma gauss_mul [IsOrderedCancelAddMonoid Λ] (f g : K[Λ]) :
    r.gauss (f*g) = r.gauss f * r.gauss g := by
  by_cases hf : f = 0
  · simp [hf, gauss_zero]
  by_cases hg : g = 0
  · simp [hg, gauss_zero]
  obtain ⟨i, hi, hi', hi''⟩ := r.peak hf
  obtain ⟨j, hj, hj', hj''⟩ := r.peak hg
  have he : ‖summand f g (i+j) (i,j)‖ * r.w (i+j) = r.gauss f * r.gauss g := by
    simp only [summand, ↓reduceIte, norm_mul]
    rw [add, mul_mul_mul_comm, hi', hj']
  have hpos := mul_pos (r.gauss_pos hf) (r.gauss_pos hg)
  apply le_antisymm (r.gauss_mul_le f g)

  apply le_trans _ (r.bound (f*g) (i+j))
  rw [product, unique_peak (i := (i,j)) _ (Finset.mem_product.mpr ⟨hi, hj⟩), he]
  · rw [← he] at hpos
    exact pos_of_mul_pos_left hpos (r.pos _).le
  · rintro ⟨u,v⟩ huv
    rw [← mul_lt_mul_iff_left₀ (r.pos (i+j)), he]
    simp only [summand]
    split
    · next huv' =>
      rw [norm_mul, ← huv', add, mul_mul_mul_comm]
      rcases lt_or_ge i u with h|h
      · exact mul_lt_mul_of_nonneg_of_pos (hi'' _ h) (r.bound g v)
          (mul_nonneg (norm_nonneg _) (r.pos u).le) (r.gauss_pos hg)
      have hjv : j < v := by
        rcases h.lt_or_eq with h|rfl
        · exact lt_of_not_ge fun hh => huv'.not_lt (add_lt_add_of_lt_of_le h hh)
        · exact (huv (by rw [add_left_cancel huv'])).elim
      rw [mul_comm, mul_comm (r.gauss f)]
      exact mul_lt_mul_of_nonneg_of_pos (hj'' _ hjv) (r.bound f u)
        (mul_nonneg (norm_nonneg _) (r.pos v).le) (r.gauss_pos hf)
    · simpa using hpos

end Radius


structure Band (Λ : Type*) [AddCommMonoid Λ] where
  edge : Bool → Radius Λ

namespace Band
variable (b : Band Λ)

def N (f : K[Λ]) : ℝ := max ((b.edge false).gauss f) ((b.edge true).gauss f)

lemma hit (f : K[Λ]) : ∃ e, (b.edge e).gauss f = b.N f := by
  unfold N
  rcases max_choice ((b.edge false).gauss f) ((b.edge true).gauss f) with h|h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

lemma bound (f : K[Λ]) (e : Bool) : (b.edge e).gauss f ≤ b.N f := by
  cases e
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma nonneg (f : K[Λ]) : 0 ≤ b.N f := ((b.edge false).nonneg f).trans (b.bound f false)

def within (r : Radius Λ) : Prop :=
  ∀ i, ∃ e, r.w i ≤ (b.edge e).w i

lemma bound_of_within {r : Radius Λ} (hr : b.within r) (f : K[Λ]) :
    r.gauss f ≤ b.N f := by
  refine r.gauss_le fun i => ?_
  obtain ⟨e, he⟩ := hr i
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans
    (((b.edge e).bound f i).trans (b.bound f e))

lemma N_algebraMap (a : K) : b.N (algebraMap K K[Λ] a) = ‖a‖ := by
  have : algebraMap K K[Λ] a = single 0 a := by simp
  simp [this, N, Radius.single_gauss, Radius.zero]

lemma N_one : b.N (1 : K[Λ]) = 1 := by simp [N, Radius.gauss_one]

variable [IsUltrametricDist K]

lemma N_add (f g : K[Λ]) : b.N (f+g) ≤ max (b.N f) (b.N g) := by
  obtain ⟨e, he⟩ := b.hit (f+g)
  rw [← he]
  exact ((b.edge e).gauss_add _ _).trans (max_le_max (b.bound _ _) (b.bound _ _))

lemma N_mul (f g : K[Λ]) : b.N (f*g) ≤ b.N f * b.N g := by
  obtain ⟨e, he⟩ := b.hit (f*g)
  rw [← he]
  exact ((b.edge e).gauss_mul_le _ _).trans
    (mul_le_mul (b.bound _ _) (b.bound _ _) ((b.edge e).nonneg _) (b.nonneg _))

def ringNorm : RingNorm K[Λ] where
  toFun := b.N
  map_zero' := by simp [N, Radius.gauss_zero]
  neg' := by simp [N, Radius.gauss_neg]
  add_le' f g := (b.N_add f g).trans (max_le (le_add_of_nonneg_right (b.nonneg _))
    (le_add_of_nonneg_left (b.nonneg _)))
  mul_le' := b.N_mul
  eq_zero_of_map_eq_zero' f h := by
    by_contra hf
    exact (((b.edge false).gauss_pos hf).trans_le (b.bound _ _)).ne' h


end Band

lemma stable_norm {A : Type*} [NormedAddCommGroup A] [IsUltrametricDist A]
    {x y : A} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa [max_eq_right h.le] using norm_add_eq_max_of_norm_ne_norm h.ne

lemma sharp {v w a b : ℝ} (hv : 0 ≤ v)
    (ha : v ≤ a) (hb : w ≤ b) (hvw : 1 ≤ v*w) (hab : a*b ≤ 1) : v = a := by
  have hw' : 0 < w := pos_of_mul_pos_right (zero_lt_one.trans_le hvw) hv
  exact ha.eq_or_lt.resolve_right fun hlt => (mul_lt_mul hlt hb hw' (hv.trans ha)).not_ge (hab.trans hvw)

namespace Band
variable [IsUltrametricDist K] [IsOrderedCancelAddMonoid Λ]
variable (b : Band Λ)

/-- Uniform lower estimate for multiplication. -/
lemma lower {f₀ : K[Λ]} (h₀ : 0 < b.N f₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ f g : K[Λ], b.N (f - f₀) < b.N f₀ →
      c * b.N g ≤ b.N (f * g) := by
  obtain ⟨e, he⟩ := b.hit f₀
  obtain ⟨i, hi⟩ := (b.edge e).hit f₀
  rw [he] at hi
  let d (j) := ‖f₀.coeff i‖ * (b.edge j).w i
  have hd j : 0 < d j := mul_pos
    (pos_of_mul_pos_left (hi.symm ▸ h₀) ((b.edge e).pos i).le) ((b.edge j).pos i)

  refine ⟨min (d false) (d true), lt_min (hd _) (hd _), fun f g hf => ?_⟩
  have hh := ((b.edge e).bound (f - f₀) i).trans_lt ((b.bound _ _).trans_lt hf)
  rw [← hi, mul_lt_mul_iff_left₀ ((b.edge e).pos i), coeff_sub, Finsupp.sub_apply] at hh
  obtain ⟨j, hj⟩ := b.hit g
  apply le_trans _ (b.bound _ j)
  rw [Radius.gauss_mul, hj]
  apply mul_le_mul_of_nonneg_right _ (b.nonneg _)
  apply le_trans _ ((b.edge j).bound f i)
  rw [stable_norm hh]
  change _ ≤ d j
  cases j
  · apply min_le_left
  · apply min_le_right

lemma monomial {f g : K[Λ]} (h : b.N (f*g - 1) < 1) :
    ∃ (i : Λ), f.coeff i ≠ 0 ∧ ∀ r : Radius Λ, b.within r →
      r.gauss f * r.gauss g ≤ 1 ∧ ‖f.coeff i‖ * r.w i = r.gauss f := by
  have h0 := ((b.edge false).bound (f*g - 1) 0).trans_lt ((b.bound _ _).trans_lt h)
  have h0' : ‖(f*g).coeff 0‖ = 1 := by
    have : ‖(f*g).coeff 0 - 1‖ < ‖(1 : K)‖ := by simpa [Radius.zero] using h0
    simpa using stable_norm this
  obtain ⟨i, j, hij, hw⟩ := Radius.witness f g 0
  rw [h0'] at hw
  refine ⟨i, ?_, fun r hr => ?_⟩
  · intro he; simp [he] at hw; exact zero_lt_one.not_ge hw

  have hm : r.gauss f * r.gauss g ≤ 1 := by
    have hh := (r.gauss_add (f*g - 1) 1).trans
      (max_le ((b.bound_of_within hr _).trans h.le) r.gauss_one.le)
    rwa [sub_add_cancel, Radius.gauss_mul] at hh
  refine ⟨hm, sharp (mul_nonneg (norm_nonneg _) (r.pos i).le)
    (r.bound f i) (r.bound g j) ?_ hm⟩
  rwa [mul_mul_mul_comm, ← r.add, hij, r.zero, mul_one]

end Band

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window
