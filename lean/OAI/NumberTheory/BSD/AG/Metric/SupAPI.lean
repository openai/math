module
public import OAI.NumberTheory.BSD.AG.Metric.SupOrd
public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.RankCircuits.EC.Metric

/-!
# Sup norm API on ordinary marker sections

Computed as the sup over all complex points (see `SupOrdBridge`).

The additive rules even apply off the section space (due to
a linear projection in the definition, together with the
metric theory applying on the specific lines used, whether
or not the putative width is valid).
-/

public section
set_option autoImplicit false

-- Kalg-action synthesis (as in Marks.Encode).
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

namespace OAI.NumberTheory.BSD
open RankCircuits RankCircuits.EC

/-- Norm API on ordinary marker sections. -/
class SupOrdAPI : Prop where
  supOrd_nonneg (E W w s) : 0 ≤ supOrd E W w s
  supOrd_zero (E W w) : supOrd E W w 0 = 0
  supOrd_smul (E W w) (a : Kalg) (s) :
    supOrd E W w (a • s) = w.v (a : ℂ) * supOrd E W w s
  supOrd_add_le (E W w s t) :
    supOrd E W w (s+t) ≤ supOrd E W w s + supOrd E W w t
  supOrd_add_le_max (E W) (w : World) [Mist.Ultra w.v] (s t) :
    supOrd E W w (s+t) ≤ max (supOrd E W w s) (supOrd E W w t)
  supOrd_eq_zero {E W s}
    (hs : s ∈ sections E false W) (w) :
    supOrd E W w s = 0 ↔ s = 0
  supOrd_one (E w) : supOrd E 0 w 1 = 1
  supOrd_mul_le {E W V s t}
    (hs : s ∈ sections E false W) (ht : t ∈ sections E false V) (w) :
    supOrd E (W+V) w (s*t) ≤ supOrd E W w s * supOrd E V w t
  supOrd_mul {E W V s t}
    (hs : s ∈ sections E false W) (ht : t ∈ sections E false V)
    {p : Nat.Primes} (hp : E.Good p) (e : ℂ ≃+* Cp p) :
    supOrd E (W+V) (.fin e) (s*t) = supOrd E W (.fin e) s * supOrd E V (.fin e) t
  supOrd_mul_disjoint {E W V s t I J}
    (hs : s ∈ sections E false W) (ht : t ∈ sections E false V)
    (hi : W.In I) (hj : V.In J) (hd : Disjoint I J) (w) :
    supOrd E (W+V) w (s*t) = supOrd E W w s * supOrd E V w t
  supOrd_pow {E W s}
    (hs : s ∈ sections E false W) (n : ℕ) (w) :
    supOrd E (n • W) w (s^n) = supOrd E W w s ^ n
  supOrd_pullM_le {E W s A}
    (hs : s ∈ sections E false W)
    (ha : AGSubst false false A) (hok : PullOK false false A W)
    (w) : supOrd E (pullW A W) w (pullM A s) ≤ supOrd E W w s
  supOrd_pullM {E W s A}
    (hs : s ∈ sections E false W)
    (ha : AGSubst false false A) (hok : PullOK false false A W)
    {J} (hj : W.In J) {B} (hb : AGSubst false false B)
    {n : ℕ} (hn : 0 < n) (he : A * B = n • projW J)
    (w) : supOrd E (pullW A W) w (pullM A s) = supOrd E W w s
  supOrd_markZ (E) (i : Axis) (w) :
    supOrd E i.sq w (markZ E i) ≤ (i.color.geo E).slack w
  supOrd_markX (E) (i : Axis) (w) :
    supOrd E (2 • i.sq) w (markX E i) ≤ (i.color.geo E).slack w
  supOrd_markY (E) (i : Axis) (w) :
    supOrd E (3 • i.sq) w (markY E i) ≤ (i.color.geo E).slack w ^ 5
  v_apply_zero_le_supOrd {E W s}
    (hs : s ∈ sections E false W) (w : World) :
    w.v (s 0 : ℂ) ≤ supOrd E W w s
  supOrd_bound_d (E W s) :
    ∃ d : ℕ, 0 < d ∧
      (∀ g, supOrd E W (.inf g) s ≤ d) ∧
      (∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p),
        (World.fin e).v d * supOrd E W (.fin e) s ≤ 1)

export SupOrdAPI
  (supOrd_nonneg supOrd_zero supOrd_smul supOrd_add_le supOrd_add_le_max
   supOrd_eq_zero supOrd_one supOrd_mul_le supOrd_mul supOrd_mul_disjoint
   supOrd_pow supOrd_pullM_le supOrd_pullM
   supOrd_markZ supOrd_markX supOrd_markY v_apply_zero_le_supOrd supOrd_bound_d)

variable [SupOrdAPI]

lemma supOrd_pos {E W s}
    (hs : s ∈ sections E false W) (hne : s ≠ 0) (w) :
    0 < supOrd E W w s :=
  (supOrd_nonneg ..).lt_of_ne (Ne.symm ((supOrd_eq_zero hs w).not.mpr hne))

variable (E : Geo) (W : Width) (w : World)

lemma supOrd_neg (s : MarkVal) :
    supOrd E W w (-s) = supOrd E W w s := by
  simpa using supOrd_smul E W w (-1) s

lemma supOrd_sub_le (s t : MarkVal) :
    supOrd E W w (s-t) ≤ supOrd E W w s + supOrd E W w t := by
  rw [sub_eq_add_neg]
  simpa only [supOrd_neg] using supOrd_add_le E W w s (-t)

lemma supOrd_sub_le_max [Mist.Ultra w.v] (s t : MarkVal) :
    supOrd E W w (s-t) ≤ max (supOrd E W w s) (supOrd E W w t) := by
  rw [sub_eq_add_neg]
  simpa only [supOrd_neg] using supOrd_add_le_max E W w s (-t)

variable {ι : Type*}

lemma supOrd_sum_le (T : Finset ι) (f : ι → MarkVal) :
    supOrd E W w (∑ i ∈ T, f i) ≤ ∑ i ∈ T, supOrd E W w (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [supOrd_zero]
  | @insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (supOrd_add_le ..).trans (add_le_add le_rfl ih)

lemma supOrd_sum_le_of_le [Mist.Ultra w.v] (T : Finset ι) (f : ι → MarkVal)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ T, supOrd E W w (f i) ≤ b) :
    supOrd E W w (∑ i ∈ T, f i) ≤ b := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa [supOrd_zero]
  | @insert i T hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact (supOrd_add_le_max ..).trans (max_le h.1 (ih h.2))

lemma supOrd_sum_le_loss (T : Finset ι) (f : ι → MarkVal)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i ∈ T, supOrd E W w (f i) ≤ b) :
    supOrd E W w (∑ i ∈ T, f i) ≤ w.loss T.card * b := by
  rcases w.loss_cases T.card with ⟨e,-⟩|⟨e,_⟩
  · rw [e]
    exact (supOrd_sum_le ..).trans ((Finset.sum_le_sum h).trans (by simp))
  · rw [e, one_mul]
    exact supOrd_sum_le_of_le E W w T f hb h

lemma supOrd_comb_le_loss (T : Finset ι) (f : ι → MarkVal) (c : ι → Kalg)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ T, w.v (c i : ℂ) * supOrd E W w (f i) ≤ b) :
    supOrd E W w (∑ i ∈ T, c i • f i) ≤ w.loss T.card * b :=
  supOrd_sum_le_loss E W w T _ hb fun i hi => by rw [supOrd_smul]; exact h i hi

lemma supOrd_basis_le [Fintype ι] (v : Module.Basis ι Kalg (sections E false W))
    (s : sections E false W)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, w.v (v.repr s i : ℂ) * supOrd E W w (v i) ≤ b) :
    supOrd E W w s ≤ w.loss (Fintype.card ι) * b := by
  conv_lhs => rw [← v.sum_repr s]
  rw [Submodule.coe_sum]
  exact supOrd_comb_le_loss E W w Finset.univ _ _ hb fun i _ => h i

lemma supOrd_algebraMap (c : Kalg) :
    supOrd E 0 w (algebraMap Kalg MarkVal c) = w.v (c : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, supOrd_smul, supOrd_one, mul_one]

variable [MarkAPI] {E}

lemma supOrd_width_zero {s : MarkVal} (hs : s ∈ sections E false 0) :
    supOrd E 0 w s = w.v (s 0 : ℂ) := by
  conv_lhs => rw [eq_of_mem_sections_zero hs]
  rw [supOrd_algebraMap]

variable {T : Finset ι} {V : ι → Width} {f : ι → MarkVal}

lemma supOrd_prod_le (hf : ∀ i ∈ T, f i ∈ sections E false (V i)) (w : World) :
    supOrd E (∑ i ∈ T, V i) w (∏ i ∈ T, f i) ≤
      ∏ i ∈ T, supOrd E (V i) w (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [supOrd_one]
  | @insert i T hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact (supOrd_mul_le hf.1 (prod_mem_sections hf.2) w).trans
      (mul_le_mul_of_nonneg_left (ih hf.2) (supOrd_nonneg ..))

lemma supOrd_prod (hf : ∀ i ∈ T, f i ∈ sections E false (V i))
    {p : Nat.Primes} (hp : E.Good p) (e : ℂ ≃+* Cp p) :
    supOrd E (∑ i ∈ T, V i) (.fin e) (∏ i ∈ T, f i) =
      ∏ i ∈ T, supOrd E (V i) (.fin e) (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [supOrd_one]
  | @insert i T hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    rw [supOrd_mul hf.1 (prod_mem_sections hf.2) hp, ih hf.2]

lemma supOrd_prod_disjoint (hf : ∀ i ∈ T, f i ∈ sections E false (V i))
    {J : ι → Scope} (hj : ∀ i ∈ T, (V i).In (J i))
    (hd : (T : Set ι).PairwiseDisjoint J)
    (w : World) :
    supOrd E (∑ i ∈ T, V i) w (∏ i ∈ T, f i) =
      ∏ i ∈ T, supOrd E (V i) w (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [supOrd_one]
  | @insert i T hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf hj
    have di : Disjoint (J i) (T.biUnion J) :=
      (Finset.disjoint_biUnion_right ..).mpr fun b hb =>
        hd (Finset.mem_insert_self i T) (Finset.mem_insert_of_mem hb)
          (by rintro rfl; exact hi hb)
    have inV : (∑ j ∈ T, V j).In (T.biUnion J) :=
      .sum fun j hjt => (hj.2 j hjt).mono (Finset.subset_biUnion_of_mem _ hjt)
    rw [supOrd_mul_disjoint hf.1 (prod_mem_sections hf.2) hj.1 inV di, ih hf.2 hj.2]
    exact hd.subset (Finset.coe_subset.mpr (Finset.subset_insert i T))

end OAI.NumberTheory.BSD

/-! ## Good primes for the auxiliary curve -/

namespace OAI.NumberTheory.BSD
open RankCircuits.EC

lemma auxCurve_good {p : Nat.Primes} (hp : 5 ≤ p.val) : auxCurve.Good p := by
  refine ⟨hp, ?_⟩
  rw [auxCurve_a, auxCurve_b]
  intro h
  have hd : (p.val : ℤ) ∣ 4 := dvd_neg.mp h
  have := Int.le_of_dvd (by decide) hd
  omega

lemma Color.geo_good (c : Color) {E : Geo} {p : Nat.Primes} (hp : E.Good p) :
    (c.geo E).Good p := by
  cases c
  · exact hp
  · exact auxCurve_good hp.1

end OAI.NumberTheory.BSD
