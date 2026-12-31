module

public import OAI.ArithmeticGeometry.Langlands.FF.Maps
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Convex.Segment

/-!
# Norms and Teichmüller lifts on annuli
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.B

open NumberTheory.Langlands

open Filter Topology

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I J : Region} (s : ℝ) (x y : B p R I)

lemma gauss_nonneg : 0 ≤ gauss s x :=
  (Theory.obj ..).gauss_nonneg ..

@[simp] lemma gauss_zero : gauss s (0 : B p R I) = 0 :=
  (Theory.obj ..).gauss_zero ..

@[simp] lemma gauss_one : gauss s (1 : B p R I) = 1 :=
  (Theory.obj ..).gauss_one ..

@[simp] lemma gauss_neg : gauss s (-x) = gauss s x :=
  (Theory.obj ..).gauss_neg ..

lemma gauss_add : gauss s (x + y) ≤ max (gauss s x) (gauss s y) :=
  (Theory.obj ..).gauss_add ..

lemma gauss_mul_le : gauss s (x * y) ≤ gauss s x * gauss s y :=
  (Theory.obj ..).gauss_mul_le ..

lemma gauss_mul [NormMulClass R] : gauss s (x * y) = gauss s x * gauss s y :=
  (Theory.obj ..).gauss_mul ..

@[simp] lemma gauss_pow (n : ℕ) : gauss s (x ^ n) = gauss s x ^ n :=
  (Theory.obj ..).gauss_pow ..

lemma gauss_smul (c : ℚ_[p]) (x : B p R I) : gauss s (c • x) = ‖c‖ * gauss s x :=
  (Theory.obj ..).gauss_smul ..

lemma gauss_sub : gauss s (x - y) ≤ max (gauss s x) (gauss s y) := by
  simpa only [sub_eq_add_neg, gauss_neg] using gauss_add s x (-y)

@[simp] lemma gauss_algebraMap (c : ℚ_[p]) :
    gauss s (algebraMap _ (B p R I) c) = ‖c‖ := by
  rw [Algebra.algebraMap_eq_smul_one, gauss_smul, gauss_one, mul_one]

@[simp] lemma gauss_p :
    gauss s (p : B p R I) = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (B p R I)), gauss_algebraMap, Padic.norm_p]

lemma gauss_pos {x : B p R I} (hx : x ≠ 0) : 0 < gauss s x :=
  (Theory.obj ..).gauss_pos _ _ hx

@[simp] lemma gauss_eq_zero : gauss s x = 0 ↔ x = 0 :=
  ⟨fun h => by_contradiction fun hx => (gauss_pos s hx).ne' h, by rintro rfl; exact gauss_zero s⟩

@[fun_prop]
lemma continuous_gauss : Continuous (gauss s : B p R I → ℝ) :=
  (Theory.obj ..).continuous_gauss _

lemma continuousOn_gauss : ContinuousOn (fun s => gauss s x) I.carrier :=
  (Theory.obj ..).continuousOn_gauss _

lemma gauss_logConvex {s t a b : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    gauss (a * s + b * t) x ≤ (gauss s x) ^ a * (gauss t x) ^ b :=
  (Theory.obj ..).gauss_logConvex x hs ht ha hb hab

lemma gauss_antitone (h : I.plus) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    gauss t x ≤ gauss s x :=
  (Theory.obj ..).gauss_antitone h x hs ht hst

lemma gauss_le_max {a b s : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hs : s ∈ Set.Icc a b) :
    gauss s x ≤ max (gauss a x) (gauss b x) := by
  rw [← segment_eq_Icc (hs.1.trans hs.2)] at hs
  rcases hs with ⟨u, v, hu, hv, huv, rfl⟩
  refine (gauss_logConvex x ha hb hu hv huv).trans ?_
  let m := max (gauss a x) (gauss b x)
  have hm : 0 ≤ m := (gauss_nonneg ..).trans (le_max_left ..)
  calc
    _ ≤ m ^ u * m ^ v := mul_le_mul
      (Real.rpow_le_rpow (gauss_nonneg ..) (le_max_left ..) hu)
      (Real.rpow_le_rpow (gauss_nonneg ..) (le_max_right ..) hv)
      (Real.rpow_nonneg (gauss_nonneg ..) _) (Real.rpow_nonneg hm _)
    _ = m := by rw [← Real.rpow_add_of_nonneg hm hu hv, huv, Real.rpow_one]

section Bounded

variable [I.IsBounded]

lemma norm_le_iff (r : ℝ) : ‖x‖ ≤ r ↔ ∀ s ∈ I, gauss s x ≤ r :=
  (Theory.obj ..).norm_le_iff ..

lemma gauss_le_norm {s : ℝ} (hs : s ∈ I) : gauss s x ≤ ‖x‖ :=
  (Theory.obj ..).gauss_le_norm x hs

lemma norm_eq_max {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (bounds : ∀ s ∈ I, a ≤ s ∧ (¬ I.plus → s ≤ b)) :
    ‖x‖ = max (gauss a x) (gauss b x) := by
  refine le_antisymm ((norm_le_iff ..).mpr (fun s hs => ?_))
    (max_le (gauss_le_norm x ha) (gauss_le_norm x hb))
  by_cases h : I.plus
  · exact (gauss_antitone x h ha hs (bounds s hs).1).trans (le_max_left ..)
  exact gauss_le_max x ha hb ⟨(bounds s hs).1, (bounds s hs).2 h⟩

lemma exists_gauss_eq_norm : ∃ s ∈ I, gauss s x = ‖x‖ := by
  obtain ⟨a, ha, b, hb, _, bounds⟩ := Region.IsBounded.bounds (I := I)
  rw [norm_eq_max x ha hb bounds]
  rcases le_total (gauss a x) (gauss b x) with h | h
  · exact ⟨b, hb, (max_eq_right h).symm⟩
  · exact ⟨a, ha, (max_eq_left h).symm⟩

lemma norm_lt_iff (r : ℝ) : ‖x‖ < r ↔ ∀ s ∈ I, gauss s x < r := by
  refine ⟨fun h s hs => lt_of_le_of_lt (gauss_le_norm x hs) h, fun h => ?_⟩
  obtain ⟨s, hs, e⟩ := exists_gauss_eq_norm x
  exact e ▸ h s hs

instance : NormPowClass (B p R I) where
  norm_pow_eq x n := by
    refine le_antisymm ((norm_le_iff ..).mpr ?_) ?_
    · intro s hs
      rw [gauss_pow]
      exact pow_le_pow_left₀ (gauss_nonneg ..) (gauss_le_norm x hs) _
    · obtain ⟨s, hs, e⟩ := exists_gauss_eq_norm x
      rw [← e, ← gauss_pow]
      exact gauss_le_norm _ hs

lemma norm_res_le [J.IsBounded] (h : J ≤ I) : ‖res p R h x‖ ≤ ‖x‖ :=
  (norm_le_iff ..).mpr (fun _ hs => (gauss_res hs x).trans_le (gauss_le_norm x (h.1 hs)))

lemma norm_phi_le [J.IsBounded] (n : ℤ) (h : Region.Fits ((p : ℝ) ^ n) I J) :
    ‖phi p R n h x‖ ≤ ‖x‖ :=
  (norm_le_iff ..).mpr (fun _ hs => (gauss_phi hs x).trans_le (gauss_le_norm x (h.1 _ hs)))

end Bounded

variable {a b : ℝ} {ha : 0 < a} {hab : a ≤ b}

lemma norm_Icc (x : B p R (.Icc a b ha hab)) : ‖x‖ = max (gauss a x) (gauss b x) :=
  norm_eq_max x ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ (fun _ hs => ⟨hs.1, fun _ => hs.2⟩)

lemma norm_circle (x : B p R (.circle a ha)) : ‖x‖ = gauss a x := by
  rw [norm_Icc, max_self]

lemma norm_unit (x : B p R .unit) : ‖x‖ = gauss 1 x := norm_circle x

instance [NormMulClass R] : NormMulClass (B p R (.circle a ha)) where
  norm_mul x y := by rw [norm_circle, norm_circle, norm_circle, gauss_mul]

lemma norm_plusTail (x : B p R (.plusTail a ha)) : ‖x‖ = gauss a x := by
  have ha' : a ∈ Region.plusTail a ha := le_refl a
  rw [norm_eq_max x ha' ha' (fun _ hs => ⟨hs, fun hn => (hn trivial).elim⟩), max_self]

instance [NormMulClass R] : NormMulClass (B p R (.plusTail a ha)) where
  norm_mul x y := by rw [norm_plusTail, norm_plusTail, norm_plusTail, gauss_mul]

section Teich

@[simp] lemma teich_zero : teich p I (0 : R) = 0 := (Theory.obj ..).teich_zero
@[simp] lemma teich_one : teich p I (1 : R) = 1 := (Theory.obj ..).teich_one

lemma teich_mul (x y : R) (hx : I.plus → ‖x‖ ≤ 1) (hy : I.plus → ‖y‖ ≤ 1) :
    teich p I (x * y) = teich p I x * teich p I y :=
  (Theory.obj ..).teich_mul x y hx hy

lemma teich_pow (x : R) (hx : I.plus → ‖x‖ ≤ 1) (n : ℕ) :
    teich p I (x ^ n) = teich p I x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, teich_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, teich_mul _ _ _ hx, ih]
    intro h
    rw [norm_pow_eq]
    exact pow_le_one₀ (norm_nonneg _) (hx h)

lemma gauss_teich {s : ℝ} (hs : s ∈ I) (x : R) (hx : I.plus → ‖x‖ ≤ 1) :
    gauss s (teich p I x) = ‖x‖ ^ s :=
  (Theory.obj ..).gauss_teich hs x hx

@[fun_prop]
lemma continuous_teich : Continuous (teich p I : R → B p R I) :=
  (Theory.obj ..).continuous_teich

end Teich

section Topology

variable {α : Type*} {l : Filter α} {f : α → B p R I}

lemma tendsto_zero_iff : Tendsto f l (𝓝 0) ↔
    ∀ s ∈ I, Tendsto (fun a => gauss s (f a)) l (𝓝 0) := by
  constructor
  · intro h s _
    simpa only [gauss_zero, Function.comp_def] using ((continuous_gauss s).tendsto 0).comp h
  · intro h
    exact (Theory.obj ..).tends_zero (fun s hs => tendsto_map'_iff.mpr (h s hs))

lemma tendsto_iff : Tendsto f l (𝓝 x) ↔
    ∀ s ∈ I, Tendsto (fun a => gauss s (f a - x)) l (𝓝 0) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff]

/-- Additive subgroup for the open gauss-ball. -/
def gaussBall (s : ℝ) {ε : ℝ} (hε : 0 < ε) : OpenAddSubgroup (B p R I) where
  carrier := {x | gauss s x < ε}
  add_mem' hx hy := (gauss_add ..).trans_lt (max_lt hx hy)
  zero_mem' := (gauss_zero s).trans_lt hε
  neg_mem' hx := (gauss_neg ..).trans_lt hx
  isOpen' := isOpen_lt (continuous_gauss s) continuous_const

instance : NonarchimedeanAddGroup (B p R I) where
  is_nonarchimedean U hU := by
    have hi : (⨅ V : OpenAddSubgroup (B p R I), 𝓟 (V : Set (B p R I))) ≤ 𝓝 0 := by
      refine (Theory.obj ..).tends_zero (fun s _ => ?_)
      change Tendsto (gauss s) _ _
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      exact mem_iInf_of_mem (gaussBall s hε) (fun x hx => by
        change dist (gauss s x) 0 < _
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (gauss_nonneg ..)])
    have h := hi hU
    rw [mem_iInf_of_directed] at h
    · exact h
    · exact fun V W => ⟨V ⊓ W, principal_mono.mpr (fun _ hx => hx.1),
        principal_mono.mpr (fun _ hx => hx.2)⟩

lemma summable_iff : Summable f ↔ ∀ s ∈ I, Tendsto (fun a => gauss s (f a)) cofinite (𝓝 0) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff]

end Topology

section Bounds

variable {α : Type*} {s r : ℝ}

lemma gauss_sum_le (hr : 0 ≤ r) {t : Finset α} {f : α → B p R I}
    (h : ∀ i ∈ t, gauss s (f i) ≤ r) : gauss s (∑ i ∈ t, f i) ≤ r :=
  Finset.sum_induction f (fun x => gauss s x ≤ r)
    (fun _ _ hx hy => (gauss_add ..).trans (max_le hx hy)) ((gauss_zero s).trans_le hr) h

lemma gauss_tsum_le (hr : 0 ≤ r) {f : α → B p R I}
    (h : ∀ i, gauss s (f i) ≤ r) : gauss s (∑' i, f i) ≤ r := by
  by_cases hf : Summable f
  · exact (isClosed_le (continuous_gauss s) continuous_const).mem_of_tendsto hf.hasSum
      (.of_forall fun _ => gauss_sum_le hr (fun i _ => h i))
  rw [tsum_eq_zero_of_not_summable hf, gauss_zero]
  exact hr

lemma gauss_eq_of_sub_lt (h : gauss s (x - y) < gauss s y) : gauss s x = gauss s y := by
  refine le_antisymm ?_ ?_
  · nth_rw 1 [← sub_add_cancel x y]
    exact (gauss_add ..).trans (max_le h.le le_rfl)
  · by_contra! hh
    have := (gauss_sub s x (x - y)).trans_lt (max_lt hh h)
    rw [sub_sub_cancel] at this
    exact lt_irrefl _ this

end Bounds

end OAI.ArithmeticGeometry.Langlands.FF.B
