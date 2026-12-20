module

public import OAI.Analysis.Nonarchimedean.SphericalCompleteness
public import OAI.Analysis.Nonarchimedean.NormedSpace.Orthogonality
public import OAI.Analysis.Nonarchimedean.Basic
public import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Nearly orthogonal bases

Every finite dimensional ultrametric (semi)normed vector space over a complete
nonarchimedean field admits arbitrarily nearly orthogonal bases.
If the field is spherically complete we can achieve exact orthogonality.

We give a triangular construction. Starting from a tuple, we make shear moves
to orthogonalize it; hence this also works e.g. for a basis adapted to a flag.
No nonvanishing assumption is necessary, so in particular this works uniformly
for seminormed as well as normed spaces.
-/

@[expose] public section

namespace OAI.Analysis.Nonarchimedean.NormedSpace

open IsUltrametricDist Module

open Filter in
/-- Approximate spherical completeness, with radii multiplied by `D > 1`. -/
lemma exists_approx_center {X ι : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [Nonempty ι] {D : ℝ} (hD : 1 < D) (c : ι → X) (r : ι → ℝ)
    (h : ∀ i j, dist (c i) (c j) ≤ max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) ≤ D * r i := by
  have hD0 := (zero_lt_one.trans hD).le
  have hr (i : ι) : 0 ≤ r i := by simpa using h i i
  have hb : BddBelow (Set.range r) := ⟨0, Set.forall_mem_range.mpr hr⟩
  by_cases hpos : 0 < sInf (Set.range r)
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt (Set.range_nonempty r)
      (lt_mul_of_one_lt_left hpos hD)
    exact ⟨c i, fun j => (h i j).trans (max_le
      (hi.le.trans (mul_le_mul_of_nonneg_left (csInf_le hb (Set.mem_range_self j)) hD0))
      (le_mul_of_one_le_left (hr _) hD.le))⟩
  obtain ⟨u, -, hu, hu'⟩ := exists_seq_tendsto_sInf (Set.range_nonempty r) hb
  choose t ht using hu'
  have hc : CauchySeq (c ∘ t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_order.mp hu).2 _ ((not_lt.mp hpos).trans_lt hε))
    refine ⟨n, fun i hi j hj => (h _ _).trans_lt ?_⟩
    rw [ht, ht]
    exact max_lt (hn i hi) (hn j hj)
  have : Nonempty X := ⟨c (t 0)⟩
  refine ⟨atTop.limUnder (c ∘ t), fun i => ?_⟩
  have hlim := le_of_tendsto_of_tendsto'
    (hc.tendsto_limUnder.dist (tendsto_const_nhds (x := c i)))
    (hu.max (tendsto_const_nhds (x := r i))) (fun n => by
      dsimp only [Function.comp_apply]
      rw [← ht]
      exact h _ _)
  rw [max_eq_right (csInf_le hb (Set.mem_range_self i))] at hlim
  exact hlim.trans (le_mul_of_one_le_left (hr _) hD.le)

section Step

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

private lemma center_scaled {ι : Type*} [Nonempty ι]
    (c : ι → K) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    {C D w : ℝ} (hw : 0 ≤ w) (hC : 0 < C) (hD : C ≤ D)
    (hCD : C < D ∨ SphericallyComplete K)
    (h : ∀ i j, dist (c i) (c j) * w ≤ C * max (r i) (r j)) :
    ∃ x, ∀ i, dist x (c i) * w ≤ D * r i := by
  rcases hw.eq_or_lt with hw|hw
  · subst w
    exact ⟨0, fun i => by rw [mul_zero]; exact mul_nonneg (hC.le.trans hD) (hr i)⟩
  let s (i : ι) := C * r i / w
  have hs (i j) : dist (c i) (c j) ≤ max (s i) (s j) := by
    rcases le_total (r i) (r j) with hij|hij
    · apply le_max_of_le_right
      exact (le_div_iff₀ hw).mpr (by simpa only [max_eq_right hij] using h i j)
    · apply le_max_of_le_left
      exact (le_div_iff₀ hw).mpr (by simpa only [max_eq_left hij] using h i j)
  rcases hCD with hlt|hsc
  · obtain ⟨x, hx⟩ := exists_approx_center ((one_lt_div hC).mpr hlt) c s hs
    refine ⟨x, fun i => (le_div_iff₀ hw).mp ((hx i).trans ?_)⟩
    dsimp [s]
    rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hC.ne']
  · obtain ⟨x, hx⟩ := SphericallyComplete.exists_dist_le c s hs
    exact ⟨x, fun i => ((le_div_iff₀ hw).mp (hx i)).trans
      (mul_le_mul_of_nonneg_right hD (hr i))⟩

/-- After subtracting a vector in the span, one can append `x` with any
larger distortion bound. Over a spherically complete field the old bound suffices. -/
lemma NearOrthogonal.exists_snoc {n : ℕ} {v : Fin n → E}
    {C D : ℝ} (hv : NearOrthogonal K C v)
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K)
    (x : E) :
    ∃ y : E, y ∈ Submodule.span K (Set.range v) ∧
      NearOrthogonal K D (Fin.snoc (α := fun _ => E) v (x - y)) := by
  let f : (Fin n → K) →ₗ[K] E :=
    ∑ i : Fin n, (LinearMap.proj i).smulRight (v i)
  have hf (a) : f a = ∑ i, a i • v i := by simp [f, LinearMap.sum_apply]
  have hb (a : Fin n → K) (i : Fin n) : ‖a i‖ * ‖v i‖ ≤ C * ‖f a‖ := by
    rw [hf]
    exact hv.bound_univ a i
  let r (a : Fin n → K) := dist x (f a)
  have hcoord (i : Fin n) :
      ∃ t : K, ∀ a : Fin n → K, dist t (a i) * ‖v i‖ ≤ D * r a := by
    refine center_scaled (fun a => a i) r (fun _ => dist_nonneg)
      (norm_nonneg (v i)) hv.pos hD hCD (fun a b => ?_)
    rw [dist_eq_norm]
    exact (hb (a - b) i).trans (mul_le_mul_of_nonneg_left (by
      rw [map_sub, ← dist_eq_norm]
      exact (IsUltrametricDist.dist_triangle_max _ x _).trans (by rw [dist_comm (f a)])) hv.nonneg)
  choose t ht using hcoord
  let z := x - f t
  have hbound1 (a : Fin n → K) (i : Fin n) :
      ‖a i‖ * ‖v i‖ ≤ D * ‖f a + z‖ := by
    specialize ht i (t - a)
    dsimp only [r, Pi.sub_apply] at ht
    rw [dist_eq_norm, sub_sub_cancel, map_sub, dist_eq_norm,
        sub_sub_eq_add_sub] at ht
    rwa [add_comm, sub_add_eq_add_sub]
  have hbound (a : Fin n → K) (b : K) (i : Fin n) :
      ‖a i‖ * ‖v i‖ ≤ D * ‖f a + b • z‖ := by
    by_cases h0 : b = 0
    · subst b
      rw [zero_smul, add_zero]
      exact (hb _ _).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr (inv_ne_zero h0))).mp
    have h := hbound1 (b⁻¹ • a) i
    rw [map_smul, Pi.smul_apply, norm_smul] at h
    rwa [mul_left_comm _ D, ← norm_smul b⁻¹ (f a + _), smul_add, inv_smul_smul₀ h0, ← mul_assoc]
  have hD1 := hv.one_le.trans hD
  have hlast (a : Fin n → K) (b : K) :
      ‖b‖ * ‖z‖ ≤ D * ‖f a + b • z‖ := by
    have ha : ‖f a‖ ≤ D * ‖f a + b • z‖ := by
      conv_lhs => rw [hf]
      exact norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (hv.nonneg.trans hD) (norm_nonneg _))
        fun i _ => by rw [norm_smul]; exact hbound _ _ _
    have h := norm_add_le_max (-f a) (f a + b • z)
    rw [neg_add_cancel_left, norm_neg, norm_smul] at h
    exact h.trans (max_le ha (le_mul_of_one_le_left (norm_nonneg _) hD1))
  refine ⟨f t, ?_, NearOrthogonal.of_univ hD1 ?_⟩
  · rw [hf]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  intro a i
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [← hf (fun j => a j.castSucc)]
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact hlast _ _
  | cast i => rw [Fin.snoc_castSucc]; exact hbound (fun j => a j.castSucc) _ _

end Step

section Shear
variable (K : Type*) [Ring K]
variable {E : Type*} [AddCommGroup E] [Module K E] {n : ℕ}

/-- Shear condition. For each slot, the difference is in the span of earlier slots
of the original tuple, expressed using submodules. -/
def IsShear (x y : Fin n → E) : Prop :=
  ∀ (p : Submodule K E) (i : Fin n), (∀ j < i, x j ∈ p) → y i - x i ∈ p

variable {K}
variable {x y : Fin n → E}

lemma IsShear.refl (x : Fin n → E) : IsShear K x x := by
  intro p i _
  rw [sub_self]
  exact p.zero_mem

lemma IsShear.mem (h : IsShear K x y)
    (p : Submodule K E) (i : Fin n) (hx : ∀ j ≤ i, x j ∈ p) : y i ∈ p := by
  have := p.add_mem (h p i (fun j hj => hx j hj.le)) (hx i le_rfl)
  rwa [sub_add_cancel] at this

lemma IsShear.symm (h : IsShear K x y) : IsShear K y x := by
  intro p i hy
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [← neg_sub]
    refine p.neg_mem (h p i fun j hj => ?_)
    have := p.add_mem (ih j hj (fun k hk => hy k (hk.trans hj))) (hy j hj)
    rwa [sub_add_cancel] at this

lemma IsShear.span_le (h : IsShear K x y) :
    Submodule.span K (Set.range y) ≤ Submodule.span K (Set.range x) := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h.mem _ i (fun j _ => Submodule.subset_span (Set.mem_range_self j))

lemma IsShear.span_eq (h : IsShear K x y) :
    Submodule.span K (Set.range y) = Submodule.span K (Set.range x) :=
  le_antisymm h.span_le h.symm.span_le

private lemma shear_snoc {x : Fin (n+1) → E}
    (h : IsShear K (fun i => x i.castSucc) y) (z : E)
    (hz : z ∈ Submodule.span K (Set.range y)) :
    IsShear K x (Fin.snoc (α := fun _ => E) y (x (Fin.last n) - z)) := by
  intro p i hx
  induction i using Fin.lastCases with
  | last =>
      rw [h.span_eq] at hz
      rw [Fin.snoc_last, sub_right_comm, sub_self, zero_sub]
      refine p.neg_mem ((?_ : Submodule.span K _ ≤ p) hz)
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hx _ (Fin.castSucc_lt_last j)
  | cast i =>
      rw [Fin.snoc_castSucc]
      exact h p i fun j hj => hx _ hj

end Shear

section GramSchmidt

variable {K E : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] {n : ℕ}

/-- Shear a tuple into a nearly orthogonal tuple, preserving an initial nearly orthogonal
segment. For spherical `K`, `D=C` is allowed. -/
theorem exists_shear_nearOrthogonal {m : ℕ} (hm : m ≤ n)
    (x : Fin n → E) {C D : ℝ}
    (hx : NearOrthogonal K C (fun i => x (Fin.castLE hm i)))
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K) :
    ∃ y : Fin n → E, NearOrthogonal K D y ∧ IsShear K x y ∧
      ∀ i : Fin m, y (Fin.castLE hm i) = x (Fin.castLE hm i) := by
  induction n, hm using Nat.le_induction generalizing D with
  | base => exact ⟨x, hx.mono hD, .refl x, fun _ => rfl⟩
  | succ n hn ih =>
      obtain ⟨d, hcd, hdD, hcd', hdD'⟩ : ∃ d, C ≤ d ∧ d ≤ D ∧
          (C < d ∨ SphericallyComplete K) ∧ (d < D ∨ SphericallyComplete K) := by
        rcases hCD with hlt|hsc
        · obtain ⟨d, hd1, hd2⟩ := exists_between hlt
          exact ⟨d, hd1.le, hd2.le, .inl hd1, .inl hd2⟩
        · exact ⟨C, le_rfl, hD, .inr hsc, .inr hsc⟩
      obtain ⟨y, hy, hxy, hfix⟩ := ih (fun i => x i.castSucc) hx hcd hcd'
      obtain ⟨z, hz, hz'⟩ := hy.exists_snoc hdD hdD' (x (Fin.last n))
      refine ⟨_, hz', shear_snoc hxy z hz, fun i => ?_⟩
      exact (Fin.snoc_castSucc (α := fun _ => E) _ y (Fin.castLE hn i)).trans (hfix i)

/-- Version for algebraic bases. -/
theorem exists_basis_shear_nearOrthogonal {m : ℕ} (hm : m ≤ n)
    (b : Basis (Fin n) K E) {C D : ℝ}
    (hb : NearOrthogonal K C (fun i => b (Fin.castLE hm i)))
    (hD : C ≤ D) (hCD : C < D ∨ SphericallyComplete K) :
    ∃ b' : Basis (Fin n) K E, NearOrthogonal K D b' ∧ IsShear K b b' ∧
      ∀ i : Fin m, b' (Fin.castLE hm i) = b (Fin.castLE hm i) := by
  obtain ⟨v, hv, hsh, hfix⟩ := exists_shear_nearOrthogonal hm b hb hD hCD
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by rw [hsh.span_eq, b.span_eq]
  have hcard : Fintype.card (Fin n) = finrank K E := (finrank_eq_card_basis b).symm
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hcard, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨hv, hsh, hfix⟩

variable (K E)

/-- Existence of arbitrarily nearly orthogonal bases. -/
theorem exists_nearOrthogonal_basis [FiniteDimensional K E] {C : ℝ} (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b := by
  obtain ⟨b, hb, -⟩ := exists_basis_shear_nearOrthogonal
    (Nat.zero_le _) (finBasis K E) (.isEmpty le_rfl) hC.le (.inl hC)
  exact ⟨b, hb⟩

end GramSchmidt

section Spherical

variable (K E : Type*) [NormedField K] [IsUltrametricDist K] [SphericallyComplete K]
  [SeminormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]

/-- Existence of orthogonal bases over a spherically complete field. -/
theorem exists_orthogonal_basis [FiniteDimensional K E] :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K 1 b := by
  obtain ⟨b, hb, -⟩ := exists_basis_shear_nearOrthogonal
    (Nat.zero_le _) (finBasis K E) (.isEmpty le_rfl) (le_refl 1) (.inr ‹_›)
  exact ⟨b, hb⟩

end Spherical

section Normalize

variable {K E ι : Type*} [NormedField K]
  [NormedAddCommGroup E] [NormedSpace K E]

lemma NearOrthogonal.unitsSMul {C : ℝ} {b : Basis ι K E}
    (hb : NearOrthogonal K C b) (u : ι → Kˣ) :
    NearOrthogonal K C (b.unitsSMul u) := by
  rw [show ⇑(b.unitsSMul u) = _ from funext (fun i => Basis.unitsSMul_apply i)]
  exact hb.smul (fun i => (u i : K))

variable [AllRadii K]

/-- Normalize a basis, not changing any entries already of norm one. -/
lemma exists_unitsSMul_basis_norm_eq_one (b : Basis ι K E) :
    ∃ u : ι → Kˣ, (∀ i, ‖(b.unitsSMul u) i‖ = 1) ∧ (∀ i, ‖b i‖ = 1 → u i = 1) := by
  have hu (i : ι) : ∃ x : Kˣ, ‖x • b i‖ = 1 ∧ (‖b i‖ = 1 → x = 1) := by
    by_cases hi : ‖b i‖ = 1
    · exact ⟨1, by rw [one_smul, hi], fun _ => rfl⟩
    have hi0 := norm_pos_iff.mpr (b.ne_zero i)
    obtain ⟨y, hy⟩ := AllRadii.exists_norm_eq (R := K) _ (inv_pos.mpr hi0)
    have hy0 := norm_pos_iff.mp ((inv_pos.mpr hi0).trans_eq hy.symm)
    refine ⟨Units.mk0 y hy0, ?_, fun h => (hi h).elim⟩
    change ‖y • b i‖ = _
    rw [norm_smul, hy, inv_mul_cancel₀ hi0.ne']
  choose u hu hfix using hu
  exact ⟨u, fun i => by rw [Basis.unitsSMul_apply]; exact hu i, hfix⟩

variable (K E) [IsUltrametricDist K] [IsUltrametricDist E] [FiniteDimensional K E]

theorem exists_nearOrthogonal_basis_norm_eq_one [CompleteSpace K] {C : ℝ} (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b ∧ ∀ i, ‖b i‖ = 1 := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E hC
  obtain ⟨u, hu, -⟩ := exists_unitsSMul_basis_norm_eq_one b
  exact ⟨_, hb.unitsSMul u, hu⟩

/-- Existence of orthonormal bases over spherically complete fields realizing all radii. -/
theorem exists_orthonormal_basis [SphericallyComplete K] :
    ∃ b : Basis (Fin (finrank K E)) K E, OrthonormalFamily K b := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  obtain ⟨u, hu, -⟩ := exists_unitsSMul_basis_norm_eq_one b
  exact ⟨_, hb.unitsSMul u, hu⟩

end Normalize

section Perturb

variable {K E ι : Type*} [NormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E]
  [Finite ι]
  {b : Basis ι K E} {C : ℝ}

/-- A tuple close enough to a nearly orthogonal basis is again a basis. -/
lemma NearOrthogonal.exists_basis_of_near {v : ι → E} {d : ℝ} (hb : NearOrthogonal K C b)
    (hd : 0 ≤ d) (hsmall : d * C < 1) (hv : ∀ i, ‖v i - b i‖ ≤ d * ‖b i‖) :
    ∃ b' : Basis ι K E, NearOrthogonal K C b' ∧ ⇑b' = v := by
  have hv' := hb.of_near hd hsmall hv
  have hpos (i : ι) : 0 < ‖v i‖ := by
    rw [hb.norm_eq_of_near hd hsmall hv]
    exact norm_pos_iff.mpr (b.ne_zero i)
  have hl := hv'.linearIndependent hpos
  let := Fintype.ofFinite ι
  have := b.finiteDimensional_of_finite
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hl
  have hsp : Submodule.span K (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hcard.symm.trans (finrank_eq_card_basis b).symm)
  refine ⟨Basis.mk hl hsp.ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨hv', rfl⟩

lemma NearOrthogonal.exists_basis_mem (hb : NearOrthogonal K C b)
    {s : Set E} (hs : Dense s) :
    ∃ b' : Basis ι K E, NearOrthogonal K C b' ∧ (∀ i, b' i ∈ s) ∧
      ∀ i, ‖b' i‖ = ‖b i‖ := by
  obtain ⟨d, hd, hd'⟩ := exists_between (one_div_pos.mpr hb.pos)
  have hsmall := (lt_div_iff₀ hb.pos).mp hd'
  choose v hv hv' using fun i =>
    hs.exists_dist_lt (b i) (mul_pos hd (norm_pos_iff.mpr (b.ne_zero i)))
  have hv'' (i : ι) : ‖v i - b i‖ ≤ d * ‖b i‖ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hv' i).le
  obtain ⟨b', hb', rfl⟩ := hb.exists_basis_of_near hd.le hsmall hv''
  exact ⟨b', hb', hv, hb.norm_eq_of_near hd.le hsmall hv''⟩

variable (K) [IsUltrametricDist K] [FiniteDimensional K E]

theorem exists_nearOrthogonal_basis_of_dense [CompleteSpace K]
    {s : Set E} (hs : Dense s) (hC : 1 < C) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K C b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_nearOrthogonal_basis K E hC
  obtain ⟨b', hb', h, -⟩ := hb.exists_basis_mem hs
  exact ⟨b', hb', h⟩

theorem exists_orthogonal_basis_of_dense [SphericallyComplete K]
    {s : Set E} (hs : Dense s) :
    ∃ b : Basis (Fin (finrank K E)) K E, NearOrthogonal K 1 b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_orthogonal_basis K E
  obtain ⟨b', hb', h, -⟩ := hb.exists_basis_mem hs
  exact ⟨b', hb', h⟩

theorem exists_orthonormal_basis_of_dense [SphericallyComplete K] [AllRadii K]
    {s : Set E} (hs : Dense s) :
    ∃ b : Basis (Fin (finrank K E)) K E, OrthonormalFamily K b ∧ ∀ i, b i ∈ s := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis K E
  obtain ⟨b', hb', h, hnorm⟩ := hb.exists_basis_mem hs
  exact ⟨b', ⟨hb', fun i => (hnorm i).trans (hb.norm_eq_one i)⟩, h⟩

end Perturb

end OAI.Analysis.Nonarchimedean.NormedSpace
