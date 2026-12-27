module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.HMon
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rank and size of pencil jet matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Pencil

open Module Filter
open scoped Topology

variable (P : Pencil)

lemma order_expansion_le_aux (p : P.Point) {d : ℕ} {s : P.Mon →₀ AlgebraicClosure ℚ}
    (hs : P.Pure s d) (hne : s ≠ 0) :
    (P.expansion p s).order ≤ (↑(d * P.deg) : ℕ∞) := by
  obtain ⟨D,hD,h⟩ := P.good.divisor _ _ hs hne
  rw [hD, ← h, Nat.cast_le]
  by_cases hp : D p = 0
  · simp [hp]
  exact Finset.single_le_sum (f:=D) (fun _ _=>Nat.zero_le _) (Finsupp.mem_support_iff.mpr hp)

lemma rank_taylor_lower (p : P.Point) (d m : ℕ) :
    Fintype.card (P.HMon d) ≤ (P.taylor p d m).rank + (d * P.deg + 1 - m) := by
  let h := (P.taylor p d m).mulVecLin
  rw [← Module.finrank_pi (AlgebraicClosure ℚ), ← h.finrank_range_add_finrank_ker]
  refine Nat.add_le_add_left ?_ _
  let e : h.ker →ₗ[AlgebraicClosure ℚ] (Fin (d * P.deg + 1 - m) → AlgebraicClosure ℚ) :=
    LinearMap.pi fun i => (PowerSeries.coeff (m + i.val)).comp <|
      (P.expansion p).comp <| (P.inflate d).comp h.ker.subtype
  have hi : Function.Injective e := by
    rw [injective_iff_map_eq_zero e]
    intro x hx
    apply Subtype.ext
    apply P.inflate_injective d
    rw [ZeroMemClass.coe_zero, map_zero]
    by_contra hne
    have hu := P.order_expansion_le_aux p (P.pure_inflate d x.1) hne
    have hl : (↑(d * P.deg + 1) : ℕ∞) ≤ (P.expansion p (P.inflate d x.1)).order := by
      apply PowerSeries.nat_le_order
      intro i hi
      by_cases hs : i < m
      · rw [← P.taylor_mulVec p d m x.1 ⟨i,hs⟩]
        exact congrFun (LinearMap.mem_ker.mp x.2) ⟨i,hs⟩
      conv_lhs => rw [show i = m + (i-m) by omega]
      exact congrFun hx ⟨i-m, by omega⟩
    exact Nat.not_succ_le_self _ (Nat.cast_le.mp <| hl.trans hu)
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

lemma power_upper {a : ℚ} (ha : 0 ≤ a) (k : ℕ) :
    (P.power a k : ℝ) * P.deg ≤ (a : ℝ) * k := by
  have hd : 0 < P.deg := Fintype.card_pos_iff.mpr ⟨P.unit⟩
  have : (P.power a k : ℚ) * P.deg ≤ a * k :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  exact_mod_cast this

lemma power_lower (a : ℚ) (k : ℕ) :
    (a : ℝ) * k < ((P.power a k : ℝ) + 1) * P.deg := by
  have hd : 0 < P.deg := Fintype.card_pos_iff.mpr ⟨P.unit⟩
  have : a * k < ((P.power a k : ℚ) + 1) * P.deg :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  exact_mod_cast this

lemma card_hMon_power_upper {a : ℚ} (ha : 0 ≤ a) (k : ℕ) :
    (Fintype.card (P.HMon (P.power a k)) : ℝ) ≤ (a : ℝ) * k + P.deg := by
  calc
    _ ≤ ((P.power a k : ℝ) + 1) * P.deg := by exact_mod_cast P.card_hMon_upper _
    _ ≤ _ := by rw [add_mul, one_mul]; gcongr 1; apply P.power_upper ha

lemma card_hMon_power_lower (a : ℚ) (k : ℕ) :
    (a : ℝ) * k ≤ (Fintype.card (P.HMon (P.power a k)) : ℝ) + (∑ g, P.start g : ℕ) :=
  (P.power_lower a k).le.trans (by exact_mod_cast P.card_hMon_lower _)

lemma rank_taylor_power_upper (p : P.Point) {a : ℚ} (ha : 0 ≤ a) (k m : ℕ) :
    ((P.taylor p (P.power a k) m).rank : ℝ) ≤ min ((a : ℝ) * k) m + P.deg := by
  rw [← min_add_add_right]
  apply le_min
  · exact (Nat.cast_le.mpr (Matrix.rank_le_card_width _)).trans (P.card_hMon_power_upper ha k)
  · refine le_add_of_le_of_nonneg (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    simpa using Matrix.rank_le_card_height (P.taylor p (P.power a k) m)

lemma rank_taylor_power_lower (p : P.Point) (a : ℚ) (k m : ℕ) :
    min ((a : ℝ) * k) m ≤
      ((P.taylor p (P.power a k) m).rank : ℝ) + (∑ g, P.start g : ℕ) := by
  have hd : 0 < P.deg := Fintype.card_pos_iff.mpr ⟨P.unit⟩
  cases le_total m (P.power a k * P.deg + 1) with
  | inl h =>
    refine (min_le_right _ _).trans ?_
    norm_cast
    have h1 := P.card_hMon_lower (P.power a k)
    rw [add_mul, one_mul] at h1
    have h2 := P.rank_taylor_lower p (P.power a k) m
    omega
  | inr h =>
    have h2 := P.rank_taylor_lower p (P.power a k) m
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero] at h2
    exact (min_le_left _ _).trans ((P.card_hMon_power_lower a k).trans
      (by gcongr))

variable {ι : Type*} {l : Filter ι} {k : ι → ℕ}

private lemma ratio_squeeze (hk : Tendsto k l atTop)
    {f g : ι → ℝ} {b : ℝ} (hg : Tendsto (fun n => g n / k n) l (𝓝 b))
    (C D : ℝ) (hl : ∀ n, g n ≤ f n + C) (hu : ∀ n, f n ≤ g n + D) :
    Tendsto (fun n => f n / k n) l (𝓝 b) := by
  have hk' : Tendsto (fun n => (k n : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hk
  have h1 := hg.sub (hk'.const_div_atTop C)
  have h2 := hg.add (hk'.const_div_atTop D)
  rw [sub_zero] at h1
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => ?_) (fun n => ?_)
  · rw [← sub_div]; gcongr; exact sub_le_iff_le_add.mpr (hl n)
  · rw [← add_div]; gcongr; exact hu n

lemma tendsto_card_hMon {a : ℚ} (ha : 0 ≤ a) (hk : Tendsto k l atTop) :
    Tendsto (fun n => (Fintype.card (P.HMon (P.power a (k n))) : ℝ) / k n)
      l (𝓝 (a : ℝ)) := by
  refine ratio_squeeze hk ?_ _ _
    (fun n => P.card_hMon_power_lower a (k n))
    (fun n => P.card_hMon_power_upper ha (k n))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  rw [mul_div_cancel_right₀ _ (by positivity)]

lemma tendsto_rank_taylor (p : P.Point) {a : ℚ} (ha : 0 ≤ a)
    (hk : Tendsto k l atTop) {m : ι → ℕ} {s : ℝ}
    (hm : Tendsto (fun n => (m n : ℝ) / k n) l (𝓝 s)) :
    Tendsto (fun n => ((P.taylor p (P.power a (k n)) (m n)).rank : ℝ) / k n)
      l (𝓝 (min (a : ℝ) s)) := by
  refine ratio_squeeze hk ?_ _ _
    (fun n => P.rank_taylor_power_lower p a (k n) (m n))
    (fun n => P.rank_taylor_power_upper p ha (k n) (m n))
  refine (tendsto_const_nhds.min hm).congr' ?_
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hn
  rw [← min_div_div_right (Nat.cast_nonneg _), mul_div_cancel_right₀ _ (by positivity)]

end BSD.P2.Pencil

namespace BSD.Linear

open Module

variable {K L m n : Type*} [Field K] [Field L] [Fintype m] [Fintype n]

lemma rankFactor (A : Matrix m n K) :
    ∃ (B : Matrix m (Fin A.rank) K) (C : Matrix (Fin A.rank) n K)
      (D : Matrix (Fin A.rank) m K) (E : Matrix n (Fin A.rank) K),
      B * C = A ∧ D * A * E = 1 := by
  classical
  let f := Matrix.toLin' A
  let e : f.range ≃ₗ[K] (Fin A.rank → K) := (finBasis K f.range).equivFun
  let b := f.range.subtype ∘ₗ e.symm.toLinearMap
  let c := e.toLinearMap ∘ₗ f.rangeRestrict
  obtain ⟨d,hd⟩ := b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (Subtype.val_injective.comp e.symm.injective))
  obtain ⟨g,hg⟩ := c.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)))
  have h : b ∘ₗ c = f := by
    ext x; simp [b,c]
  exact ⟨Matrix.toLin'.symm b, Matrix.toLin'.symm c,
    Matrix.toLin'.symm d, Matrix.toLin'.symm g, Matrix.toLin'.injective (by
      simpa only [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply] using h),
    Matrix.toLin'.injective (by
      rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_one,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change (d ∘ₗ f) ∘ₗ g = _
      rw [← h, ← LinearMap.comp_assoc, hd, LinearMap.id_comp, hg])⟩

lemma rank_map (A : Matrix m n K) (e : K →+* L) : (A.map e).rank = A.rank := by
  obtain ⟨b,c,d,f,h₁,h₂⟩ := rankFactor A
  apply le_antisymm
  · have hb := Matrix.rank_le_card_width (b.map e)
    rw [Fintype.card_fin] at hb
    have h := (Matrix.rank_mul_le_left (b.map e) (c.map e)).trans hb
    rw [← Matrix.map_mul, h₁] at h
    exact h
  · have h := (Matrix.rank_mul_le_left (d.map e * A.map e) (f.map e)).trans
      (Matrix.rank_mul_le_right _ _)
    rw [← Matrix.map_mul, ← Matrix.map_mul, h₂, Matrix.map_one e (map_zero _) (map_one _),
      Matrix.rank_one, Fintype.card_fin] at h
    exact h

omit [Fintype m]

lemma rank_add_le (A B : Matrix m n K) :
    (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  refine (Submodule.finrank_mono ?_).trans (Nat.le_add_right _ _)
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩, (Matrix.add_mulVec _ _ x).symm⟩

lemma rank_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

end BSD.Linear

end OAI.NumberTheory.BirchSwinnertonDyer
