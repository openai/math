module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Tuning

/-!
# Perturbation by toggling one coefficient per column

`Toggle.excellent`: finite ultrametric linear algebra trick.
Fixed set s of identity columns; other columns can
each be toggled (add t to any one entry).
Maximize norm_det over toggles, yielding B.

* Norm > 0 attainable since toggles span each column.
  Formal: if all such determinants vanish, can inductively
  restore identity columns at any desired labels (helper
  `det_test` applied with zero allowance).
* Now `det_test` bounds inverse coefficients on nonfixed
  rows by inverse tap norm via Cramer.
* `finish` recovers fixed rows too via B B⁻¹ = 1.

Apply to sequences and taps of amplitude a^k in
`tuned`: success certificate + admissible entries implies
invertible with admissible inverse (`Tune`).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

namespace Toggle

open Matrix

variable {ι K : Type} [Fintype ι] [DecidableEq ι]
    [NormedField K] [IsUltrametricDist K]

@[expose] def tap (t : K) : Option ι → ι → K
  | none => 0
  | some j => Pi.single j t

variable (A : Matrix ι ι K) (t : K) (s : Set ι)

/-- Allowed columns: fixed on s; elsewhere add t to any entry or leave unchanged. -/
@[expose] def Allowed (j : ι) (x : ι → K) : Prop :=
  ∃ i, (j ∈ s → i = none) ∧ x = (A.col j) + tap t i

@[expose] def AllowedAll (B : Matrix ι ι K) : Prop :=
  ∀ j, Allowed A t s j (B.col j)

omit [IsUltrametricDist K] in
lemma finite : Set.Finite {B | AllowedAll A t s B} := by
  let f (v : ι → Option ι) := A + of fun i j => tap t (v j) i
  refine (Set.finite_range f).subset fun B h => ?_
  change ∀ j, Allowed A t s j (B.col j) at h
  unfold Allowed at h
  choose v z b using h
  exact ⟨v, Matrix.ext fun i j => (congrFun (b j) i).symm⟩

lemma det_test (B : Matrix ι ι K) (j) (hj : j ∉ s) {r}
    (h : ∀ v, Allowed A t s j v → ‖(B.updateCol j v).det‖ ≤ r) (i) :
    ‖t‖ * ‖(B.updateCol j (Pi.single i 1)).det‖ ≤ r := by
  let x := A.col j
  let y : ι → K := Pi.single i t
  have l := h (x + y) ⟨some i, by simp [hj], rfl⟩
  have m := h x ⟨none, by simp, (add_zero _).symm⟩
  have e : y = t • Pi.single i 1 := by
    funext k
    by_cases h : k = i <;> simp [y, h]
  rw [det_updateCol_add, e, det_updateCol_smul] at l
  rw [← norm_mul, ← neg_add_cancel_left ((B.updateCol j x).det) (_ * _)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by simpa) l)

variable (fixed : ∀ j ∈ s, A.col j = Pi.single j 1)
include fixed in
lemma possible (nz : t ≠ 0) : ∃ B, AllowedAll A t s B ∧ B.det ≠ 0 := by
  by_contra! h
  have aux (u : Finset ι) (B : Matrix ι ι K)
      (good : ∀ j, Allowed A t s j (B.col j) ∨
        j ∈ u ∧ j ∉ s ∧ B.col j = Pi.single j 1) : B.det = 0 := by
    induction u using Finset.induction_on generalizing B with
    | empty => apply h; intro j; simpa using good j
    | @insert j u hj ih =>
        have others := fun k (ne : k ≠ j) => (good k).imp_right fun p =>
          And.intro ((Finset.mem_insert.mp p.1).resolve_left ne) p.2
        rcases good j with a | ⟨_, js, e⟩
        · apply ih
          intro k
          rcases eq_or_ne k j with rfl | ne
          exacts [.inl a, others k ne]
        have d : ∀ v, Allowed A t s j v → ‖(B.updateCol j v).det‖ ≤ 0 := by
          intro v av
          rw [ih, norm_zero]
          intro k
          rcases eq_or_ne k j with rfl | ne
          · rw [show (B.updateCol k v).col k = v from funext fun _ => updateCol_self]
            exact .inl av
          · rw [show (B.updateCol j v).col k = B.col k from funext fun _ => updateCol_ne ne]
            exact others k ne
        have l := det_test A t s B j js d j
        have eq : B.updateCol j (B.col j) = B := updateCol_eq_self _ _
        rw [← e, eq] at l
        exact norm_le_zero_iff.mp ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr nz)).mp
          (l.trans_eq (mul_zero _).symm))
  apply one_ne_zero (α := K)
  rw [← det_one (n := ι)]
  apply aux Finset.univ
  intro j
  have e : (1 : Matrix ι ι K).col j = Pi.single j 1 := by
    funext i; simp [one_apply, Pi.single_apply]
  rw [e]
  by_cases js : j ∈ s
  · rw [← fixed j js]
    exact .inl ⟨none, by simp, (add_zero _).symm⟩
  · exact .inr ⟨Finset.mem_univ _, js, rfl⟩

lemma finish (B : Matrix ι ι K) (nz : IsUnit B.det) {b c : ℝ} (bc : 1 ≤ b) (cc : 1 ≤ c)
    (bound : ∀ i j, ‖B i j‖ ≤ b)
    (fix : ∀ j ∈ s, B.col j = Pi.single j 1)
    (inv : ∀ i, i ∉ s → ∀ j, ‖B⁻¹ i j‖ ≤ c)
    (i j) : ‖B⁻¹ i j‖ ≤ b * c := by
  have big : c ≤ b * c := by nlinarith
  by_cases hi : i ∈ s
  swap; · exact (inv i hi j).trans big
  have x := congrArg (fun M : Matrix ι ι K => M i j) (B.mul_nonsing_inv nz)
  have f (k) (hk : k ∈ s) : B i k = if i = k then 1 else 0 := by
    simpa [Pi.single_apply] using congrFun (fix k hk) i
  rw [mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), f i hi,
    ite_eq_left rfl, one_mul, one_apply] at x
  rw [eq_sub_of_add_eq x, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · split <;> simp <;> linarith
  · rw [norm_neg]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith)
    intro k hk
    by_cases g : k ∈ s
    · rw [f k g, ite_eq_right (Finset.mem_erase.mp hk).1.symm, zero_mul, norm_zero]
      linarith
    · rw [norm_mul]
      exact mul_le_mul (bound _ _) (inv k g j) (norm_nonneg _) (by linarith)

structure Success (B : Matrix ι ι K) : Prop where
  unit : IsUnit B.det
  bound (b : ℝ) : 1 ≤ b → (∀ i j, ‖B i j‖ ≤ b) → ∀ i j, ‖B⁻¹ i j‖ ≤ b * ‖t‖⁻¹

include fixed in
lemma excellent (nz : t ≠ 0) (sm : ‖t‖ ≤ 1) :
    ∃ B, AllowedAll A t s B ∧ Success t B := by
  obtain ⟨B₀, ok, pos⟩ := possible A t s fixed nz
  obtain ⟨B, best, max⟩ := Set.exists_max_image _ (fun M => ‖Matrix.det M‖) (finite A t s)
    ⟨B₀, ok⟩
  change AllowedAll _ _ _ _ at best
  have d := (norm_pos_iff.mpr pos).trans_le (max B₀ ok)
  have u := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp d)
  refine ⟨B, best, u, fun b bc bound => finish s B u bc ?_ bound ?_ ?_⟩
  · exact (one_le_inv₀ (norm_pos_iff.mpr nz)).mpr sm
  · intro j hj
    obtain ⟨i, tax, e⟩ := best j
    rw [e, tax hj, tap, add_zero, fixed j hj]
  · intro j hj i
    have r (v) (av : Allowed A t s j v) : ‖(B.updateCol j v).det‖ ≤ ‖B.det‖ := by
      apply max
      intro k
      rcases eq_or_ne k j with rfl | ne
      · rw [show (B.updateCol k v).col k = v from funext fun _ => updateCol_self]
        exact av
      · rw [show (B.updateCol j v).col k = B.col k from funext fun _ => updateCol_ne ne]
        exact best k
    have l := det_test A t s B j hj r i
    have eq := B.det_smul_inv_mulVec_eq_cramer (Pi.single i 1) u
    rw [mulVec_single_one] at eq
    have e : (B.updateCol j (Pi.single i 1)).det = B.det * B⁻¹ j i :=
      congrFun eq.symm j
    rw [e, norm_mul, mul_left_comm] at l
    rw [← one_div, le_div_iff₀' (norm_pos_iff.mpr nz)]
    exact (mul_le_mul_iff_right₀ d).mp (l.trans_eq (mul_one _).symm)

omit [IsUltrametricDist K] in
lemma inv_mem (E : Subfield K) (ad : IsUnit A.det) (a : ∀ i j, A i j ∈ E) (i j) :
    A⁻¹ i j ∈ E := by
  let B : Matrix ι ι E := of fun i j => ⟨A i j, a i j⟩
  have e : E.subtype.mapMatrix B = A := rfl
  have nz : IsUnit B.det := by
    rw [← e, ← E.subtype.map_det] at ad
    exact isUnit_iff_ne_zero.mpr fun h => ad.ne_zero (by rw [h, map_zero])
  have x : E.subtype.mapMatrix B⁻¹ = A⁻¹ := by
    calc
      _ = E.subtype.mapMatrix B⁻¹ * A * A⁻¹ := by rw [mul_assoc, mul_nonsing_inv _ ad, mul_one]
      _ = _ := by rw [← e, ← map_mul, nonsing_inv_mul _ nz, map_one, one_mul]
  rw [← x]
  exact (B⁻¹ i j).property

variable {p : ℕ} [Fact p.Prime] {X : Block}

lemma tuned (B : Ink X X (Cp p)) (blue : B.Blue) {c : ℝ} (bound : B.Bound c)
    (a : Cp p) (nz : a ≠ 0) (h : ∀ k, Success (a^k) (B k)) :
    ∃ r, Tune B r := by
  let d := max (c+1) 0
  have cd : c < d := lt_of_lt_of_le (by linarith : c < c+1) (le_max_left ..)
  have d0 : 0 ≤ d := le_max_right ..
  refine ⟨max c (d - Real.log ‖a‖), blue, ?_, fun k => (B k)⁻¹, ?_, ?_,
    funext (fun k => nonsing_inv_mul _ (h k).unit),
    funext (fun k => mul_nonsing_inv _ (h k).unit)⟩
  · exact bound.mono (le_max_left ..)
  · filter_upwards [blue] with E g k
    exact inv_mem _ E (h k).unit (g k)
  · intro r hr
    have dr : d - Real.log ‖a‖ ≤ r := (le_max_right ..).trans hr.le
    filter_upwards [bound d cd] with k g i j
    apply ((h k).bound _ (Real.one_le_exp (by positivity)) g i j).trans
    apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right dr (by positivity)))
    rw [sub_mul, Real.exp_sub, mul_comm (Real.log _), Real.exp_nat_mul,
      Real.exp_log (norm_pos_iff.mpr nz), norm_pow, div_eq_mul_inv]

end Toggle

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
