module

public import OAI.NumberTheory.Langlands.Body
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Abel
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-!
# Body calculus

Drift satisfies a triangle inequality. It is also compatible with the join (`+`) and
thick meet on bodies, up to doubling errors. The identity for volume on join and meet
also holds to within doubling errors.

See e.g. *constituents* J.2 or *graded-flags*.
-/

@[expose] public section
noncomputable section
open scoped Pointwise
namespace OAI.NumberTheory.Langlands.Body

open Combinatorics.Langlands

variable {W : Type*} [AddCommGroup W] (A B C : Body W)

@[simp] theorem vol_zero : (0 : Body W).vol = 0 := by simp [vol]
theorem vol_nonneg : 0 ≤ A.vol := logSize_nonneg _
theorem vol_top : (⊤ : Body W).vol = Real.log (Nat.card W) := logSize_univ

theorem vol_eq : A.vol = Real.log (Nat.card A) := by
  change A.vol = Real.log (Nat.card (A : Set W))
  rw [Nat.card_coe_set_eq]; rfl

@[simp] theorem zero_drift : (0 : Body W).drift A = 0 := by simp [drift]
@[simp] theorem drift_zero : A.drift 0 = A.vol := by simp [drift]
@[simp] theorem drift_top : A.drift ⊤ = 0 := by simp [drift]
@[simp] theorem err_zero : (0 : Body W).err = 0 := zero_drift _
@[simp] theorem err_top : (⊤ : Body W).err = 0 := drift_top _
@[simp] theorem err_subgroup (H : AddSubgroup W) : (subgroup H).err = 0 := by
  simp [err, drift]

theorem drift_swap : A.drift B + B.vol = B.drift A + A.vol := by
  simp [drift, add_comm A B]

theorem gap_comm : A.gap B = B.gap A := add_comm ..

theorem meet_comm : A.meet B = B.meet A := inf_comm ..
theorem meet_le_left : A.meet B ≤ A + A := inf_le_left
theorem meet_le_right : A.meet B ≤ B + B := inf_le_right

variable [Finite W]

theorem vol_mono : Monotone (vol (W := W)) :=
  fun _ _ h => logSize_mono h

theorem vol_add_le : (A+B).vol ≤ A.vol + B.vol :=
  logSize_add_le ..

theorem drift_le_vol : A.drift B ≤ A.vol := sub_le_iff_le_add.mpr (vol_add_le ..)

theorem drift_nonneg : 0 ≤ A.drift B :=
  sub_nonneg.mpr (vol_mono (le_add_left ..))

theorem sub_le_drift : A.vol - B.vol ≤ A.drift B :=
  sub_le_sub (vol_mono (le_add_right ..)) le_rfl

theorem drift_mono {A B : Body W} (h : A ≤ B) (C : Body W) : A.drift C ≤ B.drift C :=
  sub_le_sub (vol_mono (add_le_add h le_rfl)) le_rfl

theorem drift_le_err {A B : Body W} (h : A ≤ B) : A.drift B ≤ B.err := drift_mono h _

theorem err_nonneg : 0 ≤ A.err := drift_nonneg ..

theorem gap_nonneg : 0 ≤ A.gap B := add_nonneg (drift_nonneg ..) (drift_nonneg ..)

theorem drift_le_gap : A.drift B ≤ A.gap B := le_add_of_nonneg_right (drift_nonneg ..)

theorem abs_sub_le_gap : |A.vol - B.vol| ≤ A.gap B := by
  rw [abs_sub_le_iff]
  constructor
  · exact (sub_le_drift ..).trans (drift_le_gap ..)
  · rw [gap_comm]
    exact (sub_le_drift ..).trans (drift_le_gap ..)

theorem ncard_pos : 0 < (A : Set W).ncard := (Set.ncard_pos (Set.toFinite _)).mpr A.nonempty

/-- Ruzsa triangle in log form. -/
theorem ruzsa : (A+C).vol + B.vol ≤ (A+B).vol + (B+C).vol := by
  classical
  let := Fintype.ofFinite W
  have h := Finset.ruzsa_triangle_inequality_add_add_add
    (A : Set W).toFinset (B : Set W).toFinset (C : Set W).toFinset
  simp only [← Set.ncard_coe_finset, Finset.coe_add, Set.coe_toFinset] at h
  unfold vol logSize
  rw [← log_nat_mul (ncard_pos _) (ncard_pos _), ← log_nat_mul (ncard_pos _) (ncard_pos _)]
  exact log_nat_mono h

theorem drift_triangle : A.drift C ≤ A.drift B + B.drift C := by
  unfold drift; linarith only [ruzsa A B C]

theorem gap_triangle : A.gap C ≤ A.gap B + B.gap C := by
  unfold gap
  linarith only [drift_triangle A B C, drift_triangle C B A]

theorem err_le_gap : A.err ≤ A.gap B := drift_triangle ..

theorem vol_nsmul_le' (n : ℕ) : (n • A).vol ≤ B.vol + n * (A.drift B) := by
  classical
  let := Fintype.ofFinite W
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_add
    (Set.toFinset_nonempty.mpr B.nonempty) (A : Set W).toFinset n
  simp only [← Set.ncard_coe_finset, Finset.coe_nsmul, Finset.coe_add, Set.coe_toFinset,
    ← coe_nsmul, ← coe_add, add_comm B A] at h
  have h' := (NNRat.cast_le (K := ℝ)).mpr h
  push_cast at h'
  have hA := (n • A).ncard_pos
  have hB := B.ncard_pos
  have hAB := (A+B).ncard_pos
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) (by positivity), add_comm] at hl
  exact hl

theorem vol_nsmul_le (n : ℕ) : (n • A).vol ≤ A.vol + n * A.err :=
  vol_nsmul_le' ..

theorem drift_nsmul_self (n : ℕ) : (n • A).drift A ≤ (n+1 : ℝ) * A.err := by
  have h := A.vol_nsmul_le (n+1)
  rw [add_nsmul, one_nsmul, Nat.cast_add, Nat.cast_one] at h
  unfold drift
  linarith only [h]

theorem drift_double_self : (A+A).drift A ≤ 3 * A.err := by
  have h := A.drift_nsmul_self 2
  norm_num [two_nsmul] at h; exact h

theorem drift_add_self_left : A.drift (A+B) ≤ 3 * A.err := by
  calc
    _ ≤ (A+A).drift A := by
      unfold drift
      rw [← add_assoc]
      linarith only [ruzsa (A+A) A B]
    _ ≤ _ := drift_double_self ..

theorem drift_add_self_right : B.drift (A+B) ≤ 3 * B.err := by
  rw [add_comm]; exact drift_add_self_left ..

theorem drift_add_le_left : A.drift (B+C) ≤ A.drift B + 3 * B.err :=
  (drift_triangle ..).trans (add_le_add le_rfl (drift_add_self_left ..))

theorem drift_add_le_right : A.drift (B+C) ≤ A.drift C + 3 * C.err := by
  rw [add_comm B C]
  exact drift_add_le_left ..

omit [Finite W] in
theorem add_drift_eq : (A+B).drift C = A.drift (B+C) + B.drift C := by
  unfold drift; rw [add_assoc]; ring

theorem add_drift_le : (A+B).drift C ≤ A.drift C + B.drift C + 3 * C.err := by
  rw [add_drift_eq, add_right_comm]
  exact add_le_add (drift_add_le_right ..) le_rfl

theorem err_add_le : (A+B).err ≤ 3 * A.err + 3 * B.err := by
  rw [err, add_drift_eq, add_left_comm B A]
  exact add_le_add (drift_add_self_left ..) (drift_add_self_right ..)

theorem add_drift_add_le (D : Body W) :
    (A+B).drift (C+D) ≤ (A.drift C + 3 * C.err) + (B.drift D + 3 * D.err) := by
  rw [add_drift_eq, add_left_comm B C]
  exact add_le_add (drift_add_le_left ..) (drift_add_le_right ..)

theorem gap_add_le (D : Body W) :
    (A+B).gap (C+D) ≤ 7 * (A.gap C + B.gap D) := by
  have ha := A.err_le_gap C
  have hb := B.err_le_gap D
  have hc := C.err_le_gap A
  have hd := D.err_le_gap B
  unfold gap at *
  linarith only [ha, hb, hc, hd, add_drift_add_le A B C D, add_drift_add_le C D A B]

theorem drift_nsmul_le {n : ℕ} (hn : 0 < n) :
    A.drift (n • B) ≤ A.drift B + 3 * B.err := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [succ_nsmul]
  exact drift_add_le_right ..

theorem nsmul_drift_le (n : ℕ) : (n • A).drift B ≤ A.drift B + (n+1 : ℝ) * A.err := by
  rw [add_comm]
  exact (drift_triangle _ A _).trans (add_le_add (drift_nsmul_self ..) le_rfl)

theorem sum_drift_le {ι : Type*} (s : Finset ι) (f : ι → Body W) :
    (∑ i ∈ s, f i).drift A ≤ ∑ i ∈ s, ((f i).drift A + 3 * A.err) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_drift_eq]
    exact add_le_add (drift_add_le_right ..) ih

theorem sum_drift_add_le {ι : Type*} (s : Finset ι) (f g : ι → Body W) :
    (∑ i ∈ s, f i).drift ((∑ i ∈ s, g i) + A) ≤
      ∑ i ∈ s, ((f i).drift (g i) + 3 * (g i).err) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      add_drift_eq, add_assoc (g i)]
    apply add_le_add
    · rw [add_left_comm _ (g i)]
      exact drift_add_le_left ..
    · rw [add_left_comm (g i)]
      exact ih _

theorem err_sum_le {ι : Type*} (s : Finset ι) (f : ι → Body W) :
    (∑ i ∈ s, f i).err ≤ 4 * ∑ i ∈ s, (f i).err := by
  have h := sum_drift_add_le 0 s f f
  rw [add_zero, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold err at *
  linarith only [h]

/-- Lower bound via the fibers of addition. -/
theorem vol_add_meet_lower : A.vol + B.vol ≤ (A+B).vol + (A.meet B).vol := by
  classical
  have hex (s : W) : ∃ a, s ∈ A+B → a ∈ A ∧ s - a ∈ B := by
    by_cases h : s ∈ A+B
    · obtain ⟨a, ha, b, hb, rfl⟩ := h
      exact ⟨a, fun _ => ⟨ha, by simpa using hb⟩⟩
    · exact ⟨0, fun hs => (h hs).elim⟩
  choose a ha using hex
  rw [← vol_prod, ← vol_prod]
  unfold vol
  apply logSize_le_of_injOn (fun (u, v) => (u+v, u - a (u+v)))
  · rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hs : u+v ∈ A+B := add_mem hu hv
    refine ⟨hs, sub_mem hu (ha _ hs).1, ?_⟩
    change u - a (u+v) ∈ B+B
    rw [show u - a (u+v) = (u+v - a (u+v)) - v by abel]
    exact sub_mem (ha _ hs).2 hv
  · rintro ⟨u, v⟩ _ ⟨x, y⟩ _ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    rw [h₁] at h₂
    have := sub_left_inj.mp h₂
    subst x
    rw [add_left_cancel h₁]

theorem meet_drift_left : (A.meet B).drift A ≤ 3 * A.err :=
  (drift_mono (meet_le_left ..) _).trans (drift_double_self ..)

theorem meet_drift_right : (A.meet B).drift B ≤ 3 * B.err :=
  (drift_mono (meet_le_right ..) _).trans (drift_double_self ..)

theorem meet_drift_le_left :
    (A.meet B).drift C ≤ 3 * A.err + A.drift C :=
  (drift_triangle _ A _).trans (add_le_add (meet_drift_left ..) le_rfl)

theorem meet_drift_le_right :
    (A.meet B).drift C ≤ 3 * B.err + B.drift C :=
  (drift_triangle _ B _).trans (add_le_add (meet_drift_right ..) le_rfl)

theorem vol_add_meet_upper :
    (A+B).vol + (A.meet B).vol ≤ A.vol + B.vol + 3 * A.err + 3 * B.err := by
  have h₁ := meet_drift_left A B
  have h₂ := meet_drift_right A B
  unfold drift at h₁ h₂
  rw [add_comm (meet ..)] at h₁
  linarith only [ruzsa A (A.meet B) B, h₁, h₂]

theorem drift_meet_le :
    A.drift (B.meet C) ≤ A.drift B + A.drift C + 6 * B.err + 6 * C.err := by
  calc
    _ ≤ (A + B.meet C).drift B + (A + B.meet C).drift C := by
      unfold drift
      rw [add_comm (A + B.meet C) B]
      linarith only [vol_add_meet_lower B C, ruzsa B (A + B.meet C) C]
    _ ≤ _ := by
      linarith only [add_drift_le A (B.meet C) B, add_drift_le A (B.meet C) C,
        meet_drift_left B C, meet_drift_right B C]

theorem err_meet_le : (A.meet B).err ≤ 9 * A.err + 9 * B.err := by
  rw [err]
  linarith only [drift_meet_le (A.meet B) A B, meet_drift_left A B, meet_drift_right A B]

theorem meet_drift_meet_le (D : Body W) :
    (A.meet B).drift (C.meet D) ≤
      A.drift C + B.drift D + 3*A.err + 3*B.err + 6*C.err + 6*D.err := by
  linarith only [drift_meet_le (A.meet B) C D,
    meet_drift_le_left A B C, meet_drift_le_right A B D]

theorem gap_meet_le (D : Body W) :
    (A.meet B).gap (C.meet D) ≤ 19 * (A.gap C + B.gap D) := by
  have ha := A.err_le_gap C
  have hb := B.err_le_gap D
  have hc := C.err_le_gap A
  have hd := D.err_le_gap B
  unfold gap at *
  linarith only [ha, hb, hc, hd, meet_drift_meet_le A B C D, meet_drift_meet_le C D A B]

theorem exp_vol : Real.exp A.vol = (A : Set W).ncard :=
  Real.exp_log (by exact_mod_cast A.ncard_pos)

theorem exists_cover : ∃ F ⊆ (A : Set W), logSize F ≤ A.drift B ∧
    (A : Set W) ⊆ F + ((B+B : Body W) : Set W) := by
  obtain ⟨F, hF, hc, hs, _⟩ := Set.ruzsa_covering_add (K := Real.exp (A.drift B))
    (Set.toFinite (A : Set W)) (Set.toFinite _) B.nonempty (by
      rw [drift, Real.exp_sub, exp_vol, exp_vol, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        div_mul_cancel₀ _ (by exact_mod_cast B.ncard_pos.ne'), coe_add])
  rw [Nat.card_coe_set_eq] at hc
  rw [sub_eq_add_neg, neg_coe] at hs
  refine ⟨F, hF, ?_, hs⟩
  rcases Nat.eq_zero_or_pos F.ncard with h|h
  · simpa [logSize, h] using drift_nonneg A B
  · simpa only [Real.log_exp, logSize] using Real.log_le_log (by positivity) hc

theorem drift_le_of_cover {A : Body W} {F : Set W}
    (h : (A : Set W) ⊆ F + (B : Set W)) :
    A.drift C ≤ logSize F + B.drift C := by
  have h' : ((A+C : Body W) : Set W) ⊆ F + ((B+C : Body W) : Set W) := by
    rw [coe_add, coe_add, ← add_assoc]; exact Set.add_subset_add h .rfl
  unfold drift vol
  linarith only [(logSize_mono h').trans (logSize_add_le ..)]

variable {V : Type*} [AddCommGroup V] {F : Type*} [FunLike F W V] [AddMonoidHomClass F W V]

theorem vol_push_le (f : F) : (A.push f).vol ≤ A.vol := by
  unfold vol
  rw [coe_push]; exact logSize_image_le ..

omit [Finite W] in
theorem vol_push {f : F} (hf : Function.Injective f) : (A.push f).vol = A.vol := by
  unfold vol
  rw [coe_push]; exact logSize_image hf.injOn

omit [Finite W] in
theorem drift_push {f : F} (hf : Function.Injective f) :
    (A.push f).drift (B.push f) = A.drift B := by
  rw [drift, ← add_push, vol_push _ hf, vol_push _ hf]; rfl

variable [Finite V]

theorem vol_push_le_add (f : F) :
    (A.push f).vol + B.vol ≤ (A+B).vol + (B.push f).vol := by
  classical
  rw [← vol_prod, ← vol_prod]
  have hex (y : V) : ∃ x, y ∈ A.push f → x ∈ A ∧ f x = y := by
    rw [← SetLike.mem_coe, coe_push]
    by_cases h : y ∈ f '' (A : Set W)
    · obtain ⟨x, hx, rfl⟩ := h; exact ⟨x, fun _ => ⟨hx, rfl⟩⟩
    · exact ⟨0, fun hy => (h hy).elim⟩
  choose x hx using hex
  unfold vol
  apply logSize_le_of_injOn (fun (y, b) => (x y + b, f b))
  · rintro ⟨y, b⟩ ⟨hy, hb⟩
    exact ⟨add_mem (hx y hy).1 hb, mem_push f hb⟩
  · rintro ⟨y, b⟩ ⟨hy, _⟩ ⟨z, c⟩ ⟨hz, _⟩ he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have h := congrArg f h₁
    rw [map_add, map_add, (hx _ hy).2, (hx _ hz).2, h₂] at h
    have : y = z := add_right_cancel h
    subst z
    rw [add_left_cancel h₁]

theorem drift_push_le (f : F) :
    (A.push f).drift (B.push f) ≤ A.drift B + 3 * B.err := by
  have h₁ := drift_add_self_right A B
  rw [drift, add_comm B] at h₁
  rw [drift, ← add_push, drift]
  linarith only [vol_push_le_add (A+B) B f, h₁]

theorem err_push_le (f : F) :
    (A.push f).err ≤ 4 * A.err := by
  rw [err]
  refine (drift_push_le ..).trans ?_
  unfold err; linarith

end OAI.NumberTheory.Langlands.Body
