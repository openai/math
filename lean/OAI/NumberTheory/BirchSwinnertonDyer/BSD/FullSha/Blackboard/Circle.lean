module
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Circle grids

Archimedean digit combinatorics for the Blackboard packet. Key bound:
`count_digit_change` for the composition (finite abelian group → circle
via a character → bins by dividing into arcs), under a shift. No
surjectivity needed: just sum the individual real displacements; the
differences of fractional parts cancel thanks to the uniform measure
on the finite group.

Also: cells of a mesh on a torus, neighbor bounds; rounding a list
of would-be character values to get a character on an extended finite
group.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

namespace Blackboard

local notation "T" => UnitAddCircle

def digit (m : ℕ) : T → ZMod m :=
  Function.Periodic.lift (f := fun x : ℝ => (⌊(m:ℝ) * x⌋ : ZMod m))
    (by intro x; simp [mul_add])

private def spill (m : ℕ) : T → ℝ :=
  Function.Periodic.lift (f := fun x : ℝ => Int.fract ((m:ℝ) * x))
    (by intro x; simp [mul_add])

lemma digit_coe (m : ℕ) (x : ℝ) : digit m x = ⌊(m:ℝ) * x⌋ := rfl

private lemma spill_coe (m : ℕ) (x : ℝ) : spill m x = Int.fract ((m:ℝ) * x) := rfl

private lemma spill_bounds (m : ℕ) (x : T) : spill m x ∈ Set.Ico (0:ℝ) 1 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private lemma jump (m : ℕ) (x : T) (z : ℝ) :
    ∃ k : ℤ, digit m (x + z) = digit m x + k ∧
       (k:ℝ) = m*z + spill m x - spill m (x + z) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_add]
  refine ⟨⌊m*(x+z)⌋ - ⌊m*x⌋, ?_, ?_⟩
  · rw [digit_coe,digit_coe]; simp
  · simp only [spill_coe, Int.fract, Int.cast_sub]; ring

lemma digit_add (m : ℕ) (x z : T) :
    digit m (x+z) = digit m x + digit m z ∨
    digit m (x+z) = digit m x + digit m z + 1 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨k,h,hk⟩ := jump m x z
  rw [h, digit_coe]
  obtain ⟨a,b⟩ := spill_bounds m x
  obtain ⟨c,d⟩ := spill_bounds m (x+z)
  have h₁ : ⌊(m:ℝ)*z⌋ < k+1 := by
    exact_mod_cast (by linarith [Int.floor_le ((m:ℝ)*z)] :
      (⌊(m:ℝ)*z⌋:ℝ) < (k:ℝ)+1)
  have h₂ : k < ⌊(m:ℝ)*z⌋ + 2 := by
    exact_mod_cast (by linarith [Int.lt_floor_add_one ((m:ℝ)*z)] :
      (k:ℝ) < (⌊(m:ℝ)*z⌋:ℝ) + 2)
  rcases show k = ⌊(m:ℝ)*z⌋ ∨ k = ⌊(m:ℝ)*z⌋+1 from by omega with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp [add_assoc])

private lemma spill_mul (m : ℕ) (x : T) :
    spill m x = spill 1 (m • x) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← AddCircle.coe_nsmul, spill_coe, spill_coe]
  simp

private lemma restore (m : ℕ) [NeZero m] (x : T) :
    ZMod.toAddCircle (digit m x) + (spill m x / m : ℝ) = x := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [digit_coe, ZMod.toAddCircle_intCast, spill_coe, ← AddCircle.coe_add]
  congr 1
  have : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  rw [← add_div, Int.floor_add_fract, mul_div_cancel_left₀ _ this]

lemma digit_bijective (m : ℕ) [NeZero m] (x : T) (f : ZMod m →+ T)
    (hf : Function.Injective f) :
    Function.Bijective fun b => digit m (x + f b) := by
  refine Finite.injective_iff_bijective.mp fun a b h => ?_
  have aux (c : ZMod m) : spill m (x + f c) = spill m x := by
    rw [spill_mul m, spill_mul m x, smul_add, ← map_nsmul]
    simp
  apply hf
  apply add_left_cancel (a := x)
  calc
    x + f a = _ := (restore m _).symm
    _ = _ := ?_
    _ = x + f b := restore m _
  rw [aux, aux, h]

private lemma cross (m : ℕ) (x : T) (z : ℝ) (hz : 0 ≤ z) :
    (if digit m x ≠ digit m (x + z) then (1:ℝ) else 0) ≤
      m*z + spill m x - spill m (x + z) := by
  obtain ⟨k,h,hk⟩ := jump m x z
  obtain ⟨a,-⟩ := spill_bounds m x
  obtain ⟨-,d⟩ := spill_bounds m (x+z)
  have hk' : -1 < k := by
    exact_mod_cast (by linarith [show 0 ≤ (m:ℝ)*z by positivity] : (-1:ℝ) < k)
  rw [h, ← hk]
  by_cases h0 : k = 0
  · simp [h0]
  · split <;> norm_cast
    omega

lemma circle_lift (x : T) : ∃ z : ℝ, (z:T) = x ∧ |z| = ‖x‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨x - round x, by simp, (UnitAddCircle.norm_eq).symm⟩

private lemma cross' (m : ℕ) (z : T) :
    ∃ g : T → ℝ, ∀ x y : T, y = x+z →
      (if digit m x ≠ digit m y then (1:ℝ) else 0) ≤ m*‖z‖ + g x - g y := by
  obtain ⟨z,rfl,h⟩ := circle_lift z
  rcases le_total 0 z with hz|hz
  · refine ⟨spill m, ?_⟩
    rintro x _ rfl
    rw [← h, abs_of_nonneg hz]
    exact cross _ _ _ hz
  · refine ⟨fun x => -spill m x, fun x y hy => ?_⟩
    have key := cross m y (-z) (neg_nonneg.mpr hz)
    rw [show y + ((-z:ℝ):T) = x by simp [hy]] at key
    simp only [ne_comm (a := digit m x), ← h, abs_of_nonpos hz]
    linarith

lemma count_digit_change {Y : Type*} [AddCommGroup Y] [Finite Y] (m : ℕ)
    (χ : Y →+ T) (z : Y) :
    (Nat.card {y // digit m (χ y) ≠ digit m (χ (y+z))} : ℝ) ≤
      (Nat.card Y : ℝ) * (m*‖χ z‖) := by
  obtain ⟨g,h⟩ := cross' m (χ z)
  let := Fintype.ofFinite Y
  have eq : (∑ y, g (χ (y+z))) = ∑ y, g (χ y) :=
    Equiv.sum_comp (Equiv.addRight z) (fun y => g (χ y))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => h _ _ (χ.map_add y z))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, eq, add_sub_cancel_right] at hh
  rw [← Finset.sum_filter] at hh
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hh

section Mesh
variable (m : ℕ)

lemma dist_digit [NeZero m] (x : T) :
    dist (ZMod.toAddCircle (digit m x)) x ≤ 1 / m := by
  rw [dist_comm, dist_eq_norm, show x - _ = _ from
    sub_eq_iff_eq_add'.mpr (restore m x).symm]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (spill_bounds _ _).1 (by positivity))]
  exact div_le_div_of_nonneg_right (spill_bounds _ _).2.le (by positivity)

variable {m}

def Adj (C : ℕ) (a b : ZMod m) : Prop :=
  ∃ i : ℤ, |i| ≤ C ∧ a - b = i

lemma Adj.refl (C : ℕ) (a : ZMod m) : Adj C a a :=
  ⟨0, by simp, by simp⟩

lemma Adj.symm {C : ℕ} {a b : ZMod m} : Adj C a b → Adj C b a := by
  rintro ⟨i,h,e⟩
  exact ⟨-i, (abs_neg _).le.trans h, by rw [Int.cast_neg, ← e, neg_sub]⟩

lemma Adj.dist_le [NeZero m] {x y : T} {C : ℕ} (h : Adj C (digit m x) (digit m y)) :
    dist x y ≤ (C + 2 : ℝ) / m := by
  obtain ⟨i,hi,h⟩ := h
  have h₀ : dist (ZMod.toAddCircle (digit m x)) (ZMod.toAddCircle (digit m y)) ≤
      (C:ℝ)/m := by
    rw [dist_eq_norm, ← map_sub, h, ZMod.toAddCircle_intCast]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    gcongr; exact_mod_cast hi
  refine (dist_triangle4 x _ _ y).trans ((add_le_add (add_le_add
    ((dist_comm ..).le.trans (dist_digit m x)) h₀) (dist_digit m y)).trans ?_)
  exact le_of_eq (by ring)

lemma adj_of_dist_le [NeZero m] {x y : T} {C : ℕ} (h : dist x y ≤ (C : ℝ) / m) :
    Adj C (digit m x) (digit m y) := by
  obtain ⟨z,e,hz⟩ := circle_lift (x - y)
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  rw [dist_eq_norm, ← hz, le_div_iff₀' hm, ← abs_of_pos hm, ← abs_mul, abs_le] at h
  obtain ⟨k,h₁,h₂⟩ := jump m y z
  rw [e, add_sub_cancel] at h₁ h₂
  refine ⟨k, ?_, sub_eq_iff_eq_add'.mpr h₁⟩
  obtain ⟨a,b⟩ := spill_bounds m y
  obtain ⟨c,d⟩ := spill_bounds m x
  have : |(k:ℝ)| < C+1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  norm_cast at this
  omega

end Mesh

section Cell
variable {ι : Type*}

/-- Partition of the torus. -/
def cell (m : ℕ) (x : ι → T) : ι → ZMod m :=
  fun i => digit m (x i)

def Neighbor {m : ℕ} (C : ℕ) (a b : ι → ZMod m) : Prop :=
  ∀ i, Adj C (a i) (b i)

variable {m C : ℕ}

lemma Neighbor.refl (C : ℕ) (a : ι → ZMod m) : Neighbor C a a :=
  fun _ => Adj.refl _ _

lemma Neighbor.symm {a b : ι → ZMod m} (h : Neighbor C a b) : Neighbor C b a :=
  fun i => (h i).symm

variable [Fintype ι] [NeZero m]

lemma Neighbor.dist_le {x y : ι → T} (h : Neighbor C (cell m x) (cell m y)) :
    dist x y ≤ (C + 2 : ℝ) / m :=
  (dist_pi_le_iff (by positivity)).mpr fun i => (h i).dist_le

lemma dist_le_of_cell_eq {x y : ι → T} (h : cell m x = cell m y) :
    dist x y ≤ 2 / m := by
  have h' : Neighbor 0 (cell m x) (cell m y) := by
    rw [h]
    exact Neighbor.refl _ _
  simpa using h'.dist_le

lemma neighbor_of_dist_le {x y : ι → T} (h : dist x y ≤ (C:ℝ) / m) :
    Neighbor C (cell m x) (cell m y) :=
  fun i => adj_of_dist_le ((dist_pi_le_iff (by positivity)).mp h i)

omit [NeZero m] in
lemma card_neighbor (C : ℕ) (a : ι → ZMod m) :
    Nat.card {b // Neighbor C a b} ≤ (2*C + 1)^Fintype.card ι := by
  classical
  let f (w : ι → Set.Icc (-(C:ℤ)) C) : {b // Neighbor C a b} :=
    ⟨fun i => a i - ((w i : ℤ) : ZMod m), fun i =>
      ⟨w i, abs_le.mpr (w i).property, sub_sub_cancel _ _⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨b,h⟩
    choose j hj hj' using fun i => h i
    refine ⟨fun i => ⟨j i, abs_le.mp (hj i)⟩, Subtype.ext (funext fun i => ?_)⟩
    simp [f, ← hj']
  refine (Nat.card_le_card_of_surjective f hf).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_Icc, Int.card_Icc]
  exact le_of_eq (by congr 1; omega)

end Cell

lemma digit_bijective_of_order (m : ℕ) [NeZero m] (x : T) (f : ZMod m →+ T)
    (hf : addOrderOf (f 1) = m) :
    Function.Bijective fun b => digit m (x + f b) := by
  apply digit_bijective
  refine (injective_iff_map_eq_zero f).mpr fun a ha => ?_
  have : a.val • f 1 = 0 := by simpa [← map_nsmul] using ha
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hf, ← ZMod.natCast_eq_zero_iff] at this
  simpa using this

lemma torus_primitive {ι : Type*} {n : ℕ} (hn : 0 < n) (x : ι → T)
    (h : addOrderOf x = 2^n) :
    ∃ i, addOrderOf (x i) = 2^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h₀ : (2:ℕ)^k • x ≠ 0 := by
    rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, h]
    exact Nat.not_dvd_of_pos_of_lt (by positivity)
      (pow_lt_pow_right₀ (by decide) (by omega))
  have h₁ : (2:ℕ)^(k+1) • x = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, h]
  rw [Ne, funext_iff, not_forall] at h₀
  obtain ⟨i,hi⟩ := h₀
  exact ⟨i, addOrderOf_eq_prime_pow hi (congrFun h₁ i)⟩

/-- Rounding finitely many circle values to make a character on a finite group. -/
lemma exists_alias {Γ ι : Type*} [AddCommGroup Γ] [Finite ι] [DecidableEq ι]
    (D : ℕ) [NeZero D] (χ : Γ →+ T) (w : ι → T) :
    ∃ f : Γ × (ι → ZMod D) →+ T, (∀ x, f (x,0) = χ x) ∧
      ∀ x i, dist (f (x, Pi.single i 1)) (χ x + w i) ≤ 1/D := by
  let := Fintype.ofFinite ι
  let k : (ι → ZMod D) →+ ZMod D :=
    { toFun := fun b => ∑ i, b i * digit D (w i)
      map_zero' := by simp
      map_add' := by intros; simp [add_mul, Finset.sum_add_distrib] }
  refine ⟨χ.coprod (ZMod.toAddCircle.comp k), by simp, ?_⟩
  intro x i
  have hk : k (Pi.single i 1) = digit D (w i) := by
    simp [k, Pi.single_apply]
  simpa [hk] using dist_digit D (w i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
