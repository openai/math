module

public import OAI.Analysis.Langlands.GrowthBasic

/-!
# Additive comparison up to infinitesimals

`x ≈ₙ y` expresses that `x - y` is infinitesimal; `x ≦ₙ y` means that the
positive part of `x - y` is infinitesimal. No limitation assumptions on the operands.
-/

@[expose] public section

namespace OAI.Analysis.Langlands

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y z u v : K}

/-- Equality up to an infinitesimal. -/
def NearEq (x y : K) : Prop := Infinitesimal (x - y)

/-- Inequality up to an infinitesimal. -/
def NearLE (x y : K) : Prop := Infinitesimal (max (x - y) 0)

scoped infix:50 " ≈ₙ " => NearEq
scoped infix:50 " ≦ₙ " => NearLE

@[simp, refl] lemma NearEq.refl (x : K) : x ≈ₙ x := by simp [NearEq]
lemma NearEq.rfl : x ≈ₙ x := .refl _

lemma NearEq.diff (h : x ≈ₙ y) : Infinitesimal (x - y) := h

@[symm] lemma NearEq.symm (h : x ≈ₙ y) : y ≈ₙ x := by
  simpa only [NearEq, neg_sub] using h.diff.neg

lemma nearEq_comm : x ≈ₙ y ↔ y ≈ₙ x := ⟨.symm, .symm⟩

lemma NearEq.trans (h : x ≈ₙ y) (g : y ≈ₙ z) : x ≈ₙ z := by
  simpa only [NearEq, sub_add_sub_cancel] using h.diff.add g.diff

@[simp] lemma nearEq_zero : x ≈ₙ 0 ↔ Infinitesimal x := by simp [NearEq]
@[simp] lemma zero_nearEq : 0 ≈ₙ x ↔ Infinitesimal x := nearEq_comm.trans nearEq_zero
lemma Infinitesimal.nearEq (h : Infinitesimal x) : x ≈ₙ 0 := nearEq_zero.mpr h

lemma NearLE.of_le (h : x ≤ y) : x ≦ₙ y := by
  rw [NearLE, max_eq_right (sub_nonpos.mpr h)]
  exact infinitesimal_zero

lemma NearLE.eq (h : x ≦ₙ y) (g : y ≤ x) : x ≈ₙ y := by
  rw [NearLE, max_eq_left (sub_nonneg.mpr g)] at h
  exact h

lemma NearEq.le (h : x ≈ₙ y) : x ≦ₙ y := by
  rcases le_total x y with e | e
  · exact .of_le e
  · rw [NearLE, max_eq_left (sub_nonneg.mpr e)]
    exact h

lemma NearEq.ge (h : x ≈ₙ y) : y ≦ₙ x := h.symm.le

lemma NearLE.antisymm (h : x ≦ₙ y) (g : y ≦ₙ x) : x ≈ₙ y :=
  (le_total y x).elim h.eq fun e => (g.eq e).symm

lemma nearEq_iff_le : x ≈ₙ y ↔ x ≦ₙ y ∧ y ≦ₙ x :=
  ⟨fun h => ⟨h.le, h.ge⟩, fun h => h.1.antisymm h.2⟩

lemma NearLE.bound (h : x ≦ₙ y) : ∃ e, Infinitesimal e ∧ x - y ≤ e :=
  ⟨_, h, le_max_left _ _⟩

lemma NearLE.of_bound (hz : Infinitesimal z) (h : x - y ≤ z) : x ≦ₙ y := by
  rcases le_total x y with g | g
  · exact .of_le g
  · exact NearEq.le (hz.mono (leO_of_le (sub_nonneg.mpr g) h))

@[simp, refl] lemma NearLE.refl (x : K) : x ≦ₙ x := .of_le le_rfl
lemma NearLE.rfl : x ≦ₙ x := .refl _

lemma NearLE.trans (h : x ≦ₙ y) (g : y ≦ₙ z) : x ≦ₙ z := by
  obtain ⟨_, ha, he⟩ := h.bound
  obtain ⟨_, hb, hf⟩ := g.bound
  exact .of_bound (ha.add hb) ((sub_add_sub_cancel x y z) ▸ add_le_add he hf)

lemma NearLE.trans_le (h : x ≦ₙ y) (g : y ≤ z) : x ≦ₙ z := h.trans (.of_le g)

instance : Trans (@NearEq K _ _ _) NearEq NearEq := ⟨NearEq.trans⟩
instance : Trans (@NearLE K _ _ _) NearLE NearLE := ⟨NearLE.trans⟩
instance : Trans (@NearLE K _ _ _) NearEq NearLE := ⟨fun h g => h.trans g.le⟩
instance : Trans (@NearEq K _ _ _) NearLE NearLE := ⟨fun h g => h.le.trans g⟩
instance : Trans (@NearLE K _ _ _) (· ≤ ·) NearLE := ⟨NearLE.trans_le⟩
instance : Trans (· ≤ ·) (@NearLE K _ _ _) NearLE := ⟨fun h g => (NearLE.of_le h).trans g⟩
instance : Trans (@NearEq K _ _ _) (· ≤ ·) NearLE := ⟨fun h g => h.le.trans_le g⟩
instance : Trans (· ≤ ·) (@NearEq K _ _ _) NearLE := ⟨fun h g => (NearLE.of_le h).trans g.le⟩

lemma NearLE.neg (h : x ≦ₙ y) : -y ≦ₙ -x := by
  rw [NearLE, neg_sub_neg]
  exact h

lemma NearLE.add (h : x ≦ₙ y) (g : u ≦ₙ v) : x + u ≦ₙ y + v := by
  obtain ⟨_, ha, he⟩ := h.bound
  obtain ⟨_, hb, hf⟩ := g.bound
  apply of_bound (ha.add hb)
  rw [add_sub_add_comm]
  exact add_le_add he hf

lemma NearLE.sub (h : x ≦ₙ y) (g : u ≦ₙ v) : x - v ≦ₙ y - u := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma NearEq.neg (h : x ≈ₙ y) : -x ≈ₙ -y :=
  h.ge.neg.antisymm h.le.neg

lemma NearEq.add (h : x ≈ₙ y) (g : u ≈ₙ v) : x + u ≈ₙ y + v :=
  (h.le.add g.le).antisymm (h.ge.add g.ge)

lemma NearEq.sub (h : x ≈ₙ y) (g : u ≈ₙ v) : x - u ≈ₙ y - v :=
  (h.le.sub g.ge).antisymm (h.ge.sub g.le)

lemma NearLE.mul_left (h : x ≦ₙ y) (hz : Limited z) (hz' : 0 ≤ z) :
    z * x ≦ₙ z * y := by
  obtain ⟨_, ha, he⟩ := h.bound
  apply of_bound (hz.mul_infinitesimal ha)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left he hz'

lemma NearLE.mul_right (h : x ≦ₙ y) (hz : Limited z) (hz' : 0 ≤ z) :
    x * z ≦ₙ y * z := by rw [mul_comm x, mul_comm y]; exact h.mul_left hz hz'

lemma NearEq.limited (h : x ≈ₙ y) (hy : Limited y) : Limited x := by
  rw [← sub_add_cancel x y]
  exact h.diff.limited.add hy

lemma NearEq.mul_left (h : x ≈ₙ y) (hz : Limited z) : z * x ≈ₙ z * y := by
  rw [NearEq, ← mul_sub]
  exact hz.mul_infinitesimal h.diff

lemma NearEq.mul_right (h : x ≈ₙ y) (hz : Limited z) : x * z ≈ₙ y * z := by
  rw [NearEq, ← sub_mul]
  exact h.diff.mul_limited hz

lemma NearEq.mul (h : x ≈ₙ y) (g : u ≈ₙ v) (hy : Limited y) (hv : Limited v) :
    x * u ≈ₙ y * v :=
  (h.mul_right (g.limited hv)).trans (g.mul_left hy)

lemma NearEq.pow (h : x ≈ₙ y) (hy : Limited y) (n : ℕ) : x ^ n ≈ₙ y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h (hy.pow _) hy

lemma nearLE_iff : x ≦ₙ y ↔ ∀ n : ℕ, (n : K) * (x - y) < 1 := by
  rcases le_total x y with e | e
  · exact iff_of_true (.of_le e) (fun n =>
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr e)).trans_lt
        zero_lt_one)
  · rw [NearLE, max_eq_left (sub_nonneg.mpr e), infinitesimal_iff,
      abs_of_nonneg (sub_nonneg.mpr e)]

end OAI.Analysis.Langlands
