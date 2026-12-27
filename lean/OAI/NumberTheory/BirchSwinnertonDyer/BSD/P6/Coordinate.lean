module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Actions


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

namespace RM

variable {X Y Z U : RList}

attribute [-simp] End.mul_def End.one_def

/-- Matrix of zeros and ones. -/
def Bits (f : RM W X Y) : Prop :=
  ∀ i j, f i j = 0 ∨ f i j = 1

lemma Bits.supported {f : RM W X Y} (hf : Bits f) (S : Subalgebra ℝ (End W)) :
    f.Supported S :=
  .bit hf

lemma Bits.comm {f : RM W X Y} (hf : Bits f) (g : RM W Z U) : f.Comm g := by
  intro i j k l
  rcases hf i j with h | h <;> simp [h, commute_iff_eq]

lemma Bits.t {f : RM W X Y} (hf : Bits f) : Bits f.t :=
  fun _ _ => hf _ _

lemma Bits.L {f : RM W X Y} (hf : Bits f) (Z : RList) : Bits (f.L Z) := by
  classical
  intro i j
  rw [L_apply]
  split
  · exact hf _ _
  · exact .inl rfl

lemma Bits.R {f : RM W X Y} (hf : Bits f) (Z : RList) : Bits (f.R Z) := by
  classical
  intro i j
  rw [R_apply]
  split
  · exact hf _ _
  · exact .inl rfl

lemma Bits.LUnit {f : RM W 1 Y} (hf : Bits f) (Z : RList) : Bits (f.LUnit Z) := by
  classical
  intro i j
  rw [LUnit_apply]
  split
  · exact hf _ _
  · exact .inl rfl

variable [CostLinear ℝ C]

lemma Bits.diag_comm {f : RM W X Y} (hf : Bits f) (a : End W) (ha : Tame a) :
    diag Y a ha * f = f * diag X a ha := by
  ext i j
  rw [diag_mul_apply, mul_diag_apply]
  rcases hf i j with h | h <;> simp [h]

end RM

namespace RList

variable {X Y Z : RList}

/-- Index map of bounded shift (in square-root depth). -/
def Shift (u : X → Y) : Prop :=
  ∃ c, ∀ i, RMat.band X Y (u i) i ≤ c

lemma Shift.of_eq {u : X → Y} (h : ∀ i, Y.d (u i) = X.d i) : Shift u :=
  ⟨0, by simp [RMat.band, r, h]⟩

lemma Shift.comp {u : Y → Z} {v : X → Y} (hu : Shift u) (hv : Shift v) :
    Shift (u ∘ v) := by
  obtain ⟨c, h⟩ := hu
  obtain ⟨d, k⟩ := hv
  exact ⟨c + d, fun i => (RMat.band_triangle _ (v i) i).trans (add_le_add (h _) (k _))⟩

lemma Shift.single (i : X) : Shift (fun _ : (1 : RList) => i) :=
  ⟨RMat.band 1 X i (), fun _ => le_rfl⟩

end RList

namespace RM

variable [CostLinear ℝ C] {X Y Z U : RList}

attribute [-simp] End.mul_def End.one_def

open Classical in
/-- Coordinate pushforward along a map. Its transpose is pullback. -/
def push (W : C) (u : X → Y) (hu : RList.Shift u) : RM W X Y where
  mat i j := if i = u j then 1 else 0
  regular := by
    obtain ⟨c, h⟩ := hu
    refine .of_const Tame.one c fun i j => ?_
    split
    · subst i
      exact fun _ => ⟨rfl, h j⟩
    · simp

lemma push_apply (W : C) (u : X → Y) (hu : RList.Shift u)
    (i : Y) (j : X) [Decidable (i = u j)] :
    push W u hu i j = if i = u j then 1 else 0 := by
  by_cases h : i = u j <;> simp [push, h]

lemma push_bits (W : C) (u : X → Y) (hu : RList.Shift u) :
    Bits (push W u hu) := by
  classical
  intro i j
  by_cases h : i = u j <;> simp [push_apply, h]

lemma mul_push_apply (f : RM W Y Z) (u : X → Y) (hu : RList.Shift u)
    (i : Z) (j : X) :
    (f * push W u hu) i j = f i (u j) := by
  classical
  simp [mul_apply, push_apply, mul_ite]

lemma t_push_mul_apply (u : X → Y) (hu : RList.Shift u) (f : RM W Z Y)
    (i : X) (j : Z) :
    ((push W u hu).t * f) i j = f (u i) j := by
  classical
  simp [mul_apply, push_apply, ite_mul]

lemma push_mul_push (W : C) (u : Y → Z) (v : X → Y) (hu : RList.Shift u) (hv : RList.Shift v) :
    push W u hu * push W v hv = push W (u ∘ v) (hu.comp hv) := by
  ext
  rw [mul_push_apply]
  rfl

lemma push_left_inv (W : C) (u : X → Y) (hu : RList.Shift u) (h : Function.Injective u) :
    (push W u hu).t * push W u hu = 1 := by
  classical
  ext
  rw [t_push_mul_apply]
  simp [push_apply, h.eq_iff, one_apply]

lemma push_mul_apply_image (u : X → Y) (hu : RList.Shift u) (h : Function.Injective u)
    (f : RM W Z X) (i : X) (j : Z) :
    (push W u hu * f) (u i) j = f i j := by
  rw [← t_push_mul_apply u hu, ← RM.mul_assoc, push_left_inv W u hu h, RM.one_mul]

lemma push_mul_apply_of_notMem (u : X → Y) (hu : RList.Shift u)
    (f : RM W Z X) {i : Y} (hi : i ∉ Set.range u) (j : Z) :
    (push W u hu * f) i j = 0 := by
  classical
  have : ∀ k, i ≠ u k := fun k h => hi ⟨k, h.symm⟩
  simp [mul_apply, push_apply, this]

lemma mul_t_push_apply_image (f : RM W X Z) (u : X → Y) (hu : RList.Shift u)
    (h : Function.Injective u) (i : Z) (j : X) :
    (f * (push W u hu).t) i (u j) = f i j := by
  rw [← mul_push_apply _ u hu, RM.mul_assoc, push_left_inv W u hu h, RM.mul_one]

lemma mul_t_push_apply_of_notMem (f : RM W X Z) (u : X → Y) (hu : RList.Shift u)
    (i : Z) {j : Y} (hj : j ∉ Set.range u) :
    (f * (push W u hu).t) i j = 0 := by
  classical
  have : ∀ k, j ≠ u k := fun k h => hj ⟨k, h.symm⟩
  simp [mul_apply, push_apply, this]

lemma push_right_inv (W : C) (u : X → Y) (hu : RList.Shift u) (h : Function.Bijective u) :
    push W u hu * (push W u hu).t = 1 := by
  classical
  ext i j
  obtain ⟨k, rfl⟩ := h.surjective j
  rw [mul_t_push_apply_image _ _ _ h.injective, push_apply, one_apply]

lemma push_t_push (W : C) (u : X → Y) (hu : RList.Shift u) (h : Function.Injective u)
    (i j : Y) [Decidable (i = j ∧ i ∈ Set.range u)] :
    (push W u hu * (push W u hu).t) i j = if i = j ∧ i ∈ Set.range u then 1 else 0 := by
  classical
  by_cases hi : i ∈ Set.range u
  · obtain ⟨k, rfl⟩ := hi
    rw [push_mul_apply_image _ _ h, t_apply, push_apply]
    simp [eq_comm]
  · simp [push_mul_apply_of_notMem _ _ _ hi, hi]

/-- Standard basis column / fill coordinate. -/
def fill (W : C) (i : X) : RM W 1 X :=
  push W _ (.single i)

/-- Standard projection / pick coordinate. -/
def pick (W : C) (i : X) : RM W X 1 :=
  (fill W i).t

lemma fill_apply (W : C) (k i : X) (j : (1 : RList)) [Decidable (i = k)] :
    fill W k i j = if i = k then 1 else 0 :=
  push_apply ..

lemma pick_apply (W : C) (k : X) (i : (1 : RList)) (j : X) [Decidable (j = k)] :
    pick W k i j = if j = k then 1 else 0 :=
  fill_apply W k j i

@[simp] lemma fill_t (W : C) (i : X) : (fill W i).t = pick W i := rfl
@[simp] lemma pick_t (W : C) (i : X) : (pick W i).t = fill W i := rfl

lemma fill_bits (W : C) (i : X) : Bits (fill W i) := push_bits _ _ _
lemma pick_bits (W : C) (i : X) : Bits (pick W i) := (fill_bits W i).t

@[simp] lemma mul_fill_apply (f : RM W X Y) (k : X) (i : Y) (j : (1 : RList)) :
    (f * fill W k) i j = f i k :=
  mul_push_apply ..

@[simp] lemma pick_mul_apply (k : Y) (f : RM W X Y) (i : (1 : RList)) (j : X) :
    (pick W k * f) i j = f k j :=
  t_push_mul_apply ..

@[simp] lemma pick_fill_self (W : C) (i : X) :
    pick W i * fill W i = 1 :=
  push_left_inv _ _ _ (fun _ _ _ => rfl)

lemma pick_fill_of_ne (W : C) {i j : X} (h : i ≠ j) :
    pick W i * fill W j = 0 := by
  classical
  ext
  rw [pick_mul_apply, fill_apply, _root_.ite_eq_right h, zero_apply]

/-- Identify `X` with `X * 1`. Inverse is the transpose. -/
def runitorInv (W : C) (X : RList) : RM W X (X * 1) :=
  push W (fun i => (i, ())) (.of_eq (by simp))

lemma runitorInv_bits (W : C) (X : RList) : Bits (runitorInv W X) :=
  push_bits _ _ _

lemma runitorInv_apply (W : C) (X : RList) (i : (X * 1 : RList)) (j : X)
    [Decidable (i.1 = j)] :
    runitorInv W X i j = if i.1 = j then 1 else 0 := by
  classical
  rcases i with ⟨i, ⟨⟩⟩
  rw [runitorInv, push_apply]
  split <;> rename_i h
  · exact (_root_.ite_eq_left (Prod.mk.inj h).1).symm
  · exact (_root_.ite_eq_right (fun e => h (Prod.ext e rfl))).symm

lemma mul_runitorInv_apply (f : RM W (X * 1) Y) (i : Y) (j : X) :
    (f * runitorInv W X) i j = f i (j, ()) :=
  mul_push_apply ..

lemma runitorInv_mul_apply (f : RM W X Y) (i : (Y * 1 : RList)) (j : X) :
    (runitorInv W Y * f) i j = f i.1 j := by
  classical
  simp [mul_apply, runitorInv_apply, ite_mul]

lemma L_mul_runitorInv (f : RM W X Y) :
    f.L 1 * runitorInv W X = runitorInv W Y * f := by
  classical
  ext i j
  rw [mul_runitorInv_apply, runitorInv_mul_apply, L_apply]
  exact _root_.ite_eq_left rfl

lemma runitorInv_mul (f : RM W 1 X) :
    runitorInv W X * f = f.LUnit 1 := by
  classical
  ext i j
  rw [runitorInv_mul_apply, LUnit_apply]
  exact (_root_.ite_eq_left rfl).symm

@[simp] lemma runitorInv_left (W : C) (X : RList) :
    (runitorInv W X).t * runitorInv W X = 1 :=
  push_left_inv _ _ _ fun _ _ h => (Prod.mk.inj h).1

@[simp] lemma runitorInv_right (W : C) (X : RList) :
    runitorInv W X * (runitorInv W X).t = 1 :=
  push_right_inv _ _ _ ⟨fun _ _ h => (Prod.mk.inj h).1, fun i => ⟨i.1, rfl⟩⟩

end RM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
