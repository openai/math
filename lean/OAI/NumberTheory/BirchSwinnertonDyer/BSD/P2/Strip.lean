module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Axis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set
open scoped Pointwise

namespace BSD.P2

/-- Nonempty closed interval of labels of one color, at a fixed level. -/
@[ext]
structure Strip (F : Level) where
  a : ℝ
  b : ℝ
  g : F.G
  le : a ≤ b

namespace Strip

variable {F : Level} (X Y : Strip F)

def len : ℝ := X.b - X.a

theorem len_nonneg : 0 ≤ X.len := sub_nonneg.mpr X.le

def set : Set F.Time := {x | x.t ∈ Icc X.a X.b ∧ x.g = X.g}

theorem mem_set {x : F.Time} : x ∈ X.set ↔ x.t ∈ Icc X.a X.b ∧ x.g = X.g := Iff.rfl

@[simp] theorem left_mem : ⟨X.a, X.g⟩ ∈ X.set := ⟨⟨le_rfl, X.le⟩, rfl⟩

@[simp] theorem right_mem : ⟨X.b, X.g⟩ ∈ X.set := ⟨⟨X.le, le_rfl⟩, rfl⟩

theorem nonempty : X.set.Nonempty := ⟨_, X.left_mem⟩

theorem set_image :
    X.set = (fun t => (⟨t, X.g⟩ : F.Time)) '' Icc X.a X.b := by
  ext x
  constructor
  · exact fun h => ⟨_, h.1, TimeType.ext rfl h.2.symm⟩
  · rintro ⟨_, h, rfl⟩
    exact ⟨h, rfl⟩

theorem compact : IsCompact X.set := by
  rw [set_image]
  exact isCompact_Icc.image (by fun_prop)

def point (x : F.Time) : Strip F := ⟨x.t, x.t, x.g, le_rfl⟩

@[simp] theorem point_a (x : F.Time) : (point x).a = x.t := rfl
@[simp] theorem point_b (x : F.Time) : (point x).b = x.t := rfl
@[simp] theorem point_g (x : F.Time) : (point x).g = x.g := rfl

instance : One (Strip F) where
  one := ⟨0, 0, 1, le_rfl⟩

@[simp] theorem one_a : (1 : Strip F).a = 0 := rfl
@[simp] theorem one_b : (1 : Strip F).b = 0 := rfl
@[simp] theorem one_g : (1 : Strip F).g = 1 := rfl

instance : Mul (Strip F) where
  mul X Y := ⟨X.a + Y.a, X.b + Y.b, X.g * Y.g, add_le_add X.le Y.le⟩

@[simp] theorem mul_a : (X * Y).a = X.a + Y.a := rfl
@[simp] theorem mul_b : (X * Y).b = X.b + Y.b := rfl
@[simp] theorem mul_g : (X * Y).g = X.g * Y.g := rfl

instance : Inv (Strip F) where
  inv X := ⟨-X.b, -X.a, X.g⁻¹, neg_le_neg X.le⟩

@[simp] theorem inv_a : X⁻¹.a = -X.b := rfl
@[simp] theorem inv_b : X⁻¹.b = -X.a := rfl
@[simp] theorem inv_g : X⁻¹.g = X.g⁻¹ := rfl

instance : Monoid (Strip F) where
  one_mul X := by ext <;> simp
  mul_one X := by ext <;> simp
  mul_assoc X Y Z := by ext <;> simp [_root_.mul_assoc, add_assoc]

instance : InvolutiveInv (Strip F) where
  inv_inv X := by ext <;> simp

@[simp] theorem set_point (x : F.Time) : (point x).set = {x} := by
  rw [set_image]
  simp

@[simp] theorem set_one : (1 : Strip F).set = 1 := set_point 1

theorem set_mul : (X * Y).set = X.set * Y.set := by
  ext z
  rw [mem_set, mul_a, mul_b, mul_g, ← Icc_add_Icc X.le Y.le]
  constructor
  · rintro ⟨⟨a, ha, b, hb, ht⟩, hg⟩
    exact ⟨⟨a, X.g⟩, ⟨ha, rfl⟩, ⟨b, Y.g⟩, ⟨hb, rfl⟩, TimeType.ext ht hg.symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨_, hx.1, _, hy.1, rfl⟩, congrArg₂ (· * ·) hx.2 hy.2⟩

theorem set_inv : X⁻¹.set = X.set⁻¹ := by
  ext z
  change _ ↔ z⁻¹ ∈ X.set
  simp [mem_set, inv_eq_iff_eq_inv, le_neg, neg_le, and_comm]

@[simp] theorem len_mul : (X * Y).len = X.len + Y.len := by
  simp only [len, mul_a, mul_b]
  ring

@[simp] theorem len_inv : X⁻¹.len = X.len := by simp [len]; ring

theorem one_notMem_inv_mul : 1 ∉ (X⁻¹ * Y).set ↔ Disjoint X.set Y.set := by
  rw [set_mul, set_inv, Set.one_mem_inv_mul_iff, not_not, disjoint_comm]

theorem set_subset_iff : X.set ⊆ Y.set ↔ Y.a ≤ X.a ∧ X.b ≤ Y.b ∧ X.g = Y.g := by
  constructor
  · exact fun h => ⟨(h X.left_mem).1.1, (h X.right_mem).1.2, (h X.left_mem).2⟩
  · rintro ⟨ha, hb, hg⟩ x hx
    exact ⟨⟨ha.trans hx.1.1, hx.1.2.trans hb⟩, hx.2.trans hg⟩

theorem disjoint_set : Disjoint X.set Y.set ↔
    X.g ≠ Y.g ∨ X.b < Y.a ∨ Y.b < X.a := by
  rw [← one_notMem_inv_mul]
  rw [mem_set, not_and_or, mem_Icc, not_and_or, mul_g, TimeType.one_g, eq_comm (a := (1:F.G)),
      inv_g, inv_mul_eq_one]
  simp [neg_add_le_iff_le_add, or_comm]

theorem set_injective : Function.Injective (Strip.set (F := F)) := by
  intro X Y h
  obtain ⟨h₁,h₂,h₃⟩ := (X.set_subset_iff Y).mp h.le
  obtain ⟨h₄,h₅,_⟩ := (Y.set_subset_iff X).mp h.ge
  exact Strip.ext (h₄.antisymm h₁) (h₂.antisymm h₅) h₃

end Strip

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
