module

public import OAI.NumberTheory.Langlands.CFT.H2.Map

/-! Elementary identities on cochains. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {G A : Type} [Group G] [CommGroup A] (ρ : Act G A)

/-- Principal crossed homomorphism. -/
def principal : A →* (G → A) where
  toFun a g := ρ g a / a
  map_one' := by funext g; simp
  map_mul' a b := by funext g; simp [div_mul_div_comm]

theorem principal_apply (a : A) (g : G) :
    principal ρ a g = ρ g a / a := rfl

theorem isCrossed_principal (a : A) : IsCrossed ρ (principal ρ a) := by
  intro g h
  rw [principal_apply, principal_apply, principal_apply, map_div, act_mul,
    mul_comm, div_mul_div_cancel]

theorem isCrossed_iff_delta (x : G → A) :
    IsCrossed ρ x ↔ delta ρ x = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    funext g k
    rw [delta_apply, ← h g k, div_self']
    rfl
  · intro h g k
    symm
    rw [← div_eq_one, ← delta_apply, h]
    rfl

@[simp] theorem delta_principal (a : A) : delta ρ (principal ρ a) = 1 :=
  (isCrossed_iff_delta ..).mp (isCrossed_principal ρ a)

variable {ρ}

theorem IsCrossed.div {x y : G → A} (hx : IsCrossed ρ x) (hy : IsCrossed ρ y) :
    IsCrossed ρ (x / y) := by
  rw [isCrossed_iff_delta] at *
  rw [map_div, hx, hy, div_one]

theorem IsCrossed.one {x : G → A} (hx : IsCrossed ρ x) : x 1 = 1 := by
  have h := hx 1 1
  rw [act_one, mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem VanH1.mem {x : G → A} (h : VanH1 ρ) (hx : IsCrossed ρ x) :
    x ∈ (principal ρ).range := by
  obtain ⟨a, ha⟩ := h x hx
  exact ⟨a, (funext ha).symm⟩

theorem z_one_left (z : Z2 ρ) (g : G) :
    z.val 1 g = z.val 1 1 := by
  have h := z.property 1 1 g
  rw [mul_one, act_one, one_mul] at h
  exact mul_right_cancel h.symm

theorem z_one_right (z : Z2 ρ) (g : G) :
    z.val g 1 = ρ g (z.val 1 1) := by
  have h := z.property g 1 1
  rw [mul_one, mul_one] at h
  exact mul_right_cancel h

theorem zdiv_apply (z w : Z2 ρ) (g h : G) :
    (z / w).val g h = z.val g h / w.val g h := rfl

end OAI.NumberTheory.Langlands.CFT
