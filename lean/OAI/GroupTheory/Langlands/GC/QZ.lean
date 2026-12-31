module

public import OAI.NumberTheory.Langlands.QZ
public import OAI.GroupTheory.Langlands.GC.Character
public import OAI.GroupTheory.Langlands.GC.Perfect

/-!
# Finite duality into Q/Z
-/

public section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

theorem divisible_QZ : Divisible QZ := by
  intro n hn x
  obtain ⟨x,rfl⟩ := QZ.ofRat_surjective x
  exact ⟨QZ.ofRat (x/n), by rw [← map_nsmul,nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩

theorem goodTorsion_QZ {n} (hn : n ≠ 0) : GoodTorsion QZ n := by
  refine ⟨QZ.frac n,QZ.addOrderOf_frac n hn,fun y hy ↦ ?_⟩
  obtain ⟨k,e⟩ := QZ.eq_zsmul_frac hn hy
  exact ⟨_,e.symm⟩

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem card_QZ_dual [Finite A] : Nat.card (A →+ QZ) = Nat.card A :=
  card_dual divisible_QZ 0 (fun _ ↦ zero_smul ..) (fun _ hn _ ↦ goodTorsion_QZ hn)

theorem finite_QZ_dual [Finite A] : Finite (A →+ QZ) :=
  (Nat.card_pos_iff.mp (by rw [card_QZ_dual]; exact Nat.card_pos)).2

theorem zero_of_QZ [Finite A] (x : A) (h : ∀ t : A →+ QZ, t x = 0) : x = 0 :=
  separates divisible_QZ x (goodTorsion_QZ (addOrderOf_pos x).ne') h

variable {p : A →+ B →+ QZ}

theorem SeparatesLeft.finite [Finite B] (h : SeparatesLeft p) : Finite A :=
  letI := finite_QZ_dual (A := B)
  Finite.of_injective _ h.injective

theorem SeparatesRight.finite [Finite A] (h : SeparatesRight p) : Finite B :=
  h.flip.finite

theorem SeparatesLeft.card_le [Finite B] (h : SeparatesLeft p) : Nat.card A ≤ Nat.card B := by
  have := finite_QZ_dual (A := B)
  rw [← card_QZ_dual (A := B)]
  exact Nat.card_le_card_of_injective _ h.injective

theorem SeparatesRight.card_le [Finite A] (h : SeparatesRight p) : Nat.card B ≤ Nat.card A :=
  h.flip.card_le

theorem Nondegenerate.card [Finite B] (h : Nondegenerate p) : Nat.card A = Nat.card B :=
  letI := h.left.finite
  le_antisymm h.left.card_le h.right.card_le

theorem SeparatesLeft.bijective_of_card [Finite B] (h : SeparatesLeft p)
    (hc : Nat.card B ≤ Nat.card A) : Function.Bijective p := by
  have := finite_QZ_dual (A := B)
  rw [Nat.bijective_iff_injective_and_card,card_QZ_dual]
  exact ⟨h.injective,le_antisymm h.card_le hc⟩

theorem SeparatesLeft.nondegenerate_of_card [Finite B] (h : SeparatesLeft p)
    (hc : Nat.card B ≤ Nat.card A) : Nondegenerate p :=
  ⟨h, fun y hy ↦ zero_of_QZ _ fun t ↦ by
    obtain ⟨x,rfl⟩ := (h.bijective_of_card hc).surjective t
    exact hy x⟩

theorem Nondegenerate.bijective [Finite B] (h : Nondegenerate p) : Function.Bijective p :=
  h.left.bijective_of_card (le_of_eq h.card.symm)

/-- Finite reflexivity. -/
theorem exists_eval [Finite B] (u : (B →+ QZ) →+ QZ) :
    ∃ y : B, ∀ t : B →+ QZ, t y = u t := by
  have := finite_QZ_dual (A := B)
  let p := (AddMonoidHom.id (B →+ QZ)).flip
  have hp : SeparatesLeft p := fun _ h ↦ zero_of_QZ _ h
  obtain ⟨y,rfl⟩ := (hp.bijective_of_card card_QZ_dual.le).surjective u
  exact ⟨y, fun _ ↦ rfl⟩

/-- Represent any functional killing the left radical. -/
theorem exists_pair_eq [Finite B] (p : A →+ B →+ QZ) (u : A →+ QZ)
    (h : ∀ x, (∀ y, p x y = 0) → u x = 0) :
    ∃ y, ∀ x, p x y = u x := by
  obtain ⟨v,hv⟩ := divisible_QZ.extend p u
    (fun x hx ↦ h x (fun _ ↦ by rw [hx]; rfl))
  obtain ⟨y,hy⟩ := exists_eval v
  exact ⟨y, fun x ↦ (hy _).trans (hv x)⟩

theorem SeparatesRight.surjective [Finite A] (h : SeparatesRight p) :
    Function.Surjective p := by
  intro u
  obtain ⟨x,hx⟩ := exists_pair_eq p.flip u (fun y hy ↦ by rw [h y hy,map_zero])
  exact ⟨x, AddMonoidHom.ext hx⟩

end OAI.GroupTheory.Langlands.GC
