module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Splits
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Assembling an integral duality from one-step isogenies -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open Function

variable {X X' X'' Y Y' Y'' : Type*}
  [AddCommGroup X] [AddCommGroup X'] [AddCommGroup X'']
  [AddCommGroup Y] [AddCommGroup Y'] [AddCommGroup Y'']

lemma annihilator [Finite Y] (d : X →+ Y →+ Circ)
    (h : ∀ y, (∀ x, d x y = 0) → y = 0) :
    Surjective d := by
  intro a
  suffices ha : (a : (Y →+ Circ) ⧸ d.range) = 0 from (QuotientAddGroup.eq_zero_iff _).mp ha
  apply Circ.eq_zero
  intro ψ
  obtain ⟨y, hy⟩ := Circ.eval_surjective (ψ.comp (QuotientAddGroup.mk' d.range))
  have h' (b) : ψ ((b : Y →+ Circ) : (Y →+ Circ) ⧸ d.range) = b y := hy b
  rw [h', h y, map_zero]
  intro x
  have hx : (d x : (Y →+ Circ) ⧸ d.range) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  rw [← h', hx, map_zero]

/-- Weak pullback criterion for one step in a duality proof. -/
def Lock (d : X →+ Y →+ Circ) (d' : X' →+ Y' →+ Circ) (f : X →+ X') (g : Y' →+ Y) : Prop :=
  ∀ x' (χ : Y →+ Circ), d' x' = χ.comp g → ∃ x, f x = x' ∧ d x = χ

namespace Lock

variable {d : X →+ Y →+ Circ} {d' : X' →+ Y' →+ Circ} {d'' : X'' →+ Y'' →+ Circ}
    {f : X →+ X'} {g : Y' →+ Y} {f' : X' →+ X''} {g' : Y'' →+ Y'}

lemma trans (h : Lock d d' f g) (h' : Lock d' d'' f' g') :
    Lock d d'' (f'.comp f) (g.comp g') := by
  intro a χ e
  obtain ⟨b, rfl, e'⟩ := h' a (χ.comp g) e
  obtain ⟨c, rfl, hc⟩ := h b χ e'
  exact ⟨c, rfl, hc⟩

lemma surj_of_surj (h : Lock d d' f g) (hs : Surjective d') : Surjective d := by
  intro χ
  obtain ⟨x', h'⟩ := hs (χ.comp g)
  obtain ⟨x, _, e⟩ := h x' χ h'
  exact ⟨_, e⟩

lemma of_ker
    (comm : ∀ x y, d' (f x) y = d x (g y))
    (hc : ∀ x', (∀ y, g y = 0 → d' x' y = 0) → ∃ x, f x = x')
    (hk : ∀ χ : Y →+ Circ, (∀ y, χ (g y) = 0) → ∃ x, f x = 0 ∧ d x = χ) :
    Lock d d' f g := by
  intro a χ e
  obtain ⟨x, rfl⟩ := hc a (by intro y hy; simp [e, hy])
  obtain ⟨z, hz, hz'⟩ := hk (χ - d x) (by intro y; simp [← comm, e])
  exact ⟨z + x, by simp [hz], by simp [hz']⟩

/-- When Y is fg and coker(g) torsion it suffices to detect y by some x. -/
lemma ker_of_detect [AddGroup.FG Y]
    (comm : ∀ x y, d' (f x) y = d x (g y))
    (ht : ∀ y : Y, ∃ n : ℕ, n ≠ 0 ∧ n • y ∈ g.range)
    (h : ∀ y, (∀ x, f x = 0 → d x y = 0) → y ∈ g.range)
    (χ : Y →+ Circ) (hχ : ∀ y, χ (g y) = 0) :
    ∃ x, f x = 0 ∧ d x = χ := by
  have : Finite (Y ⧸ g.range) := AddCommGroup.finite_of_fg_isAddTorsion _ <| by
    intro y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    obtain ⟨n, h₁, h₂⟩ := ht y
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero h₁, by
      rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr h₂⟩
  let e : f.ker →+ (Y ⧸ g.range) →+ Circ := {
    toFun x := QuotientAddGroup.lift _ (d x) (by
      rintro _ ⟨y, rfl⟩
      have h0 : f x = 0 := x.property
      rw [AddMonoidHom.mem_ker, ← comm, h0, map_zero]; rfl)
    map_zero' := AddMonoidHom.ext fun y => by
      induction y using QuotientAddGroup.induction_on
      simp
    map_add' x z := AddMonoidHom.ext fun y => by
      induction y using QuotientAddGroup.induction_on
      simp }
  have hs : Surjective e := annihilator _ (by
    intro y hy
    induction y using QuotientAddGroup.induction_on with
    | H y => exact (QuotientAddGroup.eq_zero_iff _).mpr (h y (fun x hx => hy ⟨x, hx⟩)))
  obtain ⟨x, hx⟩ := hs (QuotientAddGroup.lift _ χ (by rintro _ ⟨y, rfl⟩; exact hχ y))
  exact ⟨x, x.property, AddMonoidHom.ext fun y => DFunLike.congr_fun hx (y : Y ⧸ g.range)⟩

/-- If Lock holds prime by prime and Y fg, d is surjective with divisible kernel. -/
lemma assemble [AddGroup.FG Y]
    (h : ∀ p : ℕ, p.Prime → Lock d d (nsmulAddMonoidHom p) (nsmulAddMonoidHom p)) :
    Splits d := by
  have all (n : ℕ) (hn : n ≠ 0) : Lock d d (nsmulAddMonoidHom n) (nsmulAddMonoidHom n) := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one =>
      intro x χ e
      exact ⟨x, one_nsmul x, e.trans (AddMonoidHom.ext fun y => congrArg χ (one_nsmul y))⟩
    | prime n hp => exact h _ hp
    | mul m n ih jh =>
      obtain ⟨hm, hn⟩ := mul_ne_zero_iff.mp hn
      have hx : nsmulAddMonoidHom (α := X) (m*n) =
          (nsmulAddMonoidHom m).comp (nsmulAddMonoidHom n) :=
        AddMonoidHom.ext (mul_smul m n)
      have hy : nsmulAddMonoidHom (α := Y) (m*n) =
          (nsmulAddMonoidHom n).comp (nsmulAddMonoidHom m) := by
        rw [mul_comm]; exact AddMonoidHom.ext (mul_smul n m)
      rw [hx, hy]
      exact trans (jh hn) (ih hm)
  constructor
  · intro χ
    have hf : Finite χ.range := AddCommGroup.finite_of_fg_isAddTorsion _ <| by
      rintro ⟨x, hx⟩
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q.den, Nat.pos_of_ne_zero q.den_nz, Subtype.ext ?_⟩
      change q.den • (q : Circ) = 0
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff, nsmul_eq_mul]
      exact ⟨q.num, by rw [zsmul_eq_mul, mul_one, mul_comm, Rat.mul_den_eq_num]⟩
    obtain ⟨x, _, hx⟩ := all _ (Nat.card_pos (α := χ.range)).ne' 0 χ (by
      rw [map_zero]
      refine AddMonoidHom.ext fun y => ?_
      change 0 = χ (Nat.card χ.range • y)
      rw [map_nsmul]
      have := Fintype.ofFinite χ.range
      have hz : Nat.card χ.range • χ.rangeRestrict y = 0 := by
        rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
      exact (congrArg Subtype.val hz).symm)
    exact ⟨x, hx⟩
  · intro n hn x hx
    obtain ⟨z, hz, hz'⟩ := all _ hn x 0 hx
    exact ⟨z, hz', hz⟩

end Lock
end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
