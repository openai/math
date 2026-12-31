module

public import OAI.NumberTheory.Langlands.CFT.IsInflation.Inflation
import OAI.NumberTheory.Langlands.CFT.Restriction

/-!
# Inflation-restriction for H²

Under H¹ vanishing on the kernel. We adjust a cocycle to trivialize
mixed terms, first in the second argument (solving a recursion along
fibers) and then in the first argument (using H¹ vanishing); such a
cocycle descends to the quotient.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {Q B G A : Type} [Group Q] [CommGroup B] [Group G] [CommGroup A]
  (σ : Act Q B) (ρ : Act G A) (φ : G →* Q) (i : B →* A)

namespace IsInflation

variable {σ ρ φ i} (hφ : Surjective φ)

include hφ

omit hφ in
private theorem right_eq {z : Z2 ρ}
    (hz : ∀ k, φ k = 1 → ∀ g, z.val g k = 1)
    (g a b) (he : φ a = φ b) :
    z.val g a = z.val g b := by
  have hk : φ (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  have e := z.property g a (a⁻¹ * b)
  rwa [hz _ hk, hz _ hk, map_one, mul_one, one_mul, mul_inv_cancel_left] at e

private theorem trivialize_both (hK : VanH1 (ρ.comp φ.ker.subtype))
    (c : H2 ρ) (hc : H2.pull ρ φ.ker.subtype c = 1) :
    ∃ z : Z2 ρ, H2.mk ρ z = c ∧
      (∀ k, φ k = 1 → ∀ g, z.val g k = 1) ∧
      (∀ k, φ k = 1 → ∀ g, z.val k g = 1) := by
  classical
  obtain ⟨z, he, hz⟩ := trivialize_right c hc
  change ∀ k, φ k = 1 → ∀ g, z.val g k = 1 at hz
  have cl (g) : IsCrossed (ρ.comp φ.ker.subtype) (fun k => z.val k g) := by
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    change φ l = 1 at hl
    change z.val (k * l) g = z.val k g * ρ k (z.val l g)
    have e := z.property k l g
    rw [hz _ hl, one_mul, right_eq hz _ (l * g) g (by rw [map_mul, hl, one_mul])] at e
    exact e.trans (mul_comm _ _)
  have aux (q : Q) : ∃ a, (q = 1 → a = 1) ∧
      ∀ k, φ k = 1 → ∀ g, φ g = q → z.val k g = ρ k a / a := by
    by_cases h : q = 1
    · subst q
      exact ⟨1, fun _ => rfl, fun k _ g hg => by rw [hz _ hg, map_one, div_one]⟩
    obtain ⟨g₀, rfl⟩ := hφ q
    obtain ⟨a, ha⟩ := hK _ (cl g₀)
    exact ⟨a, fun e => (h e).elim, fun k hk g hg =>
      (right_eq hz k g g₀ hg).trans (ha ⟨k,hk⟩)⟩
  choose x hx hx' using aux
  let y := fun g => x (φ g)
  refine ⟨z / delta ρ y, by rw [map_div, H2.mk_delta, div_one, he],
    fun k hk g => ?_, fun k hk g => ?_⟩
  · rw [zdiv_apply, div_eq_one, hz _ hk, delta_apply]
    simp [y, hk, hx 1 rfl]
  · rw [zdiv_apply, div_eq_one, delta_apply, hx' _ _ hk _ rfl]
    simp [y, hk, hx 1 rfl]

omit hφ
variable (h : IsInflation σ ρ φ i)

/-- A class trivial on the kernel comes by inflation. -/
theorem mem_range (hK : VanH1 (ρ.comp φ.ker.subtype))
    (c : H2 ρ) (hc : H2.pull ρ φ.ker.subtype c = 1) :
    c ∈ (H2.map σ ρ φ i h.equivariant).range := by
  obtain ⟨z, he, hr, hl⟩ := trivialize_both h.surjective hK c hc
  have left (a b g) (hab : φ a = φ b) : z.val a g = z.val b g := by
    have hk : φ (a⁻¹ * b) = 1 := by rw [map_mul, map_inv, hab, inv_mul_cancel]
    have e := z.property a (a⁻¹ * b) g
    rw [hr _ hk, mul_inv_cancel_left, hl _ hk, map_one, one_mul, one_mul,
      right_eq hr a _ g (by rw [map_mul, hk, one_mul])] at e
    exact e.symm
  have mem (a b) : z.val a b ∈ i.range := by
    refine h.invariants _ fun k hk => ?_
    change φ k = 1 at hk
    have e := z.property k a b
    rw [hl _ hk, hl _ hk, one_mul, mul_one,
      left (k * a) a _ (by rw [map_mul, hk, one_mul])] at e
    exact e.symm
  choose s hs using h.surjective
  choose x hx using fun a b => mem (s a) (s b)
  have e (a b) : i (x (φ a) (φ b)) = z.val a b := by
    rw [hx, left _ a _ (hs _), right_eq hr _ _ b (hs _)]
  have hcoc : IsCocycle σ x := by
    intro a b c
    obtain ⟨a, rfl⟩ := h.surjective a
    obtain ⟨b, rfl⟩ := h.surjective b
    obtain ⟨c, rfl⟩ := h.surjective c
    apply h.injective
    rw [map_mul i, map_mul i, h.equivariant, ← map_mul φ, ← map_mul φ, e, e, e, e]
    exact z.property ..
  refine ⟨H2.mk σ ⟨x, hcoc⟩, ?_⟩
  rw [H2.map_mk, ← he]
  apply congrArg
  exact Subtype.ext (funext fun a => funext (e a))

/-- The restriction of an inflated class is trivial. -/
theorem pull_map (x : H2 σ) :
    H2.pull ρ φ.ker.subtype (H2.map σ ρ φ i h.equivariant x) = 1 := by
  obtain ⟨z, rfl⟩ := H2.mk_surjective σ x
  erw [H2.map_mk, H2.pull, H2.map_mk, H2.mk_eq_one]
  refine ⟨fun _ => i (z.val 1 1), Subtype.ext ?_⟩
  funext k l
  rw [delta_apply]
  change i (z.val 1 1) * ρ k (i (z.val 1 1)) / i (z.val 1 1) = i (z.val (φ k) (φ l))
  rw [h.fixed _ _ k.property, show φ k = 1 from k.property, show φ l = 1 from l.property,
    mul_div_cancel_right]

end IsInflation

end OAI.NumberTheory.Langlands.CFT
