module

public import OAI.NumberTheory.Langlands.CFT.Low
public import Mathlib.GroupTheory.Index

/-! The kernel of restriction is killed by the index. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {G A : Type} [Group G] [CommGroup A] {ρ : Act G A} {H : Subgroup G}

private theorem trivialize (c : H2 ρ) (hc : H2.pull ρ H.subtype c = 1) :
    ∃ z : Z2 ρ, H2.mk ρ z = c ∧
      ∀ k, k ∈ H → ∀ l, l ∈ H → z.val k l = 1 := by
  classical
  obtain ⟨z, rfl⟩ := H2.mk_surjective ρ c
  erw [H2.pull, H2.map_mk, H2.mk_eq_one] at hc
  obtain ⟨x, hx⟩ := hc
  let y (g : G) := if h : g ∈ H then x ⟨g,h⟩ else 1
  refine ⟨z / delta ρ y, by rw [map_div, H2.mk_delta, div_one], fun k hk l hl => ?_⟩
  rw [zdiv_apply, div_eq_one, delta_apply]
  have hkl := H.mul_mem hk hl
  simp only [y, dite_eq_left hk, dite_eq_left hl, dite_eq_left hkl]
  exact congrArg (fun w => w.val ⟨k,hk⟩ ⟨l,hl⟩) hx.symm

theorem trivialize_right (c : H2 ρ) (hc : H2.pull ρ H.subtype c = 1) :
    ∃ z : Z2 ρ, H2.mk ρ z = c ∧
      ∀ k, k ∈ H → ∀ g, z.val g k = 1 := by
  obtain ⟨z, he, hz⟩ := trivialize c hc
  let r (g : G) := g⁻¹ * (g : G ⧸ H).out
  have hr (g) : r g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq _).symm
  let y (g) := z.val g (r g)
  refine ⟨z / delta ρ y, by rw [map_div, H2.mk_delta, div_one, he], fun k hk g => ?_⟩
  rw [zdiv_apply, div_eq_one, delta_apply, show y k = 1 from hz _ hk _ (hr _),
    map_one, mul_one, eq_comm, div_eq_iff_eq_mul, eq_comm]
  change z.val _ _ * z.val _ (r (g * k)) = _
  rw [z.property, hz _ hk _ (hr _), map_one, one_mul,
    show k * r (g * k) = r g from by simp [r, QuotientGroup.mk_mul_of_mem _ hk, mul_assoc]]

private theorem prod_coset [Fintype (G ⧸ H)] (x : G → A)
    (hx : ∀ g k, k ∈ H → x (g * k) = x g)
    (g : G) :
    ∏ q : G ⧸ H, x (g * q.out) = ∏ q : G ⧸ H, x q.out := by
  refine Eq.trans ?_ (Equiv.prod_comp (MulAction.toPerm g) (fun q : G ⧸ H => x q.out))
  refine Finset.prod_congr rfl fun q _ => ?_
  have h : ((g * q.out : G) : G ⧸ H) = g • q := by
    change g • (q.out : G ⧸ H) = g • q
    rw [QuotientGroup.out_eq']
  have hk := QuotientGroup.eq.mp ((Quotient.out_eq _).trans h.symm)
  simpa using hx (g • q).out _ hk

variable [Finite G]

/-- A class vanishing on a subgroup is killed by its index. -/
theorem h2_pow_index (c : H2 ρ) (hc : H2.pull ρ H.subtype c = 1) :
    c ^ H.index = 1 := by
  obtain ⟨z, rfl, hz⟩ := trivialize_right c hc
  rw [← map_pow, H2.mk_eq_one]
  let := Fintype.ofFinite (G ⧸ H)
  let y (g : G) := ∏ q : G ⧸ H, z.val g q.out
  refine ⟨y, Subtype.ext (funext fun g => funext fun l => ?_)⟩
  rw [delta_apply]
  change y g * ρ g (y l) / y (g * l) = z.val g l ^ H.index
  have hcos := prod_coset (H := H) (z.val g) (fun a k hk => by
    have e := z.property g a k
    rw [hz _ hk, hz _ hk, map_one, one_mul, mul_one] at e
    exact e.symm) l
  have e := Finset.prod_congr (s₁ := Finset.univ) rfl
    (fun q (_ : q ∈ Finset.univ) => z.property g l (q : G ⧸ H).out)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_mul_distrib, hcos, ← map_prod] at e
  rw [div_eq_iff_eq_mul, mul_comm, Subgroup.index, Nat.card_eq_fintype_card]
  exact e.symm

/-- A crossed homomorphism principal on a subgroup is principal after
raising to the index. -/
theorem crossed_pow_index {x : G → A} (hx : IsCrossed ρ x) (a : A)
    (ha : ∀ k ∈ H, x k = ρ k a / a) :
    x ^ H.index ∈ (principal ρ).range := by
  let := Fintype.ofFinite (G ⧸ H)
  let y := x / principal ρ a
  have he : x = y * principal ρ a := (div_mul_cancel ..).symm
  rw [he, mul_pow, ← map_pow]
  refine (principal ρ).range.mul_mem ?_ ⟨_, rfl⟩
  have hy : IsCrossed ρ y := hx.div (isCrossed_principal _ _)
  let b := ∏ q : G ⧸ H, y q.out
  refine ⟨b⁻¹, ?_⟩
  funext g
  have e := prod_coset (H := H) y (fun g k hk => by
    have hyk : y k = 1 := div_eq_one.mpr (ha k hk)
    rw [hy, hyk, map_one, mul_one]) g
  simp_rw [hy g] at e
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_prod] at e
  rw [principal_apply, map_inv, div_eq_inv_mul, inv_inv, ← div_eq_mul_inv, div_eq_iff_eq_mul,
    Pi.pow_apply, Subgroup.index, Nat.card_eq_fintype_card]
  exact e.symm

end OAI.NumberTheory.Langlands.CFT
