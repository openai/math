module

public import OAI.NumberTheory.Langlands.CFT.Low

/-!
# Inflation

An inflation situation consists of a surjection of groups `G → Q` and
an identification of one module with the invariants under the kernel on
the other. If H¹ on the kernel vanishes, inflation surjects on H¹ and
injects on H².
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CFT

open Function

variable {Q B G A : Type} [Group Q] [CommGroup B] [Group G] [CommGroup A]
  (σ : Act Q B) (ρ : Act G A) (φ : G →* Q) (i : B →* A)

/-- Data for inflation. -/
structure IsInflation : Prop where
  equivariant : Equivariant σ ρ φ i
  surjective : Surjective φ
  injective : Injective i
  invariants (a : A) : (∀ k ∈ φ.ker, ρ k a = a) → a ∈ i.range

namespace IsInflation

variable {σ ρ φ i} (h : IsInflation σ ρ φ i)

include h

theorem fixed (b) (k) (hk : k ∈ φ.ker) : ρ k (i b) = i b := by
  rw [← h.equivariant, show φ k = 1 from hk, act_one]

private theorem desc {z : Z2 σ} {x : G → A}
    (hx : delta ρ x = zmap σ ρ φ i h.equivariant z)
    (hxk : ∀ k ∈ φ.ker, x k = i (z.val 1 1)) :
    ∃ y : Q → B, delta σ y = z ∧ ∀ g, i (y (φ g)) = x g := by
  have d (g g') :
      x g * ρ g (x g') = i (z.val (φ g) (φ g')) * x (g * g') := by
    rw [← div_eq_iff_eq_mul, ← delta_apply, hx]
    rfl
  have right (g k) (hk : φ k = 1) : x (g * k) = x g := by
    have e := d g k
    rw [hk, z_one_right, hxk k hk, h.equivariant, mul_comm] at e
    exact mul_left_cancel e.symm
  have fiber (g g') (he : φ g = φ g') : x g = x g' := by
    simpa using right g' (g'⁻¹ * g) (by rw [map_mul, map_inv, he, inv_mul_cancel])
  have mem (g) : x g ∈ i.range := by
    apply h.invariants
    intro k hk
    change φ k = 1 at hk
    have e := d k g
    rw [hk, z_one_left, hxk k hk, fiber (k * g) g (by rw [map_mul, hk, one_mul])] at e
    exact mul_left_cancel e
  choose s hs using h.surjective
  choose y hy using fun q => mem (s q)
  have e (g) : i (y (φ g)) = x g := (hy _).trans (fiber _ _ (hs _))
  refine ⟨y, ?_, e⟩
  apply Subtype.ext
  funext q q'
  obtain ⟨g, rfl⟩ := h.surjective q
  obtain ⟨g', rfl⟩ := h.surjective q'
  apply h.injective
  rw [delta_apply, map_div, map_mul i, h.equivariant, ← map_mul φ,
    e, e, e, div_eq_iff_eq_mul, d]

variable (hK : VanH1 (ρ.comp φ.ker.subtype))

include hK

private theorem desc_mod {z : Z2 σ} {x : G → A}
    (hx : delta ρ x = zmap σ ρ φ i h.equivariant z) :
    ∃ (a : A) (y : Q → B), delta σ y = z ∧
      ∀ g, i (y (φ g)) = x g / principal ρ a g := by
  let c := i (z.val 1 1)
  have cl : IsCrossed (ρ.comp φ.ker.subtype) (fun k => x k / c) := by
    rintro ⟨k, hk⟩ ⟨l, hl⟩
    change φ k = 1 at hk
    change φ l = 1 at hl
    have d : x k * ρ k (x l) = c * x (k * l) := by
      rw [← div_eq_iff_eq_mul, ← delta_apply, hx]
      change i (z.val (φ k) (φ l)) = c
      rw [hk, hl]
    change x (k * l) / c = x k / c * ρ k (x l / c)
    rw [map_div, show ρ k c = c from h.fixed _ k hk, div_mul_div_comm, d,
      mul_div_mul_left_eq_div]
  obtain ⟨a, ha⟩ := hK _ cl
  refine ⟨a, h.desc (x := x / principal ρ a) ?_ ?_⟩
  · rw [map_div, delta_principal, div_one, hx]
  intro k hk
  exact div_eq_iff_comm.mp (ha ⟨k, hk⟩)

/-- Injectivity of inflation on H². -/
theorem h2_injective : Injective (H2.map σ ρ φ i h.equivariant) := by
  rw [injective_iff_map_eq_one]
  intro c
  obtain ⟨z, rfl⟩ := H2.mk_surjective σ c
  rw [H2.map_mk, H2.mk_eq_one, H2.mk_eq_one]
  rintro ⟨x, hx⟩
  obtain ⟨_, y, hy, _⟩ := h.desc_mod hK hx
  exact ⟨y, hy⟩

/-- Vanishing H¹ via inflation-restriction. -/
theorem vanH1 (hQ : VanH1 σ) : VanH1 ρ := by
  intro x hx
  have d : delta ρ x = zmap σ ρ φ i h.equivariant 1 := by
    rw [map_one, (isCrossed_iff_delta ..).mp hx]
  obtain ⟨a, y, hy, e⟩ := h.desc_mod hK d
  obtain ⟨b, hb⟩ := hQ y ((isCrossed_iff_delta ..).mpr hy)
  refine ⟨i b * a, fun g => ?_⟩
  change x g = principal ρ (i b * a) g
  rw [map_mul, Pi.mul_apply, ← div_eq_iff_eq_mul, ← e, hb, map_div,
    h.equivariant, principal_apply]

end IsInflation

end OAI.NumberTheory.Langlands.CFT
