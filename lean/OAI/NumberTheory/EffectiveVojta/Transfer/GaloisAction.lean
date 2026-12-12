module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldHomomorphism
public import Mathlib.Algebra.Group.MinimalAxioms
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Finite Galois action

See also `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct`. For a family of Galois
extensions N of ℚ, the internal Galois group acts on `M.ty N`
with invariants the internal rationals; also a relative
fixed-point property holds for intermediate fields. In case
of bounded degree, the group is externally finite.

`Symmetry` packages this abstractly, with conjugates of an
embedding of a given subfield F. `symmetry` gives it as a
model event.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}
variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]

structure Symmetry (M : ManySortedModel C) [M.Basic] [M.NumberFieldTheory N] where
  G : Type
  [group : Group G]
  [finite : Finite G]
  [act : MulSemiringAction G (M.ty N)]
  e : G → M.Hom F N
  smul_e (g h x) : g • e h x = e (g * h) x
  e_rat (g q) : e g (M.ratHom F q) = M.ratHom N q
  height_smul (g : G) (x : M.ty N) : M.height (g • x) = M.height x
  fixed (x : M.ty N) : (∀ g : G, g • x = x) ↔ x ∈ Set.range (M.ratHom N)
  lift (g : G) (x : M.ty N) (h : ∀ j : G, (∀ a, j • e g a = e g a) → j • x = x) :
    x ∈ Set.range (e g)

attribute [instance] Symmetry.group Symmetry.finite Symmetry.act

namespace Galois

abbrev gal : Fam C where
  tag := .join (tag% "T.gal") N.tag
  ty c := N c ≃ₐ[ℚ] N c
  nonempty _ := ⟨1⟩

variable {N} {M : ManySortedModel C}

local instance : SMul (M.ty (gal N)) (M.ty N) where
  smul g x :=
    M.fn (gal N ⟶ₛ N ⟶ₛ N) (tag% "T.smul") (fun c (g : N c ≃ₐ[ℚ] N c) x => g x) g x

variable (N)

lemma finite_of_internal_injection [M.Basic] {α : Type} (i : α → M.N) (n : ℕ)
    (hi : Function.Injective i) (h : ∀ x, i x < n) : Finite α := by
  choose j hj using fun x => M.exists_natCast_of_le (h x).le
  have hj' (x) : j x < n := by
    simpa only [hj, Nat.cast_lt] using h x
  exact Finite.of_injective (fun x => (⟨j x, hj' x⟩ : Fin n)) fun _ _ e =>
    hi (by rw [hj, hj]; exact congrArg Nat.cast (congrArg Fin.val e))

def finite [∀ c, IsGalois ℚ (N c)] :
    Event fun M : ManySortedModel C => ∀ [M.Basic] (n : ℕ), M.degree N ≤ n → Finite (M.ty (gal N)) := by
  at_generic M =>
  intro _ n hn
  have h : ∃ i : M.ty (gal N ⟶ₛ .nat),
      (∀ g h, i g = i h → g = h) ∧ ∀ g, i g < M.degree N := by
    transfer
    intro c
    let j := Finite.equivFinOfCardEq (IsGalois.card_aut_eq_finrank ℚ (N c))
    exact ⟨fun g => j g, fun _ _ e => j.injective (Fin.ext e), fun g => (j g).isLt⟩
  obtain ⟨i, hi, hi'⟩ := h
  exact finite_of_internal_injection i n (fun _ _ => hi _ _) (fun g => (hi' g).trans_le hn)

def symmetry [∀ c, IsGalois ℚ (N c)] :
    Event fun M : ManySortedModel C => ∀ [M.Basic] [M.NumberFieldTheory N],
      (∃ n : ℕ, M.degree N ≤ n) → Nonempty (Symmetry F N M) := by
  at_generic M =>
  rintro _ _ ⟨n, hn⟩
  have := here% (finite N) n hn
  have laws :
      (∀ g h i : M.ty (gal N), g * h * i = g * (h * i)) ∧
      (∀ g : M.ty (gal N), 1 * g = g) ∧
      (∀ g : M.ty (gal N), g⁻¹ * g = 1) ∧
      (∀ (g h : M.ty (gal N)) (x : M.ty N), (g * h) • x = g • h • x) ∧
      (∀ x : M.ty N, (1 : M.ty (gal N)) • x = x) ∧
      (∀ g : M.ty (gal N), g • (0 : M.ty N) = 0) ∧
      (∀ (g : M.ty (gal N)) (x y : M.ty N), g • (x + y) = g • x + g • y) ∧
      (∀ g : M.ty (gal N), g • (1 : M.ty N) = 1) ∧
      (∀ (g : M.ty (gal N)) (x y : M.ty N), g • (x * y) = g • x * g • y) := by
    transfer
    exact fun _ => ⟨mul_assoc, one_mul, inv_mul_cancel,
      fun _ _ _ => rfl, fun _ => rfl, map_zero, map_add, map_one, map_mul⟩
  have he :
      ∃ e : M.ty (gal N ⟶ₛ (F.hom N)),
      (∀ g h x, g • (e h) x = (e (g * h)) x) ∧
      (∀ g q, (e g) (M.ratHom F q) = M.ratHom N q) ∧
      ∀ g z, (∀ j : M.ty (gal N), (∀ x, j • (e g) x = (e g) x) → j • z = z) →
        ∃ y, (e g) y = z := by
    transfer
    intro c
    obtain ⟨i⟩ := Embeds.nonempty (K := F) (L := N) c
    refine ⟨fun g => g.toAlgHom.toRingHom.comp i, fun _ _ _ => rfl, fun _ _ => map_ratCast .., ?_⟩
    intro g z h
    let L := (g.toAlgHom.toRingHom.comp i).toRatAlgHom.fieldRange
    change z ∈ L
    rw [← IsGalois.fixedField_fixingSubgroup L]
    intro j
    exact h j (fun x => (L.mem_fixingSubgroup_iff _).mp j.property _ ⟨x, rfl⟩)
  have ht : ∀ (g : M.ty (gal N)) (x : M.ty N), M.height (g • x) = M.height x := by
    transfer
    intro c g x
    exact OAI.NumberTheory.Transcendence.Arith.height_map g x
  have fix : ∀ x, (∀ g : M.ty (gal N), g • x = x) ↔ ∃ q, M.ratHom N q = x := by
    transfer
    exact fun _ x => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) x).symm

  obtain ⟨assoc, om, im, ms, os, sz, sa, so, sm⟩ := laws
  -- Package as an abstract group. The auxiliary instance here uses only
  -- one, mul, inv; division/power from it needn't be defeq the ManySortedModel ones.
  let := Group.ofLeftAxioms assoc om im
  let : MulSemiringAction (M.ty (gal N)) (M.ty N) := {
    mul_smul := ms
    one_smul := os
    smul_zero := sz
    smul_add := sa
    smul_one := so
    smul_mul := sm
  }
  obtain ⟨e, h₁, h₂, h₃⟩ := he
  exact ⟨⟨_, e, h₁, h₂, ht, fix, h₃⟩⟩

end Galois

/-- A family of Galois extensions to which we'll apply the transfer. -/
structure Extension where
  N : Fam C
  [field : ∀ c, Field (N c)]
  [nf : ∀ c, NumberField (N c)]
  [galois : ∀ c, IsGalois ℚ (N c)]
  [embeds : Embeds F N]
  bound (c) : Module.finrank ℚ (N c) ≤ Module.finrank ℚ (F c) ^ Module.finrank ℚ (F c)

namespace Extension
attribute [instance] field nf galois embeds

/-- Choose an extension via `OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_closure`. -/
def chosen : Extension F :=
  let L (c : C) := Classical.choice (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.exists_closure (F c))
  { N :=
      { tag := .join (tag% "T.extension") F.tag
        ty c := (L c).N
        nonempty c := ⟨(0 : (L c).N)⟩ }
    field c := (L c).field
    nf c := (L c).nf
    galois c := (L c).galois
    embeds := ⟨fun c => ⟨(L c).emb⟩⟩
    bound c := (L c).bound }

variable {F}

def bounded (X : Extension F) : Event fun M : ManySortedModel C => ∀ [M.Basic],
    (∃ n : ℕ, M.degree F ≤ n) → ∃ n : ℕ, M.degree X.N ≤ n := by
  at_generic M =>
  rintro _ ⟨n, hn⟩
  have h : M.degree X.N ≤ M.pow (M.degree F) (M.degree F) := by
    transfer
    exact X.bound
  obtain ⟨k, hk⟩ := M.exists_natCast_of_le hn
  exact ⟨k^k, by rw [Nat.cast_pow]; rw [hk] at h; exact h⟩

end Extension
end OAI.NumberTheory.EffectiveVojta.Transfer
