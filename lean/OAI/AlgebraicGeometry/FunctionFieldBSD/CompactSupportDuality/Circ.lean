module

public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! # Fractions and additive characters -/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Function

abbrev Circ := AddCircle (1 : ℚ)

namespace Circ

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

lemma extend (a : X →+ Y) (ha : Injective a) (g : X →+ Circ) :
    ∃ u : Y →+ Circ, u.comp a = g :=
  (Module.Baer.of_divisible Circ).extension_property_addMonoidHom _ ha _

lemma factor (a : X →+ Y) (g : X →+ Circ) (h : ∀ x, a x = 0 → g x = 0) :
    ∃ u : Y →+ Circ, u.comp a = g := by
  let e := a.rangeRestrict.liftOfSurjective (G₃ := Circ) a.rangeRestrict_surjective
  have ha : a.rangeRestrict.ker ≤ g.ker :=
    fun x hx => h _ (congrArg Subtype.val (show a.rangeRestrict x = 0 from hx))
  obtain ⟨u, hu⟩ := extend a.range.subtype a.range.subtype_injective (e ⟨g, ha⟩)
  have p := congrArg Subtype.val (e.symm_apply_apply ⟨g, ha⟩)
  rw [← hu] at p
  exact ⟨_, p⟩

lemma eq_zero (x : X) (h : ∀ g : X →+ Circ, g x = 0) : x = 0 :=
  CharacterModule.eq_zero_of_character_apply h

/-- Standard additive character; `Q/Z` analogue of Mathlib `ZMod.toAddCircle`. -/
def frac (n : ℕ) : ZMod n →+ Circ :=
  ZMod.lift n ⟨{
    toFun z := ↑((z : ℚ) / n)
    map_zero' := by simp
    map_add' x y := by rw [Int.cast_add, add_div, AddCircle.coe_add] }, by
      change ((((↑n : ℤ) : ℚ) / n : ℚ) : Circ) = 0
      cases n
      · simp
      · rw [Int.cast_natCast, div_self (by positivity)]
        exact AddCircle.coe_period _⟩

lemma frac_intCast (n : ℕ) (z : ℤ) : frac n z = ↑((z : ℚ) / n) := ZMod.lift_coe ..

lemma frac_natCast (n k : ℕ) : frac n k = ↑((k : ℚ) / n) := by
  simpa only [Int.cast_natCast] using frac_intCast n k

lemma frac_kill (n : ℕ) (x : ZMod n) : n • frac n x = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

lemma frac_injective (n : ℕ) [NeZero n] : Injective (frac n) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x h
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [frac_intCast, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [zsmul_eq_mul, mul_one, eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne n)), mul_comm] at ha
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨a, by exact_mod_cast ha.symm⟩

lemma mem_range_frac (n : ℕ) [NeZero n] (x : Circ) :
    x ∈ (frac n).range ↔ n • x = 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨z, rfl⟩
    exact frac_kill ..
  obtain ⟨a, _, ha⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp h
  exact ⟨a, by rw [frac_natCast, ← ha, mul_one]⟩

private lemma enough (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity (Multiplicative Circ) n := by
  have hx : addOrderOf (frac n 1) = n := by
    rw [← Nat.cast_one (R := ZMod n), frac_natCast, Nat.cast_one]
    exact AddCircle.addOrderOf_period_div (NeZero.pos n)
  refine ⟨⟨Multiplicative.ofAdd (frac n 1), IsPrimitiveRoot.iff_orderOf.mpr hx⟩,
    ⟨⟨rootsOfUnity.mkOfPowEq (Multiplicative.ofAdd (frac n 1)) (frac_kill ..), ?_⟩⟩⟩
  intro ξ
  have h : n • Multiplicative.toAdd ξ.val.val = 0 := by
    exact congrArg Units.val (show ξ.val ^ n = 1 from ξ.property)
  obtain ⟨z, hz⟩ := (mem_range_frac _ _).mpr h
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨a, Subtype.ext (Units.ext ?_)⟩
  rw [SubgroupClass.coe_zpow, Units.val_zpow_eq_zpow_val]
  change a • frac n 1 = _
  rwa [← map_zsmul, zsmul_eq_mul, mul_one]

private def toMult :
    (X →+ Circ) ≃ (Multiplicative X →* (Multiplicative Circ)ˣ) :=
  AddMonoidHom.toMultiplicative.trans
    { toFun f := toUnits.toMonoidHom.comp f
      invFun g := toUnits.symm.toMonoidHom.comp g
      left_inv f := by ext; simp
      right_inv g := by ext; simp }

lemma card_hom (X : Type*) [AddCommGroup X] [Finite X] :
    Nat.card (X →+ Circ) = Nat.card X := by
  have := enough (Monoid.exponent (Multiplicative X))
  exact (Nat.card_congr toMult).trans
    (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _)

lemma finite_hom (X : Type*) [AddCommGroup X] [Finite X] : Finite (X →+ Circ) :=
  Nat.finite_of_card_ne_zero (by rw [card_hom]; exact Nat.card_pos.ne')

lemma eval_surjective [Finite X] (f : (X →+ Circ) →+ Circ) :
    ∃ x : X, ∀ g, f g = g x := by
  have := finite_hom X
  have := finite_hom (X →+ Circ)
  let e : X → ((X →+ Circ) →+ Circ) := fun x => ⟨⟨fun g => g x, rfl⟩, fun _ _ => rfl⟩
  have hi : Injective e := by
    intro x y he
    exact sub_eq_zero.mp (eq_zero _ fun g => by
      rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun he g)
  have bij := (Nat.bijective_iff_injective_and_card e).mpr
    ⟨hi, by rw [card_hom, card_hom]⟩
  obtain ⟨x, rfl⟩ := bij.2 f
  exact ⟨x, fun _ => rfl⟩


section
variable (n : ℕ) [NeZero n]

lemma exists_fact_frac (f : X →+ Circ) (hf : ∀ x, n • f x = 0) :
    ∃ g : X →+ ZMod n, ∀ x, frac n (g x) = f x := by
  choose g hg using fun x => (mem_range_frac n (f x)).mpr (hf x)
  exact ⟨{ toFun := g
           map_zero' := frac_injective n (by rw [hg, map_zero, map_zero])
           map_add' := fun x y => frac_injective n (by rw [map_add, hg, hg, hg, map_add]) }, hg⟩

omit [NeZero n] in
lemma frac_mul (m : ℕ) [NeZero m] (z : ℤ) :
    frac (m*n) ((m : ℤ)*z : ℤ) = frac n z := by
  rw [frac_intCast, frac_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

end

end Circ
end OAI.AlgebraicGeometry.FunctionFieldBSD
