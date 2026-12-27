module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Module.CharacterModule

/-!
# Character duality for finite abelian groups

Uses character modules from mathlib, in plain additive-group notation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Function

abbrev QModZ := AddCircle (1 : ℚ)

namespace QModZ

abbrev Dual (A : Type*) [AddCommGroup A] := A →+ QModZ

def torsion (n : ℕ) : AddSubgroup QModZ := (n • AddMonoidHom.id _).ker

variable {n : ℕ}

lemma mem_torsion {x : QModZ} : x ∈ torsion n ↔ n • x = 0 := Iff.rfl

abbrev generator (n : ℕ) : QModZ := ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))

lemma order_generator [NeZero n] : addOrderOf (generator n) = n :=
  AddCircle.addOrderOf_period_div (NeZero.pos n)

lemma torsion_eq [NeZero n] : torsion n = AddSubgroup.zmultiples (generator n) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨m,-,hm⟩ :=
      (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).mp (mem_torsion.mp hx)
    rw [AddCircle.natCast_div_mul_eq_nsmul] at hm
    exact ⟨m, (natCast_zsmul _ _).trans hm⟩
  · rw [AddSubgroup.zmultiples_le, mem_torsion, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      order_generator]

lemma card_torsion (n : ℕ) [NeZero n] : Nat.card (torsion n) = n := by
  rw [torsion_eq, Nat.card_zmultiples, order_generator]

instance [NeZero n] : Finite (torsion n) :=
  Nat.finite_of_card_ne_zero (by rw [card_torsion]; exact NeZero.ne n)

instance [NeZero n] : IsAddCyclic (torsion n) := by
  rw [torsion_eq]
  infer_instance

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

abbrev dual (f : A →+ B) : Dual B →+ Dual A := f.compHom'

@[simp]
lemma dual_apply (f : A →+ B) (χ : Dual B) (a : A) : dual f χ a = χ (f a) := rfl

lemma eq_zero {a : A} (h : ∀ χ : Dual A, χ a = 0) : a = 0 :=
  CharacterModule.eq_zero_of_character_apply h

lemma dual_surjective (f : A →+ B) (hf : Injective f) : Surjective (dual f) :=
  (Module.Baer.of_divisible _).extension_property_addMonoidHom f hf

lemma dual_injective (f : A →+ B) (hf : Surjective f) : Injective (dual f) := by
  intro χ ψ h
  ext b
  obtain ⟨a,rfl⟩ := hf b
  exact DFunLike.congr_fun h a

lemma mem_range_iff (f : A →+ B) (b : B) :
    b ∈ f.range ↔ ∀ χ : Dual B, dual f χ = 0 → χ b = 0 := by
  constructor
  · rintro ⟨a,rfl⟩ χ h
    exact DFunLike.congr_fun h a
  · intro h
    refine (QuotientAddGroup.eq_zero_iff _).mp (eq_zero fun χ => ?_)
    exact h (χ.comp (QuotientAddGroup.mk' _)) (by
      ext a
      have : QuotientAddGroup.mk' f.range (f a) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
      exact (congrArg χ this).trans χ.map_zero)

lemma factor (f : A →+ B) (χ : Dual A) (h : f.ker ≤ χ.ker) : ∃ ψ, dual f ψ = χ := by
  have h' : f.rangeRestrict.ker ≤ χ.ker := fun a ha => h (Subtype.ext_iff.mp ha)
  obtain ⟨ψ,hψ⟩ := dual_surjective _ f.range.subtype_injective
    (f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨χ,h'⟩)
  refine ⟨ψ, DFunLike.ext _ _ fun a => (DFunLike.congr_fun hψ (f.rangeRestrict a)).trans ?_⟩
  simp

lemma dual_exact (f : A →+ B) (g : B →+ C) (h : Exact f g) :
    Exact (dual g) (dual f) := by
  intro χ
  constructor
  · intro hx
    refine factor _ _ ?_
    intro b hb
    obtain ⟨a,rfl⟩ := (h b).mp hb
    exact DFunLike.congr_fun hx a
  · rintro ⟨ψ,rfl⟩
    ext a
    simp [(h _).mpr ⟨a,rfl⟩]

private lemma card_exact (f : A →+ B) (g : B →+ C)
    (hf : Injective f) (h : Exact f g) (hg : Surjective g) :
    Nat.card B = Nat.card A * Nat.card C := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
    h.addMonoidHom_ker_eq, ← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv, mul_comm]

variable (A) [Finite A]

private lemma card_dual_cyclic [IsAddCyclic A] : Nat.card (Dual A) = Nat.card A := by
  obtain ⟨x,hx⟩ := IsAddCyclic.exists_generator (α := A)
  let f := fun χ : Dual A => (⟨χ x, mem_torsion.mpr (by
    rw [← map_nsmul, KilledBy.card, map_zero])⟩ : torsion (Nat.card A))
  have hf : Bijective f := by
    have hx' := addOrderOf_eq_card_of_forall_mem_zmultiples hx
    constructor
    · intro χ ψ h
      exact (AddMonoidHom.eq_iff_eq_on_generator hx χ ψ).mpr (Subtype.ext_iff.mp h)
    · rintro ⟨y,hy⟩
      have hy' : addOrderOf y ∣ addOrderOf x :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [hx']; exact mem_torsion.mp hy)
      exact ⟨addMonoidHomOfForallMemZMultiples hx hy',
        Subtype.ext (addMonoidHomOfForallMemZMultiples_apply_gen hx hy')⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), card_torsion]

lemma card_dual : Nat.card (Dual A) = Nat.card A := by
  induction k : Nat.card A using Nat.strong_induction_on generalizing A with
  | h k ih =>
    subst k
    cases subsingleton_or_nontrivial A
    · simp
    obtain ⟨x,hx⟩ := exists_ne (0 : A)
    let U := AddSubgroup.zmultiples x
    have hm : 1 < Nat.card U := by
      rw [AddSubgroup.one_lt_card_iff_ne_bot]
      intro he
      have : x ∈ U := AddSubgroup.mem_zmultiples _
      rw [he] at this
      exact hx this
    let q := QuotientAddGroup.mk' U
    have h : Exact U.subtype q := by
      intro a
      rw [show q a = 0 ↔ a ∈ U from QuotientAddGroup.eq_zero_iff _]
      exact ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩, by rintro ⟨⟨_,ha⟩,rfl⟩; exact ha⟩
    have hu := U.card_eq_card_quotient_mul_card_addSubgroup
    have hlt : Nat.card (A ⧸ U) < Nat.card A :=
      (lt_mul_of_one_lt_right Nat.card_pos hm).trans_eq hu.symm
    rw [card_exact (dual q) _ (dual_injective q (QuotientAddGroup.mk'_surjective _))
      (dual_exact _ _ h) (dual_surjective _ U.subtype_injective),
      card_dual_cyclic U, ih _ hlt _ rfl, ← hu]

instance : Finite (Dual A) :=
  Nat.finite_of_card_ne_zero (by rw [card_dual]; exact Nat.card_pos.ne')

lemma eval_bijective : Bijective (AddMonoidHom.eval : A →+ Dual (Dual A)) := by
  rw [Nat.bijective_iff_injective_and_card, injective_iff_map_eq_zero, card_dual, card_dual]
  exact ⟨fun a ha => eq_zero (fun χ => DFunLike.congr_fun ha χ), rfl⟩

end QModZ

/-- Cyclic of finite order `n`. Uses the canonical ℤ-smul, even for modules. -/
structure CyclicOf (n : ℕ) (A : Type*) [AddCommGroup A] : Prop where
  ne_zero : n ≠ 0
  cyclic : IsAddCyclic A
  card : Nat.card A = n

namespace CyclicOf

variable {n : ℕ} {A B Y : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Y]
    (h : CyclicOf n Y)

include h in
lemma of_equiv (e : Y ≃+ A) : CyclicOf n A :=
  ⟨h.ne_zero, e.isAddCyclic.mp h.cyclic, (Nat.card_congr e.symm.toEquiv).trans h.card⟩

include h

lemma killed : KilledBy n Y := by
  rw [← h.card]; exact KilledBy.card _

lemma finite : Finite Y :=
  Nat.finite_of_card_ne_zero (by rw [h.card]; exact h.ne_zero)

def equiv : Y ≃+ QModZ.torsion n := by
  have := h.cyclic
  haveI := NeZero.mk h.ne_zero
  exact addEquivOfAddCyclicCardEq (h.card.trans (QModZ.card_torsion n).symm)

def embed : Y →+ QModZ := (QModZ.torsion n).subtype.comp h.equiv.toAddMonoidHom

lemma injective_embed : Injective h.embed :=
  Subtype.val_injective.comp h.equiv.injective

lemma toDual_bijective (k : KilledBy n A) :
    Bijective (AddMonoidHom.compHom h.embed : (A →+ Y) →+ QModZ.Dual A) := by
  constructor
  · intro f g e
    ext x
    exact h.injective_embed (DFunLike.congr_fun e x)
  · intro χ
    let ψ := χ.codRestrict (QModZ.torsion n) (fun a => QModZ.mem_torsion.mpr (by
      rw [← map_nsmul, k, map_zero]))
    refine ⟨h.equiv.symm.toAddMonoidHom.comp ψ, ?_⟩
    ext x
    exact congrArg Subtype.val (h.equiv.apply_symm_apply (ψ x))

def dualEquiv (k : KilledBy n A) : (A →+ Y) ≃+ QModZ.Dual A :=
  AddEquiv.ofBijective _ (h.toDual_bijective k)

lemma card_hom [Finite A] (k : KilledBy n A) : Nat.card (A →+ Y) = Nat.card A := by
  rw [Nat.card_congr (h.dualEquiv k).toEquiv, QModZ.card_dual]

lemma factor (k : KilledBy n B) (f : A →+ B) (t : A →+ Y) (hf : f.ker ≤ t.ker) :
    ∃ s : B →+ Y, s.comp f = t := by
  obtain ⟨ψ,e⟩ := QModZ.factor f (h.embed.comp t) (fun x hx =>
    (congrArg h.embed (AddMonoidHom.mem_ker.mp (hf hx))).trans h.embed.map_zero)
  obtain ⟨s,rfl⟩ := (h.toDual_bijective k).2 ψ
  exact ⟨s, DFunLike.ext _ _ fun x => h.injective_embed (DFunLike.congr_fun e x)⟩

lemma extend (k : KilledBy n B) (f : A →+ B) (hf : Injective f) (t : A →+ Y) :
    ∃ s : B →+ Y, s.comp f = t :=
  h.factor k f t (by rw [(AddMonoidHom.ker_eq_bot_iff f).mpr hf]; exact bot_le)

lemma eq_zero (k : KilledBy n A) {x : A} (hx : ∀ t : A →+ Y, t x = 0) : x = 0 := by
  apply QModZ.eq_zero
  intro χ
  obtain ⟨t,rfl⟩ := (h.toDual_bijective k).2 χ
  exact (congrArg h.embed (hx t)).trans h.embed.map_zero

lemma eval_bijective [Finite A] (k : KilledBy n A) :
    Bijective (AddMonoidHom.eval : A →+ ((A →+ Y) →+ Y)) := by
  have k' : KilledBy n (A →+ Y) := fun t => DFunLike.ext _ _ fun x => h.killed (t x)
  have := h.finite
  have : Finite (A →+ Y) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite ((A →+ Y) →+ Y) := Finite.of_injective _ DFunLike.coe_injective
  rw [Nat.bijective_iff_injective_and_card, injective_iff_map_eq_zero,
    h.card_hom k', h.card_hom k]
  exact ⟨fun x hx => h.eq_zero k (fun t => DFunLike.congr_fun hx t), rfl⟩

end CyclicOf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
