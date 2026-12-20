module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.FRep
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

open Function

lemma Kill.of_surjective {n : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ha : Kill n A) {f : A →+ B} (h : Surjective f) :
    Kill n B := by
  rintro x
  obtain ⟨y,rfl⟩ := h x
  rw [← map_nsmul, ha, map_zero]

lemma Kill.of_injective {n : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hb : Kill n B) {f : A →+ B} (h : Injective f) :
    Kill n A := fun x => h <| by rw [map_nsmul, hb, map_zero]

namespace FRep

variable {G : Type} [Group G] {A B C : FRep G}

structure SES (f : A.Hom B) (g : B.Hom C) : Prop where
  inj : Injective f.hom
  exact : Exact f.hom g.hom
  surj : Surjective g.hom

/-- Rank-one trivial representation over Z/n. -/
abbrev triv (G : Type) [Group G] (n : ℕ) [NeZero n] : FRep G where
  V := ZMod n
  act _ := .id _
  one _ := rfl
  mul _ _ _ := rfl

variable (S : AddSubgroup A)

abbrev Stable := ∀ g, Set.MapsTo (A.act g) S S

lemma stable_le_comap (h : Stable S) (g : G) : S ≤ S.comap (A.act g) := h g

abbrev quotient (h : Stable S) : FRep G where
  V := A ⧸ S
  act g := QuotientAddGroup.map S S (A.act g) (stable_le_comap S h g)

  one x := by
    induction x using QuotientAddGroup.induction_on
    rw [QuotientAddGroup.map_mk, one]
  mul g k x := by
    induction x using QuotientAddGroup.induction_on
    simp only [QuotientAddGroup.map_mk, mul]

def quotientπ (h : Stable S) : A.Hom (quotient S h) :=
  .mk (QuotientAddGroup.mk' S) (fun _ _ => rfl)

namespace Hom

variable (f : A.Hom B)

lemma stable_range : Stable f.hom.range := by
  rintro g y ⟨x,rfl⟩
  exact ⟨_,f.comm g x⟩

lemma exists_ses_right (hf : Injective f.hom) :
    ∃ (C : FRep G) (g : B.Hom C), SES f g :=
  ⟨_, quotientπ _ f.stable_range,
    ⟨hf, fun _ => QuotientAddGroup.eq_zero_iff _, QuotientAddGroup.mk'_surjective _⟩⟩

lemma exists_ses_left (hf : Surjective f.hom) :
    ∃ (C : FRep G) (g : C.Hom A), SES g f := by
  have st : Stable f.hom.ker :=
    fun g x hx => by
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker] at hx ⊢
      rw [f.comm, hx, map_zero]
  exact ⟨_, subι _ st, ⟨Subtype.val_injective,
    fun _ => ⟨fun h => ⟨⟨_,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩,hf⟩⟩


lemma factor :
    ∃ (C : FRep G) (p : A.Hom C) (i : C.Hom B),
      f = i.comp p ∧ Surjective p.hom ∧ Injective i.hom :=
  ⟨B.sub _ f.stable_range, .mk f.hom.rangeRestrict (fun g x => Subtype.ext (f.comm g x)),
    subι _ f.stable_range, rfl, f.hom.rangeRestrict_surjective, Subtype.val_injective⟩

end Hom

lemma SES.card_lt {f : A.Hom B} {g : B.Hom C} (h : SES f g) [Nontrivial A] :
    Nat.card C < Nat.card B := by
  by_contra! le
  have inj := (h.surj.bijective_of_nat_card_le le).1
  obtain ⟨x,hx⟩ := exists_ne (0 : A)
  apply hx
  apply h.inj
  apply inj
  rw [map_zero, map_zero]
  exact (h.exact _).mpr ⟨x,rfl⟩

end FRep

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
