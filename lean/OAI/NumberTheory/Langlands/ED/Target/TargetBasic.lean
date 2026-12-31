module

public import OAI.NumberTheory.Langlands.ED.Pencil
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! # Basic operations on target categories -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Target

open scoped Ac
open bip

variable {C C' : Ac} {T : Target C} {T' : Target C'}
variable {X Y Z X' Y' Z' : C}

namespace Effective

theorem scalar_zero (h : T.Effective) (X : C) : T.scalar 0 X = 0 :=
  add_left_cancel ((h.scalar_add 0 0 X).symm.trans (by simp))

/-- Module structure on a morphism group induced by the target structure. -/
@[instance_reducible]
def module (h : T.Effective) (X Y : C) : Module K0 (Mor X Y) where
  smul a f := T.scalar a X ≫ₐ f
  one_smul f := by
    change T.scalar 1 X ≫ₐ f = f
    rw [h.scalar_one, Mor.aid_seq]
  mul_smul a b f := by
    change T.scalar (a*b) X ≫ₐ f = _
    rw [h.scalar_mul, Mor.seq_assoc]
    rfl
  smul_zero a := Mor.seq_zero _ _
  smul_add a f g := Mor.seq_add _ f g
  zero_smul f := by
    change T.scalar 0 X ≫ₐ f = _
    rw [h.scalar_zero, Mor.zero_seq]
  add_smul a b f := by
    change T.scalar (a+b) X ≫ₐ f = _
    rw [h.scalar_add, Mor.add_seq]
    rfl

/-- Transport short exactness along isomorphisms. -/
theorem iso (h : T.Effective)
    {i : Mor X Y} {p : Mor Y Z} {i' : Mor X' Y'} {p' : Mor Y' Z'}
    (s : T.short i p) (x : IsoA X X') (y : IsoA Y Y') (z : IsoA Z Z')
    (hi : i ≫ₐ y.hom = x.hom ≫ₐ i')
    (hp : p ≫ₐ z.hom = y.hom ≫ₐ p') :
    T.short i' p' := by
  obtain ⟨r⟩ := h.realization
  rw [r.short_iff] at s ⊢
  apply s.of_iso (r.j.iso x) (r.j.iso y) (r.j.iso z)
  · simpa using congrArg r.j.map hi
  · simpa using congrArg r.j.map hp

/-- Change of basis in a pencil. -/
theorem iso_bip (h : T.Effective)
    {i j : Mor X Y} {p q : Mor Y Z} {i' j' : Mor X' Y'} {p' q' : Mor Y' Z'}
    (s : T.short (lift i j) (desc p q))
    (x : IsoA X X') (y : IsoA Y Y') (z : IsoA Z Z')
    (hi : i ≫ₐ y.hom = x.hom ≫ₐ i')
    (hj : j ≫ₐ y.hom = x.hom ≫ₐ j')
    (hp : p ≫ₐ z.hom = y.hom ≫ₐ p')
    (hq : q ≫ₐ z.hom = y.hom ≫ₐ q') :
    T.short (lift i' j') (desc p' q') := by
  apply h.iso s x (bip.iso y y) z
  · apply bip.ext_in <;> simp [bip.iso, hi, hj]
  · apply bip.ext_out <;> simp [bip.iso, hp, hq]

/-- Binary sum sequence. -/
theorem short_inl (h : T.Effective) (X Y : C) :
    T.short (inl : Mor X (bip X Y)) snd := by
  obtain ⟨r⟩ := h.realization
  rw [r.short_iff]
  apply (bip.short_inl (r.j X) (r.j Y)).of_iso
    (.refl _) (r.j.bipIso X Y).symm (.refl _) <;> simp

end Effective

/-- Apply an exact functor to a pencil. -/
theorem Preserves.bip {F : AF C C'} (hf : T.Preserves T' F) (h : T'.Effective)
    {i j : Mor X Y} {p q : Mor Y Z}
    (s : T.short (lift i j) (desc p q)) :
    T'.short (lift (F.map i) (F.map j)) (desc (F.map p) (F.map q)) := by
  apply h.iso (hf.exact s) (.refl _) (F.bipIso Y Y) (.refl _)
  · simp [F.bipIso_lift]
  · rw [← F.bipIso_desc]; simp

end OAI.NumberTheory.Langlands.ED.Target
