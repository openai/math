module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Wire.Products

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard
open scoped Alphabet
open Hom

abbrev kernelW (A B : DigitWindows.PairedData) (f : A.W →+ B.W) := DigitWindows.PairedData.ofW f.ker
abbrev cokernelW (A B : DigitWindows.PairedData) (f : A.W →+ B.W) := DigitWindows.PairedData.ofW (B.W ⧸ f.range)
abbrev imageW (A B : DigitWindows.PairedData) (f : A.W →+ B.W) := DigitWindows.PairedData.ofW f.range

abbrev coutW (A B : DigitWindows.PairedData) (f : A.W →+ B.W) := QuotientAddGroup.mk' f.range

open Classical in
def invW (A B : DigitWindows.PairedData) (f : A.W →+ B.W) : B.W →+ A.W :=
  if h : Function.Bijective f then (AddEquiv.ofBijective f h).symm.toAddMonoidHom else 0

namespace Hom
variable [M : World] {A B : Wire} (f : Hom A B)

@[implicit_reducible] def kernel : Wire := ☆(kernelW A B f)
@[implicit_reducible] def cokernel : Wire := ☆(cokernelW A B f)
@[implicit_reducible] def image : Wire := ☆(imageW A B f)
@[implicit_reducible] def kin : Hom f.kernel A := ☆(f.ker.subtype)
@[implicit_reducible] def cout : Hom B f.cokernel := ☆(coutW A B f)
@[implicit_reducible] def cover : Hom A f.image := ☆(f.rangeRestrict)
@[implicit_reducible] def embed : Hom f.image B := ☆(f.range.subtype)

@[implicit_reducible] def inv : Hom B A := ☆(invW A B f)

end Hom

class ExactWireKit (M : World) : Prop extends PortKit M where
  cost_nonneg (A : Wire) : 0 ≤ A.cost
  balance {A B C : Wire} {f : Hom A B} {g : Hom B C} : f.SES g → A.cost + C.cost = B.cost
  factorization {A B : Wire} (f : Hom A B) : f.embed.comp f.cover = f
  kernel_seq {A B : Wire} (f : Hom A B) : SES f.kin f.cover
  cokernel_seq {A B : Wire} (f : Hom A B) : SES f.embed f.cout
  lift {A B C : Wire} {i : Hom B C} (f : Hom A C) :
    i.Inj → (∀ x, ∃ y, i y = f x) → ∃ g : Hom A B, i.comp g = f
  descend {A B C : Wire} {p : Hom A B} (f : Hom A C) :
    p.Surj → (∀ x, p x = 0 → f x = 0) → ∃ g : Hom B C, g.comp p = f
  inv_eq {A B : Wire} {f : Hom A B} : f.Bij → f.inv.comp f = Hom.id A

theorem ExactWireKit.event : ∀ᵂ M, ExactWireKit M := by
  eventually M =>
  refine' { toPortKit := ‡PortKit.event, .. }
  · transfer; exact fun _ => width_nonneg _
  · transfer
    intro A B C f g h
    obtain ⟨e,_⟩ := exists_goodChart_of_exact f g h.1 h.2.2 h.2.1
    rw [width_congr e,width_prod,add_comm]
  · transfer
    intro A B f
    rfl
  · transfer
    intro A B f
    refine ⟨Subtype.val_injective, fun x => ⟨fun p => ?_,?_⟩,f.rangeRestrict_surjective⟩
    · exact ⟨⟨x, congrArg Subtype.val p⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext y.property
  · transfer
    intro A B f
    refine ⟨Subtype.val_injective, fun x => ⟨fun p => ?_,?_⟩,QuotientAddGroup.mk'_surjective _⟩
    · exact ⟨⟨x,(QuotientAddGroup.eq_zero_iff x).mp p⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact (QuotientAddGroup.eq_zero_iff _).mpr y.property
  · transfer
    intro A B C i f h p
    choose g hg using p
    exact ⟨{ toFun := g
             map_zero' := h (by rw [hg,_root_.map_zero,_root_.map_zero])
             map_add' := fun x y => h (by simp [hg]) },AddMonoidHom.ext hg⟩
  · transfer
    intro A B C p f h k
    exact ⟨p.liftOfSurjective h ⟨f,fun _ hx => k _ hx⟩,
      AddMonoidHom.ext fun x => AddMonoidHom.liftOfRightInverse_comp_apply p _ (Function.rightInverse_surjInv h) _ x⟩
  · transfer
    intro A B f h
    rw [invW,dite_eq_left (show Function.Bijective f from h)]
    exact AddMonoidHom.ext fun x => (AddEquiv.ofBijective f h).symm_apply_apply x

namespace Hom

variable [M : World] {A B C : Wire}

export ExactWireKit (factorization kernel_seq cokernel_seq lift descend)

section
variable [WireKit M]

theorem Inj.cancel {i : Hom B C} (h : i.Inj) {f g : Hom A B} (e : i.comp f = i.comp g) :
    f = g := by
  ext x
  exact h (by rw [← comp_apply,← comp_apply,e])

theorem Surj.cancel {p : Hom A B} (h : p.Surj) {f g : Hom B C} (e : f.comp p = g.comp p) :
    f = g := by
  ext x
  obtain ⟨y,rfl⟩ := h x
  rw [← comp_apply,← comp_apply,e]

end
variable [ExactWireKit M]

theorem Bij.inv_comp {f : Hom A B} (h : f.Bij) : f.inv.comp f = id A :=
  ExactWireKit.inv_eq h

theorem Bij.comp_inv {f : Hom A B} (h : f.Bij) : f.comp f.inv = id B :=
  h.surj.cancel (by rw [comp_assoc,h.inv_comp,comp_id,id_comp])

theorem Bij.inv {f : Hom A B} (h : f.Bij) : f.inv.Bij :=
  bij_of_inverse h.comp_inv h.inv_comp

variable (f : Hom A B)

theorem kin_inj : f.kin.Inj := (kernel_seq f).inj
theorem cover_surj : f.cover.Surj := (kernel_seq f).surj
theorem embed_inj : f.embed.Inj := (cokernel_seq f).inj
theorem cout_surj : f.cout.Surj := (cokernel_seq f).surj

@[simp] theorem embed_cover_apply (x) : f.embed (f.cover x) = f x := by
  rw [← comp_apply,factorization]

theorem exact_kernel : Exact f.kin f := by
  intro x
  rw [← embed_cover_apply,← map_zero f.embed]
  exact (Function.Injective.eq_iff f.embed_inj).trans ((kernel_seq f).exact x)

theorem exact_cokernel : Exact f f.cout := by
  intro x
  rw [(cokernel_seq f).exact x]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := f.cover_surj y
    exact ⟨_,(embed_cover_apply f z).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,embed_cover_apply f z⟩

theorem Surj.ses {f : Hom A B} (h : f.Surj) : SES f.kin f :=
  ⟨f.kin_inj,f.exact_kernel,h⟩

theorem Inj.ses {f : Hom A B} (h : f.Inj) : SES f f.cout :=
  ⟨h,f.exact_cokernel,f.cout_surj⟩

end Hom

end OAI.AlgebraicGeometry.ZilberPink.Grid
