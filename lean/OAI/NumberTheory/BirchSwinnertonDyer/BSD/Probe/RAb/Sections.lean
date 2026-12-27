module
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject
public import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Section calculus

Exactness, kernel, cokernel, and limits on sections.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.Probe.RAb

universe u v w
variable {P : Probe.{u}} {X Y Z : P.RAb} {U : P.C}


theorem exact_iff_part (S : ShortComplex P.RAb) :
    S.Exact ↔ Part.image ⊤ S.f = Part.preimage ⊥ S.g := by
  rw [S.exact_iff_image_eq_kernel, ← Subobject.part_injective.eq_iff,
    Subobject.part_image, Subobject.part_kernel]

theorem exact_iff (S : ShortComplex P.RAb) :
    S.Exact ↔ ∀ ⦃U⦄ (y : S.X₂ U), S.g y = 0 →
      Loc (fun a => ∃ x, S.f x = S.X₂.res a y) := by
  rw [S.exact_iff_image_eq_kernel]
  have h := image_le_kernel S.f S.g S.zero
  rw [le_antisymm_iff, and_iff_right h, ← Subobject.part_le_iff, Subobject.part_image, Subobject.part_kernel]
  simp [Part.le_iff, Part.image_apply]

theorem exact_eq_zero_iff {S : ShortComplex P.RAb} (h : S.Exact) (y : S.X₂ U) :
    S.g y = 0 ↔ Loc (fun a => ∃ x, S.f x = S.X₂.res a y) := by
  change Part.preimage ⊥ S.g y ↔ _
  rw [← (exact_iff_part S).mp h]
  simp [Part.image_apply]

theorem exact_mono_eq_zero_iff {S : ShortComplex P.RAb} (h : S.Exact) [Mono S.f] (y : S.X₂ U) :
    S.g y = 0 ↔ ∃ x, S.f x = y := by
  change Part.preimage ⊥ S.g y ↔ _
  rw [← (exact_iff_part S).mp h]
  simp [Part.image_apply_of_mono]

theorem kernel_apply (f : X ⟶ Y) (x : X U) :
    f x = 0 ↔ ∃ y, kernel.ι f y = x :=
  exact_mono_eq_zero_iff (ShortComplex.exact_kernel f) x


theorem cokernel_apply (f : X ⟶ Y) (y : Y U) :
    cokernel.π f y = 0 ↔ Loc (fun a => ∃ x, f x = Y.res a y) :=
  exact_eq_zero_iff (ShortComplex.exact_cokernel f) y

@[simp] theorem proj_eq_zero (S : Subobject X) (x : X U) : S.proj x = 0 ↔ S.part x :=
  (exact_mono_eq_zero_iff (ShortComplex.exact_cokernel S.arrow) x).trans (S.part_apply x).symm

section Pullback

variable {W : P.RAb} {i : X ⟶ Y} {j : X ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}

theorem pullback_exists (h : IsPullback i j f g) (y : Y U) (z : Z U) (e : f y = g z) :
    ∃ x, i x = y ∧ j x = z :=
  Types.exists_of_isPullback (h.map (eval U ⋙ forget _)) y z e

theorem pullback_ext (h : IsPullback i j f g) {x x' : X U}
    (e : i x = i x') (e' : j x = j x') : x = x' :=
  Types.ext_of_isPullback (h.map (eval U ⋙ forget _)) e e'

end Pullback

section Limit

variable {Q : Probe.{u}} [UnivLE.{w,u}] [UnivLE.{v,u}] {J : Type v} [Category.{w} J] {F : J ⥤ Q.RAb}
  {c : Cone F} {V : Q.C}

theorem existsUnique_isLimit (h : IsLimit c)
    (x : ∀ j, F.obj j V)
    (hx : ∀ ⦃j j'⦄ (a : j ⟶ j'), F.map a (x j) = x j') :
    ∃! y : c.pt V, ∀ j, c.π.app j y = x j := by
  have : PreservesLimitsOfSize.{w,v} (forget AddCommGrpCat.{u}) :=
    preservesLimitsOfSize_of_univLE.{u,u,w,v} _
  exact (Types.isLimit_iff _).mp ⟨isLimitOfPreserves (eval V ⋙ forget _) h⟩ x
    (by apply hx)

theorem ext_isLimit (h : IsLimit c) {x y : c.pt V}
    (e : ∀ j, c.π.app j x = c.π.app j y) : x = y :=
  (existsUnique_isLimit h (fun j => c.π.app j y) (fun _ _ a => congr_apply (c.w a) y)).unique
    e (fun _ => rfl)

theorem limit_exists (x : ∀ j, F.obj j V)
    (hx : ∀ ⦃j j'⦄ (a : j ⟶ j'), F.map a (x j) = x j') :
    ∃ y : limit F V, ∀ j, limit.π F j y = x j :=
  (existsUnique_isLimit (limit.isLimit F) x hx).exists

theorem limit_ext {x y : limit F V}
    (e : ∀ j, limit.π F j x = limit.π F j y) : x = y :=
  ext_isLimit (limit.isLimit F) e

end Limit
end BSD.Probe.RAb

end OAI.NumberTheory.BirchSwinnertonDyer
