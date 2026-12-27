module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Products and colimits in adic constructions

Reduction is left adjoint. A cone whose reduction modulo every power is
limiting becomes limiting after completion. In particular for products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic

open CategoryTheory Limits Category Preadditive

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Red

variable (n : ℕ) (A B : C)

def kernelEquiv : (Red n A ⟶ B) ≃ (A ⟶ kernel (n • 𝟙 B)) where
  toFun f := kernel.lift _ (mk n A ≫ f) (by
    rw [comp_nsmul, comp_id, ← nsmul_comp,nsmul_mk,zero_comp])
  invFun g := desc n (g ≫ kernel.ι _) (by
    rw [← comp_nsmul]
    have h := kernel.condition (n • 𝟙 B)
    rw [comp_nsmul,comp_id] at h
    rw [h,comp_zero])
  left_inv f := by rw [← cancel_epi (mk n A), mk_desc, kernel.lift_ι]
  right_inv g := by rw [← cancel_mono (kernel.ι _), kernel.lift_ι, mk_desc]

@[reassoc] theorem kernelEquiv_ι (f : Red n A ⟶ B) :
    kernelEquiv n A B f ≫ kernel.ι _ = mk n A ≫ f :=
  kernel.lift_ι ..

theorem kernelEquiv_natural (X Y Z : C) (f : X ⟶ Y) (g : Red n Y ⟶ Z) :
    kernelEquiv n X Z (map n f ≫ g) = f ≫ kernelEquiv n Y Z g := by
  rw [← cancel_mono (kernel.ι _), kernelEquiv_ι,mk_map_assoc,assoc,kernelEquiv_ι]

instance : (functor (C := C) n).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight (F := functor n)
    (kernelEquiv n) (kernelEquiv_natural n)).isLeftAdjoint

end Red

variable [HasLimitsOfShape ℕᵒᵖ C]

namespace Hat

variable {p : ℕ} {J : Type*} [Category* J] {F : J ⥤ C} {s : Cone F}

def redCone (t : Cone (F ⋙ functor p)) (n : ℕ) :
    Cone (F ⋙ Red.functor (p ^ n)) where
  pt := t.pt
  π :=
    { app := fun j ↦ t.π.app j ≫ π p _ n
      naturality := by
        intro i j f
        rw [assoc]
        change 𝟙 _ ≫ _ = _ ≫ _ ≫ Red.map _ (F.map f)
        erw [id_comp, ← map_π, ← assoc]
        exact (congrArg (· ≫ π p (F.obj j) n) (t.w f)).symm }

variable (h : ∀ n : ℕ, IsLimit ((Red.functor (p ^ n)).mapCone s))

def redLift (t : Cone (F ⋙ functor p)) (n : ℕ) : t.pt ⟶ Red (p ^ n) s.pt :=
  (h n).lift (redCone t n)

@[reassoc] theorem redLift_map (t : Cone (F ⋙ functor p)) (n : ℕ) (j : J) :
    redLift h t n ≫ Red.map _ (s.π.app j) = t.π.app j ≫ π p _ n :=
  (h n).fac (redCone t n) j

theorem redLift_restrict (t : Cone (F ⋙ functor p)) {m n : ℕ} (e : m ≤ n) :
    redLift h t n ≫ Red.restrict (pow_dvd_pow p e) _ = redLift h t m := by
  refine (h m).hom_ext fun j ↦ ?_
  change _ ≫ Red.map _ (s.π.app j) = _ ≫ Red.map _ (s.π.app j)
  erw [assoc, ← Red.map_restrict, redLift_map_assoc, redLift_map, π_restrict (h := e)]

/-- A cone that becomes limiting after reduction modulo every power
also becomes limiting after completion. -/
def isLimitOfRed : IsLimit ((functor p).mapCone s) where
  lift t := Hat.lift (redLift h t) (redLift_restrict h t)
  fac t j := by
    refine hom_ext (p := p) fun n ↦ ?_
    change (_ ≫ map p (s.π.app j)) ≫ _ = _
    erw [assoc, map_π, Hat.lift_π_assoc, redLift_map]
  uniq t u e := by
    refine hom_ext (p := p) fun n ↦ ?_
    erw [Hat.lift_π]
    refine (h n).hom_ext fun j ↦ ?_
    change _ ≫ Red.map _ (s.π.app j) = _ ≫ Red.map _ (s.π.app j)
    erw [assoc,← map_π,← assoc,redLift_map]
    exact congrArg (· ≫ π p (F.obj j) n) (e j)

theorem pi_lift_iso {I : Type*} [HasProductsOfShape I C]
    {X : I → C} {Y : C} (a : ∀ i, Y ⟶ X i)
    (hx : ∀ n : ℕ, IsIso (Pi.lift (fun i ↦ Red.map (p ^ n) (a i)))) :
    IsIso (Pi.lift (fun i ↦ map p (a i))) := by
  refine (Fan.nonempty_isLimit_iff_isIso_piLift
    (Fan.mk _ (fun i ↦ map p (a i)))).mp ⟨?_⟩
  refine isLimitMapConeFanMkEquiv (functor p) X a (isLimitOfRed (fun n ↦ ?_))
  exact (isLimitMapConeFanMkEquiv (Red.functor (p ^ n)) X a).symm
    ((Fan.nonempty_isLimit_iff_isIso_piLift
      (Fan.mk _ (fun i ↦ Red.map (p ^ n) (a i)))).mpr (hx n)).some

end Hat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic
