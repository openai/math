module

public import OAI.NumberTheory.Langlands.ScalarRestrict
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Restriction of scalars: basic properties

Functoriality, exactness, dimension, operations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable (k : Type) {l : Type} {G : Type*} [Field k] [Field l] [Algebra k l]
  [FiniteDimensional k l] [Group G] (X Y : FRep l G)

/-- Tautological additive equivalence. -/
def restrictScalarsEquiv : X.restrictScalars k ≃+ X :=
  ResScalar.addEquiv k l X

theorem restrictScalarsEquiv_smul (a : k) (x : X.restrictScalars k) :
    X.restrictScalarsEquiv k (a • x) = algebraMap k l a • X.restrictScalarsEquiv k x := rfl

theorem restrictScalarsEquiv_ρ (g : G) (x : X.restrictScalars k) :
    X.restrictScalarsEquiv k ((X.restrictScalars k).ρ g x) =
    X.ρ g (X.restrictScalarsEquiv k x) := rfl

@[simp] theorem dim_restrictScalars :
    (X.restrictScalars k).dim = Module.finrank k l * X.dim :=
  letI := ResScalar.moduleOrig k l X
  (Module.finrank_mul_finrank k l (ResScalar k l X)).symm

theorem ker_restrictScalars : (X.restrictScalars k).ρ.ker = X.ρ.ker := by
  ext
  simp only [MonoidHom.mem_ker, DFunLike.ext_iff]
  rfl

section Morphisms

variable {X Y} {Z : FRep l G}

/-- Restrict an intertwiner. -/
def Hom.restrictScalars (f : X.Hom Y) : (X.restrictScalars k).Hom (Y.restrictScalars k) :=
  ⟨{ toFun := f
     map_add' := map_add f
     map_smul' := fun a => map_smul f (algebraMap k l a) },
    fun g => LinearMap.ext (fun x => show f (X.ρ g x) = Y.ρ g (f x) from
      DFunLike.congr_fun (f.isIntertwining' g) x)⟩

theorem Hom.restrictScalarsEquiv_restrictScalars (f : X.Hom Y) (x : X.restrictScalars k) :
    Y.restrictScalarsEquiv k (f.restrictScalars k x) = f (X.restrictScalarsEquiv k x) := rfl

/-- Restrict an isomorphism. -/
def Equiv.restrictScalars (e : X.Equiv Y) :
    (X.restrictScalars k).Equiv (Y.restrictScalars k) :=
  .mk { (Hom.restrictScalars k e.toIntertwiningMap).toLinearMap with
        invFun := e.symm
        left_inv := fun _ => e.symm_apply_apply _
        right_inv := fun _ => e.apply_symm_apply _ }
    (Hom.restrictScalars k e.toIntertwiningMap).isIntertwining'

theorem Equiv.restrictScalarsEquiv_restrictScalars (e : X.Equiv Y) (x : X.restrictScalars k) :
    Y.restrictScalarsEquiv k (e.restrictScalars k x) = e (X.restrictScalarsEquiv k x) := rfl

theorem Iso.restrictScalars :
    X.Iso Y → (X.restrictScalars k).Iso (Y.restrictScalars k)
  | ⟨e⟩ => ⟨e.restrictScalars k⟩

theorem ShortExact.restrictScalars {i : X.Hom Y} {p : Y.Hom Z} (h : ShortExact i p) :
    ShortExact (i.restrictScalars k) (p.restrictScalars k) :=
  ⟨h.injective, h.surjective, h.exact⟩

theorem SES.restrictScalars :
    X.SES Y Z → (X.restrictScalars k).SES (Y.restrictScalars k) (Z.restrictScalars k)
  | ⟨_, _, h⟩ => ⟨_, _, h.restrictScalars k⟩

theorem Embeds.restrictScalars :
    X.Embeds Y → (X.restrictScalars k).Embeds (Y.restrictScalars k)
  | ⟨f, h⟩ => ⟨f.restrictScalars k, h⟩

theorem IsSubquotient.restrictScalars (h : X.IsSubquotient Y) :
    (X.restrictScalars k).IsSubquotient (Y.restrictScalars k) :=
  h.map_of_exact (FRep.restrictScalars k) (SES.restrictScalars k)

end Morphisms

theorem restrictScalars_comp {H : Type*} [Group H] (f : H →* G) :
    (X.comp f).restrictScalars k = (X.restrictScalars k).comp f := rfl

theorem restrictScalars_zero :
    (0 : FRep l G).restrictScalars k = 0 := rfl

theorem restrictScalars_prod :
    (X.prod Y).restrictScalars k = (X.restrictScalars k).prod (Y.restrictScalars k) := rfl

theorem restrictScalars_pi {ι : Type} [Finite ι] (X : ι → FRep l G) :
    (pi X).restrictScalars k = pi (fun i => (X i).restrictScalars k) := rfl

theorem restrictScalars_twist (χ : G →* k) :
    (X.twist ((algebraMap k l).toMonoidHom.comp χ)).restrictScalars k =
    (X.restrictScalars k).twist χ := rfl

theorem restrictScalars_self : X.restrictScalars l = X := rfl

variable (l) in
theorem restrictScalars_restrictScalars {m : Type} [Field m] [Algebra l m] [Algebra k m]
    [IsScalarTower k l m] [FiniteDimensional l m] [FiniteDimensional k m] (X : FRep m G) :
    ((X.restrictScalars l).restrictScalars k).Iso (X.restrictScalars k) :=
  ⟨.mk { toFun := id
         invFun := id
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         map_add' := fun _ _ => rfl
         map_smul' := fun a x =>
           congrArg (fun c : m => c • (show X from x))
             (IsScalarTower.algebraMap_apply k l m a).symm }
    (fun _ => rfl)⟩

end OAI.NumberTheory.Langlands.FRep
