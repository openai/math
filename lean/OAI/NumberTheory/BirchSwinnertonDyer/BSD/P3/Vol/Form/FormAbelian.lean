module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Preadditive.LeftExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.FormAbelian

/-!
# Abelian category of integral forms

The category of integral forms is abelian; the component functors
are exact and jointly reflect exactness.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable [P.Saturated]

namespace Form

theorem closure :
    (formProp P).ContainsZero ∧
    (formProp P).IsClosedUnderFiniteProducts ∧
    (formProp P).IsClosedUnderKernels ∧
    (formProp P).IsClosedUnderCokernels ∧
    (formProp P).IsClosedUnderIsomorphisms := by
  exact Impl.form_closure

instance : (formProp P).ContainsZero := closure.1
instance : (formProp P).IsClosedUnderFiniteProducts := closure.2.1
instance : (formProp P).IsClosedUnderKernels := closure.2.2.1
instance : (formProp P).IsClosedUnderCokernels := closure.2.2.2.1
instance : (formProp P).IsClosedUnderIsomorphisms := closure.2.2.2.2

instance : Abelian (Form P) := inferInstance

instance : HasFiniteBiproducts (Form P) := Abelian.hasFiniteBiproducts

instance : PreservesFiniteLimits (formProp P).ι :=
  have := (formProp P).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (formProp P).ι :=
  have := (formProp P).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

variable {L M : Form P}

instance : PreservesFiniteLimits (srcFunctor P) := by
  unfold srcFunctor; exact comp_preservesFiniteLimits _ _
instance : PreservesFiniteColimits (srcFunctor P) := by
  unfold srcFunctor; exact comp_preservesFiniteColimits _ _

instance (f : L ⟶ M) [Mono f] : Mono (srcMap f) :=
  inferInstanceAs (Mono ((srcFunctor P).map f))
instance (f : L ⟶ M) [Epi f] : Epi (srcMap f) :=
  inferInstanceAs (Epi ((srcFunctor P).map f))

instance : PreservesFiniteLimits (tgtFunctor P) := by
  unfold tgtFunctor; exact comp_preservesFiniteLimits _ _
instance : PreservesFiniteColimits (tgtFunctor P) := by
  unfold tgtFunctor; exact comp_preservesFiniteColimits _ _

instance (f : L ⟶ M) [Mono f] : Mono (tgtMap f) :=
  inferInstanceAs (Mono ((tgtFunctor P).map f))
instance (f : L ⟶ M) [Epi f] : Epi (tgtMap f) :=
  inferInstanceAs (Epi ((tgtFunctor P).map f))

omit [P.Saturated] in
theorem isZero_joint_iff (L : Form P) : IsZero L ↔ IsZero L.src ∧ IsZero L.tgt := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun e => ⟨congrArg srcMap e, congrArg tgtMap e⟩, fun e => hom_ext e.1 e.2⟩

/-- If the discrete component vanishes, the target is compact,
hence (being a finite Banach object) zero. -/
theorem isZero_tgt (h : IsZero L.src) : IsZero L.tgt := by
  exact Impl.form_isZero_tgt h

theorem isZero_iff (L : Form P) : IsZero L ↔ IsZero L.src := by
  rw [isZero_joint_iff]
  exact ⟨And.left, fun h => ⟨h, isZero_tgt h⟩⟩

theorem exact_iff (S : ShortComplex (Form P)) :
    S.Exact ↔ (S.map (srcFunctor P)).Exact := by
  refine ⟨fun h => h.map _, ?_⟩
  simp only [ShortComplex.exact_iff_isZero_homology]
  rw [isZero_iff S.homology]
  exact fun hs => hs.of_iso (S.mapHomologyIso (srcFunctor P)).symm

theorem mono_iff (f : L ⟶ M) : Mono f ↔ Mono (srcMap f) := by
  let S := ShortComplex.mk (0 : L ⟶ L) f (zero_comp ..)
  exact (S.exact_iff_mono rfl).symm.trans ((exact_iff S).trans
    ((S.map (srcFunctor P)).exact_iff_mono rfl))

theorem epi_iff (f : L ⟶ M) : Epi f ↔ Epi (srcMap f) := by
  let S := ShortComplex.mk f (0 : M ⟶ M) (comp_zero ..)
  exact (S.exact_iff_epi rfl).symm.trans ((exact_iff S).trans
    ((S.map (srcFunctor P)).exact_iff_epi rfl))

theorem shortExact_iff (S : ShortComplex (Form P)) :
    S.ShortExact ↔ (S.map (srcFunctor P)).ShortExact := by
  refine ⟨fun h => h.map_of_exact _, fun hs => ?_⟩
  exact
    { exact := (exact_iff S).mpr hs.exact
      mono_f := (mono_iff _).mpr hs.mono_f
      epi_g := (epi_iff _).mpr hs.epi_g }

theorem eq_zero_of_srcMap_eq_zero {f : L ⟶ M} (h : srcMap f = 0) : f = 0 := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition _)
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel _)
  have : Epi (kernel.ι f) := (epi_iff _).mpr
    (((S.map (srcFunctor P)).exact_iff_epi h).mp ((exact_iff S).mp hS))
  exact (cancel_epi (kernel.ι f)).mp (by simp)

theorem srcMap_injective : Function.Injective (srcMap (L := L) (M := M)) := by
  intro f g h
  apply sub_eq_zero.mp
  apply eq_zero_of_srcMap_eq_zero
  rw [srcMap_sub, h, sub_self]

instance : (srcFunctor P).Faithful where
  map_injective h := srcMap_injective h

instance : (srcFunctor P).ReflectsIsomorphisms where
  reflects f hf := by
    change IsIso (srcMap f) at hf
    have := (mono_iff f).mpr inferInstance
    have := (epi_iff f).mpr inferInstance
    exact isIso_of_mono_of_epi f

theorem isIso_srcMap_iff (f : L ⟶ M) : IsIso (srcMap f) ↔ IsIso f :=
  isIso_iff_of_reflects_iso f (srcFunctor P)

section Lift
variable {D : Type*} [Category* D] {F G : D ⥤ P.RAb}
variable (f : F ⟶ G) (hf : ∀ X, IsForm (f.app X))

instance [hF : PreservesFiniteLimits F] : PreservesFiniteLimits (lift f hf) :=
  have : PreservesFiniteLimits (lift f hf ⋙ srcFunctor P) := hF
  preservesFiniteLimits_of_reflects_of_preserves _ (srcFunctor P)

instance [hF : PreservesFiniteColimits F] : PreservesFiniteColimits (lift f hf) :=
  have : PreservesFiniteColimits (lift f hf ⋙ srcFunctor P) := hF
  preservesFiniteColimits_of_reflects_of_preserves _ (srcFunctor P)

end Lift
end Form
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
