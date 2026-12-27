module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quasi
public import OAI.NumberTheory.BirchSwinnertonDyer.LC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Pi


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


abbrev LCat (P : Probe.{u}) := (LC (P := P)).FullSubcategory

private theorem finiteLimits (C : Type*) [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasKernels C] : HasFiniteLimits C :=
  have : HasEqualizers C := Preadditive.hasEqualizers_of_hasKernels
  hasFiniteLimits_of_hasEqualizers_and_finite_products

private theorem finiteColimits (C : Type*) [Category* C] [Preadditive C]
    [HasFiniteBiproducts C] [HasCokernels C] : HasFiniteColimits C :=
  have : HasCoequalizers C := Preadditive.hasCoequalizers_of_hasCokernels
  hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts

private theorem exact_closed {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}
    (w : f ≫ g = 0) (B : Gauge Y)
    (h : kernelSubobject g = B.closure (imageSubobject f)) :
    ExactPair f g ↔ B.IsClosed (imageSubobject f) := by
  constructor
  · intro e
    rw [image_exact e,h]
    exact B.isClosed_closure _
  · intro c
    exact ⟨w,(ShortComplex.exact_iff_image_eq_kernel _).mpr (h.trans c.closure_eq).symm⟩

namespace LCat

instance : (LC (P := P)).IsClosedUnderFiniteProducts := .mk'

instance : HasFiniteBiproducts (LCat P) := .of_hasFiniteProducts

instance : HasBinaryBiproducts (LCat P) := .of_hasBinaryProducts
variable [P.Saturated] {X Y Z : LCat P}

instance : HasFiniteLimits (LCat P) := finiteLimits _

instance : PreservesFiniteLimits (LC (P := P)).ι :=
  have := (LC (P := P)).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

omit [P.Saturated] in
def range (f : X ⟶ Y) : Subobject Y.obj :=
  Y.property.gauge.closure (imageSubobject f.hom)

theorem closed_range (f : X ⟶ Y) : LCClosed (range f) :=
  (Y.property.isLC.isClosed_iff _).mp (Y.property.gauge.isClosed_closure _)

def coker (f : X ⟶ Y) : LCat P :=
  ⟨(range f).quot, closed_range f⟩

def π (f : X ⟶ Y) : Y ⟶ coker f :=
  ObjectProperty.homMk (range f).proj

instance (f : X ⟶ Y) : Epi (π f).hom :=
  inferInstanceAs (Epi (range f).proj)

instance (f : X ⟶ Y) : Epi (π f) :=
  LC.ι.epi_of_epi_map (inferInstanceAs (Epi (π f).hom))

theorem comp_π (f : X ⟶ Y) : f ≫ π f = 0 := by
  apply ObjectProperty.hom_ext
  change f.hom ≫ (range f).proj = 0
  have le : imageSubobject f.hom ≤ kernelSubobject (range f).proj := by
    rw [Subobject.kernel_proj]
    exact Y.property.gauge.le_closure _
  rw [← imageSubobject_arrow_comp f.hom, Category.assoc,
    Subobject.le_kernel_iff.mp le, comp_zero]

theorem range_le_ker (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    range f ≤ kernelSubobject g.hom :=
  (Y.property.isLC.isClosed_kernel Z.property _).closure_le_iff.mpr
    (image_le_kernel _ _ (congrArg InducedCategory.Hom.hom h))

def desc (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) : coker f ⟶ Z :=
  ObjectProperty.homMk (cokernel.desc _ g.hom (Subobject.le_kernel_iff.mp (range_le_ker f g h)))

theorem π_desc (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    π f ≫ desc f g h = g := by
  apply ObjectProperty.hom_ext
  exact cokernel.π_desc _ g.hom (Subobject.le_kernel_iff.mp (range_le_ker f g h))

def cokerIsColimit (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ _ (comp_π f)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun g h => ⟨desc f g h, π_desc ..⟩

instance : HasCokernels (LCat P) where
  has_colimit f := ⟨⟨⟨_, cokerIsColimit f⟩⟩⟩

instance : HasFiniteColimits (LCat P) := finiteColimits _

instance : Underlying (LC (P := P)).ι where
  faithful := inferInstance
  reflects := inferInstance
  additive := inferInstance
  leftExact := inferInstance
  epi_π f := (Underlying.epi_π_iff _ _ (cokerIsColimit f)).mpr
    (inferInstanceAs (Epi (π f).hom))

theorem strictSES_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    StrictSES f g ↔ IsSES f.hom g.hom :=
  Underlying.strictSES_iff LC.ι f g

theorem strictEpi_iff (f : X ⟶ Y) : StrictEpi' f ↔ Epi f.hom :=
  Underlying.strictEpi_iff LC.ι f

theorem strict_iff (f : X ⟶ Y) :
    Strict f ↔ LCClosed (imageSubobject f.hom) := by
  rw [Underlying.strict_iff_cokernel LC.ι (comp_π f) (cokerIsColimit f),
    ← Y.property.isLC.isClosed_iff]
  have w : f.hom ≫ (range f).proj = 0 := congrArg InducedCategory.Hom.hom (comp_π f)
  exact exact_closed w _ (range f).kernel_proj

theorem mono_iff (f : X ⟶ Y) : Mono f ↔ Mono f.hom :=
  ⟨fun _ => inferInstanceAs (Mono (LC.ι.map f)), LC.ι.mono_of_mono_map⟩

theorem strictMono_iff (f : X ⟶ Y) :
    StrictMono' f ↔ Mono f.hom ∧ LCClosed (imageSubobject f.hom) := by
  rw [StrictMono', mono_iff, strict_iff]

theorem strictMono_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : StrictMono' f) (hg : StrictMono' g) : StrictMono' (f ≫ g) := by
  obtain ⟨_,cf⟩ := (strictMono_iff _).mp hf
  obtain ⟨_,cg⟩ := (strictMono_iff _).mp hg
  rw [imageSubobject_mono] at cg
  exact (strictMono_iff _).mpr ⟨mono_comp f.hom g.hom,
    (Z.property.closed_image_comp_iff f.hom g.hom cg).mpr cf⟩

theorem quasiAbelian (P : Probe.{u}) [P.Saturated] : QuasiAbelian (LCat P) :=
  Underlying.quasiAbelian LC.ι (fun _ _ _ _ _ hf hg => strictMono_comp hf hg)

end LCat

namespace Ban

variable [P.Saturated] {X Y Z : Ban 𝕜 P}

instance : HasFiniteLimits (Ban 𝕜 P) := finiteLimits _

instance : HasFiniteColimits (Ban 𝕜 P) := finiteColimits _

instance : PreservesFiniteLimits (forget 𝕜 P) :=
  have : HasBinaryBiproducts (Ban 𝕜 P) := .of_hasBinaryProducts
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : Underlying (forget 𝕜 P) where
  faithful := inferInstance
  reflects := inferInstance
  additive := inferInstance
  leftExact := inferInstance
  epi_π f := (Underlying.epi_π_iff _ _ (cokerIsColimit f)).mpr
    (inferInstanceAs (Epi (range f).π.hom))

theorem strictSES_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    StrictSES f g ↔ IsSES f.hom g.hom :=
  Underlying.strictSES_iff (forget 𝕜 P) f g

theorem strictEpi_iff (f : X ⟶ Y) : StrictEpi' f ↔ Epi f.hom :=
  Underlying.strictEpi_iff (forget 𝕜 P) f

theorem strict_iff (f : X ⟶ Y) :
    Strict f ↔ Y.gauge.IsClosed (imageSubobject f.hom) := by
  rw [Underlying.strict_iff_cokernel (forget 𝕜 P) (range_comp_π f) (cokerIsColimit f)]
  have w : f.hom ≫ (range f).π.hom = 0 := congrArg Hom.hom (range_comp_π f)
  exact exact_closed w _ (range f).sub.kernel_proj

theorem strictMono_iff (f : X ⟶ Y) :
    StrictMono' f ↔ Mono f.hom ∧ Y.gauge.IsClosed (imageSubobject f.hom) := by
  rw [StrictMono', mono_hom_iff, strict_iff]

theorem closed_image_iff (f : X ⟶ Y) (hf : StrictMono' f) (A : X.obj.Part) :
    Y.gauge.Closed (A.image f.hom) ↔ X.gauge.Closed A := by
  obtain ⟨_,cf⟩ := (strictMono_iff _).mp hf
  rw [imageSubobject_mono] at cf
  constructor
  · intro h
    simpa only [Part.preimage_image_of_mono] using h.preimage (continuous f.hom)
  let Z : Ban 𝕜 P := ⟨X.obj,Y.gauge.induced f.hom cf _ f.linear⟩
  intro h
  refine (Balls.closed_induced_iff cf A).mp ?_
  have hz := h.preimage (continuous (X := Z) (Y := X) (𝟙 X.obj))
  exact hz

theorem strictMono_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : StrictMono' f) (hg : StrictMono' g) : StrictMono' (f ≫ g) := by
  obtain ⟨_,cf⟩ := (strictMono_iff _).mp hf
  have := ((strictMono_iff _).mp hg).1
  rw [strictMono_iff,comp_hom,Subobject.image_comp,Balls.IsClosed,
    Subobject.part_push, closed_image_iff g hg]
  exact ⟨inferInstance,cf⟩

theorem quasiAbelian (𝕜 : Type) [RCLike 𝕜] (P : Probe.{u}) [P.Saturated] :
    QuasiAbelian (Ban 𝕜 P) :=
  Underlying.quasiAbelian (forget 𝕜 P)
    (fun _ _ _ _ _ hf hg => strictMono_comp hf hg)

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
