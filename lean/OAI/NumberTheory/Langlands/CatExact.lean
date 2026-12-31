module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import OAI.NumberTheory.Langlands.AcToCategory
public import OAI.NumberTheory.Langlands.AFExact

/-!
# Conversion of functors and exactness to/from Mathlib

The translations `cat`/`ofCat` are inverse definitionally.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped Ac

variable {C : Ac} {D : Ac} {X Y : C} {F G : AF C D}

def IsoA.cat (e : IsoA X Y) : X ≅ Y := ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩
def IsoA.ofCat (e : X ≅ Y) : IsoA X Y := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

theorem Ac.isZero_iff (X : C) : IsZero X ↔ IsZeroA X := IsZero.iff_id_eq_zero _

theorem Ac.isIso_iff (f : X ⟶ Y) : IsIso f ↔ (Mor.ofCat f).IsIso :=
  ⟨fun h => h.out, fun h => ⟨h⟩⟩

@[instance_reducible] def AF.cat (F : AF C D) : C ⥤ D :=
  ⟨F.obj, F.map, F.map_aid, F.map_seq⟩
instance : F.cat.Additive := ⟨F.map_add _ _⟩

@[instance_reducible] def AF.ofCat (F : C ⥤ D) [F.Additive] : AF C D :=
  ⟨F.obj, F.map, F.map_id, F.map_comp, fun _ _ => F.map_add⟩

def AT.cat (α : AT F G) : F.cat ⟶ G.cat := ⟨α.app, fun _ _ f => α.natural f⟩
def AT.ofCat (α : F.cat ⟶ G.cat) : AT F G := ⟨α.app, fun f => α.naturality f⟩

def AI.cat (α : AI F G) : F.cat ≅ G.cat :=
  NatIso.ofComponents (fun X => (α.app X).cat) α.natural

def AI.ofCat (α : F.cat ≅ G.cat) : AI F G :=
  ⟨fun X => .ofCat (α.app X), fun f => α.hom.naturality f⟩

theorem AF.faithful_cat : F.cat.Faithful ↔ F.Faithful :=
  ⟨fun h _ _ _ _ he => h.map_injective he, fun h => ⟨fun he => h he⟩⟩

theorem AF.full_cat : F.cat.Full ↔ F.Full :=
  ⟨fun h _ _ _ => h.map_surjective _, fun h => ⟨fun _ => h _⟩⟩

theorem AF.essSurj_cat : F.cat.EssSurj ↔ F.EssSurj := by
  constructor
  · intro h Y
    exact ⟨F.cat.objPreimage Y, ⟨.ofCat (F.cat.objObjPreimageIso Y)⟩⟩
  · intro h
    constructor
    intro Y
    obtain ⟨X, ⟨e⟩⟩ := h Y
    exact ⟨X, ⟨e.cat⟩⟩

variable [Abel C] [Abel D]

namespace Ac

theorem mono_iff (f : X ⟶ Y) : Mono f ↔ (Mor.ofCat f).Monic :=
  Mor.mono_cat.trans Mor.cancelRight_iff

theorem epi_iff (f : X ⟶ Y) : Epi f ↔ (Mor.ofCat f).Epic :=
  Mor.epi_cat.trans Mor.cancelLeft_iff

theorem kernelA (f : X ⟶ Y) : KernelA (kernel.ι f) (Mor.ofCat f) :=
  .of_isLimit (z := kernel.condition f) (kernelIsKernel f)

theorem cokernelA (f : X ⟶ Y) : CokernelA (Mor.ofCat f) (cokernel.π f) :=
  .of_isColimit (z := cokernel.condition f) (cokernelIsCokernel f)

theorem exact_iff (S : ShortComplex C) :
    S.Exact ↔ ExactA (Mor.ofCat S.f) (Mor.ofCat S.g) := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero, ExactA.iff_range]
  have h : (Mor.ofCat S.f).range ≤ (Mor.ofCat S.g).ker :=
    Mor.range_le_ker_iff.mpr S.zero
  symm
  rw [le_antisymm_iff, and_iff_right h,
    ← (kernelA_iff.mp (kernelA S.g)).1.range,
    (cokernelA_iff.mp (cokernelA S.f)).1.range,
    Mor.range_le_ker_iff]
  rfl

theorem shortExact_iff (S : ShortComplex C) :
    S.ShortExact ↔ ShortExactA (Mor.ofCat S.f) (Mor.ofCat S.g) := by
  have : S.ShortExact ↔ Mono S.f ∧ S.Exact ∧ Epi S.g :=
    ⟨fun h => ⟨h.mono_f, h.exact, h.epi_g⟩, fun ⟨_, h, _⟩ => ⟨h⟩⟩
  rw [this, mono_iff, exact_iff, epi_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

end Ac

namespace AF

theorem leftExact_cat : F.LeftExact ↔ PreservesFiniteLimits F.cat := by
  rw [leftExact_iff, Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  simp only [Ac.shortExact_iff, Ac.exact_iff, Ac.mono_iff]
  exact ⟨fun h _ he => h he, fun h _ _ _ f g he =>
    h (ShortComplex.mk f.cat g.cat he.exact.seq_eq_zero) he⟩

theorem rightExact_cat : F.RightExact ↔ PreservesFiniteColimits F.cat := by
  rw [rightExact_iff, Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  simp only [Ac.shortExact_iff, Ac.exact_iff, Ac.epi_iff]
  exact ⟨fun h _ he => h he, fun h _ _ _ f g he =>
    h (ShortComplex.mk f.cat g.cat he.exact.seq_eq_zero) he⟩

theorem exact_cat :
    F.Exact ↔ PreservesFiniteLimits F.cat ∧ PreservesFiniteColimits F.cat := by
  rw [exact_iff_left_right, leftExact_cat, rightExact_cat]

end AF

end OAI.NumberTheory.Langlands
