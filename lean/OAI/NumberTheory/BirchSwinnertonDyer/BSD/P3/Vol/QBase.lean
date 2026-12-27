module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PCompact

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]


variable (v : Place ℚ) (p : Nat.Primes)

open scoped ZeroObject

namespace LCFinite

/-- Regard a finite group as a form, with zero archimedean fiber. -/
@[instance_reducible]
def form {X : P.RAb} (hX : LCFinite X) : Form P :=
  ⟨{ ComposableArrows.mk₁ (0 : X ⟶ 0) with
      obj := fun
        | ⟨0, _⟩ => X
        | ⟨1, _⟩ => 0 }, IsForm.finite hX⟩

variable {X : P.RAb} (hX : LCFinite X)

omit [P.Saturated]
@[simp] lemma src_form : hX.form.src = X := rfl
@[simp] lemma tgt_form : hX.form.tgt = 0 := rfl
@[simp] lemma hom_form : hX.form.hom = 0 := rfl

end LCFinite

attribute [local irreducible] Adic.Hat Frac.functor

namespace Form

variable (L : Form P)

omit [P.Saturated] in
lemma kernel_finite : LCFinite (kernel L.hom) := L.isForm.ker

abbrev T := L.kernel_finite.form

lemma isLat : IsLatticeMap (image.ι L.hom) :=
  L.isForm.image_isLatticeMap

/-- Lattice image. -/
@[instance_reducible]
def lat : Lat P where
  disc := image L.hom
  arch := ⟨_,L.isForm.tgt.banach⟩
  incl := image.ι L.hom
  isLatticeMap := isLat L

@[simp] lemma disc_lat : L.lat.disc = image L.hom := rfl
@[simp] lemma arch_lat : L.lat.arch.obj = L.tgt := rfl
@[simp] lemma incl_lat : L.lat.incl = image.ι L.hom := rfl

def ιT : L.T ⟶ L := homMk (kernel.ι L.hom) 0 (by simp)
def πLat : L ⟶ L.lat.form := homMk (factorThruImage L.hom) (𝟙 _) (by simp)

omit [P.Saturated] in
@[simp] lemma srcMap_ιT : srcMap L.ιT = kernel.ι L.hom := rfl
@[simp] lemma srcMap_πLat : srcMap L.πLat = factorThruImage L.hom := rfl
omit [P.Saturated] in
@[simp] lemma tgtMap_ιT : tgtMap L.ιT = 0 := rfl
@[simp] lemma tgtMap_πLat : tgtMap L.πLat = 𝟙 _ := rfl

lemma ses_T : IsSES L.ιT L.πLat := by
  rw [← isSES_map_iff (srcFunctor P)]
  change IsSES (kernel.ι L.hom) (factorThruImage L.hom)
  exact ⟨(exactPair_comp_mono_iff (image.ι L.hom)).mp
    (by rw [image.fac]; exact .kernel _), inferInstance, inferInstance⟩

instance : Mono L.ιT := L.ses_T.mono
instance : Epi L.πLat := L.ses_T.epi

lemma pc_completion : PCompact p (L.completion p) :=
  .hat (fun _ => L.isForm.finite_cokernel_nat _ (pow_pos p.2.pos _))

end Form

namespace Lat

variable (X : Lat P)

lemma pc_unit : PCompact p (X.unit p) := X.form.pc_completion p
lemma compact_unit : LCCompact (X.unit p) := (X.pc_unit p).compact
lemma chart : PChart p (X.unitι p) :=
  (X.pc_unit p).chart (X.tf_unit p _ p.2.pos)

end Lat

namespace QForm

variable (X : QForm P)

abbrev T := X.model.T.toQ
abbrev lat := X.model.lat

def ιT : X.T ⟶ X := Form.homQ X.model.ιT

def πLat : X ⟶ X.lat.toQ := Form.homQ X.model.πLat

lemma ses_T : IsSES X.ιT X.πLat := X.model.ses_T.map (Form.rat P)
instance : Mono X.ιT := X.ses_T.mono
instance : Epi X.πLat := X.ses_T.epi

lemma isZero_realize (h : IsZero X.arch) : IsZero (X.realize v) := by
  rcases v with p|w
  · exact adic_zero p h
  · exact h

omit [P.Saturated] in
lemma isZero_T : IsZero X.T.arch := isZero_zero _

instance : IsIso (realizeMap v X.πLat) :=
  (X.ses_T.map (realizeFunctor P v)).isIso_g_iff.mpr (X.T.isZero_realize v X.isZero_T)

instance : IsIso (adicMap p X.πLat) := inferInstanceAs (IsIso (realizeMap (.finite p) X.πLat))

@[simp] lemma archMap_πLat : archMap X.πLat = 𝟙 _ := by
  unfold πLat
  erw [archMap_homQ]
  rfl

lemma isZero_realize_iff : IsZero (X.realize v) ↔ IsZero X.arch := by
  refine ⟨fun h => ?_,X.isZero_realize _⟩
  have z : IsZero X.lat.toQ := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply realizeMap_injective v
    exact (h.of_iso (asIso (realizeMap v X.πLat)).symm).eq_of_src ..
  exact (archFunctor P).map_isZero (X := X.lat.toQ) z

lemma exact_generic_ιT : ExactPair (genericMap X.ιT) (X.toRealize v) := by
  apply (exactPair_comp_mono_iff (realizeMap v X.πLat)).mp
  rw [← toRealize_naturality]
  exact (exactPair_comp_mono_iff _).mpr (X.ses_T.map (genericFunctor P)).toExactPair

lemma mono_toRealize_iff : Mono (X.toRealize v) ↔ IsZero X.T := by
  rw [(X.exact_generic_ιT v).mono_iff]
  exact ⟨fun h => (X.T.isZero_iff).mpr
      ((IsZero.iff_id_eq_zero _).mpr ((cancel_mono (genericMap X.ιT)).mp
        (by rw [Category.id_comp,zero_comp,h]))),
    fun h => ((X.T.isZero_iff).mp h).eq_of_src ..⟩

/-- The quotient chart given by completing the lattice image. -/
def chartι : X.lat.unit p ⟶ X.adic p :=
  X.lat.unitι p ≫ inv (adicMap p X.πLat)

lemma chart : PChart p (X.chartι p) :=
  (X.lat.chart p).iso (asIso (adicMap p X.πLat)).symm

lemma pban : PBan p (X.adic p) := (X.chart p).pban

lemma lc_adic : LC (X.adic p) := (X.pban p).lc

lemma lc_realize : LC (X.realize v) := by
  cases v
  · exact X.lc_adic _
  · exact X.model.isForm.tgt.lc

def completionιT : X.T.completion p ⟶ X.completion p :=
  (Form.completionFunctor P p).map X.model.ιT

def completionπLat : X.completion p ⟶ X.lat.unit p :=
  (Form.completionFunctor P p).map X.model.πLat

lemma ses_completion_T : IsSES (X.completionιT p) (X.completionπLat p) :=
  X.model.ses_T.map (Form.completionFunctor P p)

instance : Mono (X.completionιT p) := (X.ses_completion_T p).mono
instance : Epi (X.completionπLat p) := (X.ses_completion_T p).epi
instance : Mono (X.chartι p) := (X.chart p).mono

@[reassoc] lemma π_chartι :
    X.completionπLat p ≫ X.chartι p = Frac.ι _ _ := by
  rw [chartι, ← Category.assoc]
  change (X.completionπLat p ≫ Frac.ι (some p.val) _) ≫ _ = _
  rw [← Frac.ι_map, Category.assoc]
  have e : adicMap p X.πLat = (Frac.functor _).map (X.completionπLat p) :=
    adicMap_homQ p X.model.πLat
  rw [← e, IsIso.hom_inv_id, Category.comp_id]

lemma exact_completionιT : ExactPair (X.completionιT p) (Frac.ι (some p.val) _) := by
  rw [← π_chartι]
  exact (exactPair_comp_mono_iff _).mpr (X.ses_completion_T p).toExactPair

variable {X} {Y : QForm P}

private lemma mono_aux (F : QForm P ⥤ P.RAb) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (f : X ⟶ Y) :
    Mono (F.map f) ↔ IsZero (F.obj (kernel f)) := by
  rw [((ExactPair.kernel f).map F).mono_iff]
  refine ⟨fun h => (IsZero.iff_id_eq_zero _).mpr ?_, fun h => h.eq_of_src ..⟩
  rw [← cancel_mono (F.map (kernel.ι f)),Category.id_comp,zero_comp,h]

private lemma epi_aux (F : QForm P ⥤ P.RAb) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (f : X ⟶ Y) :
    Epi (F.map f) ↔ IsZero (F.obj (cokernel f)) := by
  rw [((ExactPair.cokernel f).map F).epi_iff]
  refine ⟨fun h => (IsZero.iff_id_eq_zero _).mpr ?_, fun h => h.eq_of_tgt ..⟩
  rw [← cancel_epi (F.map (cokernel.π f)),Category.comp_id,comp_zero,h]

lemma mono_realizeMap_iff (f : X ⟶ Y) :
    Mono (realizeMap v f) ↔ Mono (archMap f) :=
  (mono_aux (realizeFunctor P v) f).trans ((isZero_realize_iff v _).trans
    (mono_aux (archFunctor P) f).symm)

lemma epi_realizeMap_iff (f : X ⟶ Y) :
    Epi (realizeMap v f) ↔ Epi (archMap f) :=
  (epi_aux (realizeFunctor P v) f).trans ((isZero_realize_iff v _).trans
    (epi_aux (archFunctor P) f).symm)

end QForm

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
