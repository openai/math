module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.LatRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QForm

/-!
# Integral and rational forms underlying lattices

We first simply assign to a lattice its underlying integral form and
rational object. We prove that real realization detects maps into
such targets.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb


open SharedCat

variable {P : Probe.{u}}

namespace Lat

@[instance_reducible]
def form (X : Lat P) : Form P :=
  -- Like Form.of, with src and tgt definitionally computed at instance transparency
  ⟨{ ComposableArrows.mk₁ X.incl with
      obj := fun
        | ⟨0, _⟩ => X.disc
        | ⟨1, _⟩ => X.arch.obj }, X.isForm⟩

@[simp] lemma form_src (X : Lat P) : X.form.src = X.disc := rfl
@[simp] lemma form_tgt (X : Lat P) : X.form.tgt = X.arch.obj := rfl
@[simp] lemma form_hom (X : Lat P) : X.form.hom = X.incl := rfl

variable {X Y Z : Lat P}

def Hom.form (f : X ⟶ Y) (hf : f.Integral) : X.form ⟶ Y.form :=
  Form.homMk (f.disc hf) f.arch.hom (Hom.disc_incl hf).symm

@[simp] lemma form_srcMap (f : X ⟶ Y) (hf : f.Integral) :
    Form.srcMap (f.form hf) = f.disc hf := rfl

@[simp] lemma form_tgtMap (f : X ⟶ Y) (hf : f.Integral) :
    Form.tgtMap (f.form hf) = f.arch.hom := rfl

lemma form_ext {f g : X.form ⟶ Y.form} (h : Form.tgtMap f = Form.tgtMap g) : f = g := by
  refine Form.hom_ext ?_ h
  have : Mono Y.form.hom := inferInstanceAs (Mono Y.incl)
  rw [← cancel_mono Y.form.hom, ← Form.comm, ← Form.comm, h]

@[simp] lemma id_form (X : Lat P) : Hom.form (𝟙 X) (integral_id X) = 𝟙 X.form :=
  form_ext rfl

lemma comp_form {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f.Integral) (hg : g.Integral) :
    (f ≫ g).form (hf.comp hg) = f.form hf ≫ g.form hg := form_ext rfl

@[simp] lemma zero_form : (0 : X ⟶ Y).form (integral_zero ..) = 0 :=
  form_ext rfl

lemma add_form {f g : X ⟶ Y} (hf : f.Integral) (hg : g.Integral) :
    (f + g).form (hf.add hg) = f.form hf + g.form hg := form_ext rfl

/-- The corresponding rational integral form. -/
@[instance_reducible] def toQ (X : Lat P) : QForm P := X.form.toQ

abbrev generic (X : Lat P) := Frac.obj none X.disc

@[simp] lemma model_toQ : X.toQ.model = X.form := rfl
@[simp] lemma generic_toQ : X.toQ.generic = X.generic := rfl
@[simp] lemma arch_toQ : X.toQ.arch = X.arch.obj := rfl

end Lat

namespace QForm

variable {X Y : QForm P}

lemma mono_toArch_of_mono (X : QForm P) [Mono X.model.hom] : Mono X.toArch := by
  refine mono_of_mono_fac (show X.toArch ≫ Frac.ι none _ = (Frac.functor none).map X.model.hom from ?_)
  apply Frac.hom_ext (Frac.isLocal_obj _ _)
  rw [ι_toArch_assoc, Frac.ι_map]

variable [P.Saturated]

lemma archMap_injective [Mono Y.toArch] {f g : X ⟶ Y}
    (h : archMap f = archMap g) : f = g := by
  apply genericMap_injective
  rw [← cancel_mono Y.toArch, toArch_naturality, toArch_naturality, h]

lemma mono_of_mono_arch [Mono X.toArch] (f : X ⟶ Y) [Mono (archMap f)] : Mono f where
  right_cancellation g₁ g₂ h := by
    apply archMap_injective
    rw [← cancel_mono (archMap f), ← archMap_comp, ← archMap_comp, h]

end QForm

namespace Lat

variable (X : Lat P)

instance : Mono X.toQ.toArch := by
  have : Mono X.toQ.model.hom := inferInstanceAs (Mono X.incl)
  exact X.toQ.mono_toArch_of_mono

/-- Embedding of the generic fiber into the archimedean realization. -/
def toArch : X.generic ⟶ X.arch.obj := X.toQ.toArch

instance : Mono X.toArch := inferInstanceAs (Mono X.toQ.toArch)

@[simp] lemma toArch_toQ : X.toQ.toArch = X.toArch := rfl

@[reassoc] lemma ι_toArch : Frac.ι none X.disc ≫ X.toArch = X.incl := X.toQ.ι_toArch

instance : Mono (Frac.ι none X.disc) := mono_of_mono_fac X.ι_toArch

end Lat

end BSD.P3.Vol

namespace BSD.SharedCat.Frac

open Probe Probe.RAb

variable {P : Probe.{u}} (p : Option ℕ) (X : P.RAb) {U : P.C}

lemma loc_stage (x : obj p X U) :
    Loc (fun a => ∃ n y, ι_n p X n y = (obj p X).res a x) :=
  (RAb.isFilteredColimit (colimit.isColimit (tower p X))).surj x

lemma loc_block (x : obj p X U) :
    Loc (fun a => ∃ n y, ι p X y = block p 0 n • (obj p X).res a x) := by
  refine (loc_stage p X x).mono ?_
  rintro V a ⟨n, y, e⟩
  refine ⟨n, y, ?_⟩
  rw [← ι_n_zero _ _ n, ← e]
  simp

end BSD.SharedCat.Frac

namespace BSD.P3.Vol.Lat

open Probe Probe.RAb SharedCat

variable {P : Probe.{u}} {X : Lat P} {U : P.C}

lemma toArch_mem (x : X.generic U) : X.QL (X.toArch x) := by
  apply QL_iff.mpr
  refine (Frac.loc_block _ _ x).mono ?_
  rintro V a ⟨n, y, e⟩
  refine ⟨Frac.block none 0 n, by simp [Nat.factorial_pos], ?_⟩
  rw [PreAb.Hom.natural, ← PreAb.Hom.app_nsmul, ← e,
    ← comp_apply, ι_toArch]
  exact incl_mem y

lemma QL_eq_image (X : Lat P) : X.QL = Part.image ⊤ X.toArch := by
  apply le_antisymm
  · intro V x hx
    rw [Part.image_apply]
    refine (QL_iff.mp hx).mono ?_
    rintro W a ⟨n, hn, h⟩
    obtain ⟨y, hy⟩ := (mem_L_iff _).mp h
    have : IsIso (n • 𝟙 X.arch.obj) := (Frac.isLocal_none_iff _).mp X.toQ.local_arch n hn
    have : IsIso (n • 𝟙 X.generic) := (Frac.isLocal_none_iff _).mp X.toQ.local_generic n hn
    obtain ⟨z, hz⟩ := ((RAb.isIso_iff (n • 𝟙 X.generic)).mp this W).2 (Frac.ι none X.disc y)
    refine ⟨z, Part.top_apply _, injective (n • 𝟙 X.arch.obj) ?_⟩
    simp at hz ⊢
    rw [← PreAb.Hom.app_nsmul, hz, ← comp_apply, ι_toArch, hy]
  · rw [Part.image_le_iff_le_preimage]
    exact fun {_} x _ => toArch_mem x

end BSD.P3.Vol.Lat

end OAI.NumberTheory.BirchSwinnertonDyer
