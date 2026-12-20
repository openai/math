module

public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.C06.XP.Existence

/-!
# Shortcuts: external products for widths

In particular geometry and density hypotheses, and existence of
external products on width charts.
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
open OAI.NumberTheory.RankCircuits.EC (Geo)
namespace OAI.NumberTheory.BSD
open LexMod

variable [XPStageAPI] {C : Stage} [C.Tensor]

namespace FParts

variable {ι : Type} [Finite ι] {s : ι → Scope} {t : Scope}
variable (h : FParts s t) (E : Geo)
include h

theorem boxOK : ProductOK Kalg (fun i => boxProj E t (s i)) :=
  h.productOK E Kalg true

theorem boxCogen : SplitCogen (fun i => boxProj E t (s i)) :=
  (h.boxOK E).cogen

theorem boxDense [Nonempty ι] : SplitDense (fun i => boxProj E t (s i)) :=
  (h.boxOK E).dense

variable [XPAPI] {E} {F : ∀ i, LexMod (widthChart E (s i)) C}

theorem canBox (k : C.KLin Kalg) (lin : ∀ i, (F i).IsLinear k.toScalars)
    (flat : ∀ i, ∀ U, ((F i).obj U).Flat) :
    CanBox k t F :=
  (h.boxOK E).canXP k lin flat

end FParts

namespace FParts₂

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable (h : FParts₂ s₁ s₂ t) (E : Geo)
include h

theorem boxOK : ProductOK₂ Kalg (boxProj E t s₁) (boxProj E t s₂) :=
  h.productOK E Kalg true

theorem boxCogen : SplitCogen₂ (boxProj E t s₁) (boxProj E t s₂) :=
  (h.boxOK E).cogen

theorem boxDense : SplitDense₂ (boxProj E t s₁) (boxProj E t s₂) :=
  (h.boxOK E).dense

variable [XPAPI] {E} {F₁ : LexMod (widthChart E s₁) C} {F₂ : LexMod (widthChart E s₂) C}

theorem canBox (k : C.KLin Kalg) (lin₁ : F₁.IsLinear k.toScalars) (lin₂ : F₂.IsLinear k.toScalars)
    (flat₁ : ∀ U, (F₁.obj U).Flat) (flat₂ : ∀ U, (F₂.obj U).Flat) :
    CanBox₂ t F₁ F₂ :=
  (h.boxOK E).canXP k lin₁ lin₂ flat₁ flat₂

end FParts₂

end OAI.NumberTheory.BSD
