module

public import OAI.NumberTheory.BSD.C06.XP.Defs
public import OAI.NumberTheory.BSD.C06.Lex.Width

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

/-- Projection used for external products on width charts. -/
abbrev boxProj (E : Geo) (t s : Scope) :
    AG.Hom (widthChart E t).X (widthChart E s).X :=
  stage.resize E Kalg true t s

section

variable {ι : Type} [Finite ι] {s : ι → Scope}

/-- An external product structure (on width charts). -/
abbrev IsBox {t : Scope} (F : ∀ i, LexMod (widthChart E (s i)) C)
    (G : LexMod (widthChart E t) C) :=
  XP (fun i => boxProj E t (s i)) F G

variable (k : C.KLin Kalg) (t : Scope)
variable (F : ∀ i, LexMod (widthChart E (s i)) C)

/-- Availability of an external product linear for prescribed scalars. -/
abbrev CanBox : Prop :=
  CanXP (widthChart E t) k (fun i => boxProj E t (s i)) F

/-- The standard choice of external product; junk without `CanBox`. -/
abbrev boxes : LexMod (widthChart E t) C :=
  externals (widthChart E t) k (fun i => boxProj E t (s i)) F

variable {k t F}

abbrev CanBox.isBox (h : CanBox k t F) : IsBox F (boxes k t F) :=
  h.xp

end

section

variable {s₁ s₂ : Scope}

/-- A binary external product structure (on width charts). -/
abbrev IsBox₂ {t : Scope} (F₁ : LexMod (widthChart E s₁) C)
    (F₂ : LexMod (widthChart E s₂) C) (G : LexMod (widthChart E t) C) :=
  XP₂ (boxProj E t s₁) (boxProj E t s₂) F₁ F₂ G

variable (t : Scope)
variable (F₁ : LexMod (widthChart E s₁) C) (F₂ : LexMod (widthChart E s₂) C)

/-- Availability of a binary external product. -/
abbrev CanBox₂ : Prop :=
  CanXP₂ (widthChart E t) (boxProj E t s₁) (boxProj E t s₂) F₁ F₂

/-- The standard choice of binary external product; junk without `CanBox₂`. -/
abbrev box : LexMod (widthChart E t) C :=
  external (widthChart E t) (boxProj E t s₁) (boxProj E t s₂) F₁ F₂

variable {t F₁ F₂}

abbrev CanBox₂.isBox (h : CanBox₂ t F₁ F₂) : IsBox₂ F₁ F₂ (box t F₁ F₂) :=
  h.xp

end

end OAI.NumberTheory.BSD.LexMod
