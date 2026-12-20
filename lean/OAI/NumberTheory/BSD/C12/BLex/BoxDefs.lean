module

public import OAI.NumberTheory.BSD.C12.BLex.XPBasic
public import OAI.NumberTheory.BSD.C12.BLex.Width

public section
noncomputable section
namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open AG

variable {E : Geo} {A : AC} [A.Tensor]

@[expose] section

section

variable {ι : Type} [Finite ι] {s : ι → Scope}

abbrev IsBox {t : Scope} (F : ∀ i, BLex (widthChart E (s i)) A)
    (G : BLex (widthChart E t) A) :=
  XP (fun i => stage.resize E Kalg true t (s i)) F G

abbrev CanBox (k : A.KLin Kalg) (t : Scope) (F : ∀ i, BLex (widthChart E (s i)) A) :=
  CanXP (widthChart E t) k (fun i => stage.resize E Kalg true t (s i)) F

abbrev boxes (k : A.KLin Kalg) (t : Scope) (F : ∀ i, BLex (widthChart E (s i)) A) :=
  externals (widthChart E t) k (fun i => stage.resize E Kalg true t (s i)) F

abbrev CanBox.isBox {k : A.KLin Kalg} {t : Scope} {F : ∀ i, BLex (widthChart E (s i)) A}
    (h : CanBox k t F) : IsBox F (boxes k t F) :=
  h.xp

end

variable {s₁ s₂ : Scope}

abbrev IsBox₂ {t : Scope} (F : BLex (widthChart E s₁) A) (G : BLex (widthChart E s₂) A)
    (H : BLex (widthChart E t) A) :=
  XP₂ (stage.resize E Kalg true t s₁) (stage.resize E Kalg true t s₂) F G H

abbrev CanBox₂ (t : Scope) (F : BLex (widthChart E s₁) A) (G : BLex (widthChart E s₂) A) :=
  CanXP₂ (widthChart E t)
    (stage.resize E Kalg true t s₁) (stage.resize E Kalg true t s₂) F G

abbrev box (t : Scope) (F : BLex (widthChart E s₁) A) (G : BLex (widthChart E s₂) A) :=
  external (widthChart E t)
    (stage.resize E Kalg true t s₁) (stage.resize E Kalg true t s₂) F G

abbrev CanBox₂.isBox {t : Scope} {F : BLex (widthChart E s₁) A} {G : BLex (widthChart E s₂) A}
    (h : CanBox₂ t F G) : IsBox₂ F G (F.box t G) :=
  h.xp

end

variable {s₁ s₂ : Scope} (t : Scope)
variable (F : BLex (widthChart E s₁) A) (G : BLex (widthChart E s₂) A)
variable (W U V : Width)

/-- Total splitting map. Intended for valid parameters, widths,
and W = U + V. -/
def boxSplitHom : (F.box t G).eval W ⟶ᵦ F.eval U ⊗ᵦ G.eval V :=
  letI : Nonempty ((F.box t G).eval W ⟶ᵦ F.eval U ⊗ᵦ G.eval V) := ⟨0⟩
  Classical.epsilon fun f =>
    ∀ (h : CanBox₂ t F G) (e : _ ≃ᵥ _), e.IsPerm →
      f = (h.xp.via (.ofTag U) (.ofTag V) (.ofTag W) e).hom

variable {t F G}

theorem CanBox₂.boxSplitHom_eq_via (h : CanBox₂ t F G)
    (e : (widthTag E t W).vb ≃ᵥ
      ((widthTag E s₁ U).vb.pull (stage.resize E Kalg true t s₁)).tensor
        ((widthTag E s₂ V).vb.pull (stage.resize E Kalg true t s₂)))
    (he : e.IsPerm) :
    F.boxSplitHom t G W U V = (h.xp.via (.ofTag U) (.ofTag V) (.ofTag W) e).hom := by
  have ex : ∃ f, ∀ (h : CanBox₂ t F G) (e : _ ≃ᵥ _), e.IsPerm →
      f = (h.xp.via (.ofTag U) (.ofTag V) (.ofTag W) e).hom :=
    ⟨_, fun _ _ he' => congrArg (fun i => (h.xp.via (.ofTag U) (.ofTag V) (.ofTag W) i).hom)
      (he.unique he' (inferInstanceAs (Subsingleton Unit)))⟩
  exact Classical.epsilon_spec ex h e he

end OAI.NumberTheory.BSD.BLex
