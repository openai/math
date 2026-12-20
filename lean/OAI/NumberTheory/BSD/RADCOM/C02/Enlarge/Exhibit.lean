module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Shape
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Input

/-!
# What the enlargement preserves

`Promote`: the expanded web contains the base web over plain registers.

`Exhibit`: extra structure tracking the physical display. Here we
track just tensoring with plain registers as required for later
transport, e.g. of control hypotheses involving a spectator.

`Expansion`: preservation of sampling rooms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR Exp Mark C02

variable {F : Frame} [Copies F] {τ : Type} {D : τ → Slots}

/-- Preservation on plain registers. -/
structure Promote (W : Web F) (V : Web (Exp.frame F D))
    [Lat W] [Lat V] [BlockData W] [BlockData V] where
  up {A : F} : W A → V (plain D A)
  dist_up {A : F} (x y : W A) : dist (up x) (up y) = dist x y
  len_up {A : F} (x : W A) : len (up x) = len x
  up_inf {A : F} (x y : W A) : up (x ⊓ y) = up x ⊓ up y
  up_sup {A : F} (x y : W A) : up (x ⊔ y) = up x ⊔ up y
  up_zero (A : F) : up (0 : W A) = 0
  up_shift {A : F} (x : W A) (t : ℝ) : up (shift x t) = shift (up x) t
  up_ten {A B : F} (x : W A) (y : W B) : up (x ⊗ᵍ y) = up x ⊗ᵍ up y
  up_act {A B : F} (g : A ⟶ᵍ B) (x : W A) :
    up (g ▷ᵍ x) = plainGate D g ▷ᵍ up x
  up_stack {A : F} (I : Slots) (x : I → W A) :
    up (stack I x) = stack I (fun i => up (x i))
  up_mix {A : F} (I : Slots) (g : I.GLQ) (x : W (F.copy I ▣ A)) :
    up (mix I g x) = mix I (A := plain D A) g (up x)

/-- Preservation, including spectators. -/
structure Exhibit (W : Web (Mark.frame F τ)) (V : Web (Exp.frame F D))
    [Lat W] [Lat V] [Loose W] [BlockData V] extends Promote (base W) V where
  see {X : Exp.frame F D} : V X → W (X.phys ⌢ₘ X.lay)
  dist_see {X : Exp.frame F D} (x y : V X) : dist (see x) (see y) = dist x y
  see_up {A : F} (x : base W A) : see (up x) = x
  see_ten {A : F} {X : Exp.frame F D} (x : base W A) (y : V X) :
    see (up x ⊗ᵍ y) = paste x (see y)
  see_front {A B : F} {X : Exp.frame F D} (g : A ⟶ᵍ B) (y : V (plain D A ▣ X)) :
    see ((plainGate D g ⊠ᵍ (Exp.frame F D).id X) ▷ᵍ y) =
      (((g ⊠ᵍ F.id X.phys) ⌣ₘ .refl X.lay) ▷ᵍ see y)
  see_assoc {A B : F} {X : Exp.frame F D} (y : V ((plain D A ▣ plain D B) ▣ X)) :
    see ((Exp.frame F D).assoc (plain D A) (plain D B) X ▷ᵍ y) =
      ((F.assoc A B X.phys ⌣ₘ .refl X.lay) ▷ᵍ see y)

variable {S : Signals F} {T : Signals (Exp.frame F D)} {σ : Type*}

/-- Preservation of rooms, plain registers only. -/
structure Gain (r : σ → Room S) (r' : σ → Room T) where
  p (a : σ) : Promote (r a).W (r' a).W
  put {A : F} : S.Var A → T.Var (plain D A)
  cost {A : F} (x : S.Var A) : T.cost (put x) = S.cost x
  play (a : σ) {A : F} (x : S.Var A) (t : ℝ) :
    (r' a).play (put x) t = (p a).up ((r a).play x t)

/-- Room expansion with exhibits. -/
structure Expansion (r : σ → Meter S τ) (r' : σ → Room T) where
  exhibit (a : σ) : Exhibit (r a).W (r' a).W
  put {A : F} : S.Var A → T.Var (plain D A)
  cost {A : F} (x : S.Var A) : T.cost (put x) = S.cost x
  play (a : σ) {A : F} (x : S.Var A) (t : ℝ) :
    (r' a).play (put x) t = (exhibit a).up ((r a).play x t)

end OAI.NumberTheory.BSD.RADCOM.Enlarge
