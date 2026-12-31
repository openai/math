module

public import OAI.NumberTheory.Langlands.SingularNumbers
public import OAI.NumberTheory.Langlands.ScoreCost
public import OAI.Probability.Langlands.ProbabilityDefs
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# API: generic singular numbers

Law and call calculus. P1 measurements:D:singular.

Proof gate `[SingAPI C]`, at one measured abelian category `C`.
Field names exported to namespace `OAI.NumberTheory.Langlands`.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands Probability.Langlands

open MeasureTheory
open scoped Ac

section
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {X Y : C}

/-- Singular call. -/
abbrev singCall (F : Score (Sb X)) (G : Score (Sb Y)) (f : Mor X Y) : ℝ → ℝ :=
  callPayoff (singLaw F G f)
end

local notation "s(" X ")" => Score (Sb X)

class SingAPI (C : Ac) [Abel C] [Measured C] [LengthComplete C] : Prop where

  pairSingLaw_factor {X Y Z : C} (F : s(X)) (G : s(Z)) {p : Mor X Y} {i : Mor Y Z}
      (hp : p.Epic) (hi : i.Monic) :
    pairSingLaw F G (p ≫ₐ i) = (hp.pushScore F).pairLaw (hi.pullScore G)
  pairSingLaw_aid {X : C} (F G : s(X)) :
    pairSingLaw F G (aid _) = F.pairLaw G
  pairSingLaw_iso {X Y : C} (F : s(X)) (G : s(Y)) (e : IsoA X Y) :
    pairSingLaw F G e.hom = (e.score F).pairLaw G

  singLaw_mass {X Y : C} (F : s(X)) (G : s(Y)) (f) :
    (singLaw F G f).real Set.univ = (len C).rk f
  singLaw_zero {X Y : C} (F : s(X)) (G : s(Y)) :
    singLaw F G 0 = 0
  singLaw_neg {X Y : C} (F : s(X)) (G : s(Y)) (f) :
    singLaw F G (-f) = singLaw F G f
  singLaw_aid {X : C} (F : s(X)) :
    singLaw F F (aid _) = ENNReal.ofReal (len C X) • Measure.dirac 0
  singLaw_const {X Y : C} (f : Mor X Y) (a b : ℝ) :
    singLaw (.constant a) (.constant b) f =
      ENNReal.ofReal ((len C).rk f) • Measure.dirac (a-b)
  singLaw_iso {X Y X' Y' : C} (F : s(X)) (G : s(Y)) (e : IsoA X X') (d : IsoA Y Y') (f) :
    singLaw (e.score F) (d.score G) (e.inv ≫ₐ f ≫ₐ d.hom) = singLaw F G f
  singLaw_scale {X Y : C} (F : s(X)) (G : s(Y)) (f) {a : ℝ} (ha : 0 ≤ a) :
    singLaw (F.scale a) (G.scale a) f = (singLaw F G f).map (a * ·)

  singLaw_ceiling_iff {X Y : C} (F : s(X)) (G : s(Y)) (f) (t) :
    singLaw F G f (Set.Ioi t) = 0 ↔ f.ScoreCost F G t
  singLaw_tensor [Tensor C] [TensorMeasured C] {X Y W Z : C}
      (F : s(X)) (G : s(Y)) (H : s(W)) (K : s(Z)) (f g) :
    singLaw (F.tensor H) (G.tensor K) (f ⊗ₐ g) = singLaw F G f ∗ singLaw H K g

  singLaw_integrable {X Y : C} {F : s(X)} {G : s(Y)}
      (hF : F.L1) (hG : G.L1) (f) : Integrable id (singLaw F G f)

  singCall_integral {X Y : C} {F : s(X)} {G : s(Y)}
      (hF : F.L1) (hG : G.L1) (f) (t) :
    singCall F G f t = ∫ x, gap (f.push (F.ge x)) (G.ge (x-t))
  singCall_integrable {X Y : C} {F : s(X)} {G : s(Y)}
      (hF : F.L1) (hG : G.L1) (f : Mor X Y) (t) :
    Integrable (fun x => gap (f.push (F.ge x)) (G.ge (x-t)))
  singCall_eq_zero_iff {X Y : C} {F : s(X)} {G : s(Y)}
      (hF : F.L1) (hG : G.L1) (f) (t) :
    singCall F G f t = 0 ↔ f.ScoreCost F G t
  singCall_add {X Y : C} {F : s(X)} {G : s(Y)}
      (hF : F.L1) (hG : G.L1) (f g) (t) :
    singCall F G (f+g) t ≤ singCall F G f t + singCall F G g t
  singCall_seq {X Y Z : C} {F : s(X)} {G : s(Y)} {H : s(Z)}
      (hF : F.L1) (hG : G.L1) (hH : H.L1) (f g) (t u) :
    singCall F H (f ≫ₐ g) (t+u) ≤ singCall F G f t + singCall G H g u
  singCall_tensor [Tensor C] [TensorMeasured C] {X Y W Z : C}
      {F : s(X)} {G : s(Y)} {H : s(W)} {K : s(Z)}
      (hF : F.L1) (hG : G.L1) (hH : H.L1) (hK : K.L1)
      {f g x y} (hf : 0 < singCall F G f x) (hg : 0 < singCall H K g y) :
    0 < singCall (F.tensor H) (G.tensor K) (f ⊗ₐ g) (x+y)
  singCall_spectator [Tensor C] [TensorMeasured C] {X Y Z : C}
      (F : s(X)) (G : s(Y)) (H : s(Z)) (f) (t) :
    singCall (F.tensor H) (G.tensor H) (f ▷ₐ Z) t =
      len C Z * singCall F G f t

export SingAPI
  (pairSingLaw_factor pairSingLaw_aid pairSingLaw_iso
    singLaw_mass singLaw_zero singLaw_neg singLaw_aid singLaw_const singLaw_iso
    singLaw_scale singLaw_ceiling_iff singLaw_tensor singLaw_integrable
    singCall_integral singCall_integrable singCall_eq_zero_iff
    singCall_add singCall_seq singCall_tensor singCall_spectator)

end OAI.CategoryTheory.Langlands
