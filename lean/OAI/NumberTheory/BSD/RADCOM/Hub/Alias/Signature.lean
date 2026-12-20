module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.BSD.RADCOM.Log Filter

variable {W V : Coh} [W.Core] [V.Core]

/-- Trimming before strictification. -/
structure Strong.WeakTrim (F : W.Strong V) : Prop where
  ess {B} : V.Bundle B → ∃ A f, W.Bundle A ∧ (f :ₒ F.c.ob A ⟶ B) ∧ f.Iso
  liftCut {A X} : W.Bundle A → V.Visible (F.c.ob A) X →
    ∃ Y, Y ≤ (W.η.ob A).full ∧ F.g.cut Y = X

/-- Existence of weak trims. -/
class WeakTrimTheory : Prop where
  trim (V : Coh) [V.Core] :
    ∃ (W : Coh) (_ : W.Core) (_ : W.Dense) (_ : W.Trimmed) (F : Strong W V), F.WeakTrim

/-- Witness of approximate retraction over anchors. -/
structure WeakReturn (F : W.Strong V) where
  J : Type 1
  A : W.Anchors J
  covers : A.Covers

  I : Type 1
  l : Filter I
  neBot : l.NeBot
  small {K : Type 1} [Small.{0} K] {P : I → K → Prop} :
    (∀ k, ∀ᶠ i in l, P i k) → ∀ᶠ i in l, ∀ k, P i k

  h : I → V.Strong W
  spect (i) : (h i).Spect
  iso : I → Expr J → W.C.Arr
  isIso (x) : ∀ᶠ i in l,
    (iso i x :ₒ (h i).c.ob (F.c.ob (A.bun x)) ⟶ A.bun x) ∧ (iso i x).Iso
  one : ∀ᶠ i in l, iso i 1 = 1
  plus (x y) : ∀ᶠ i in l, iso i (x ⊞ y) = iso i x ⊞ iso i y
  mul (x y) : ∀ᶠ i in l, iso i (x * y) = iso i x * iso i y
  cut {x U} : U ≤ A.top x →
    ∀ᶠ i in l, (W.η.arr (iso i x)).map ((h i).g.cut (F.g.cut U)) = U

class AliasTheory : Prop where
  trims : WeakTrimTheory → TrimTheory
  returns {W V : Coh} [W.Core] [V.Core] [W.Dense] [W.Trimmed] [V.Dense] [V.Trimmed]
      (F : W.Strong V) :
    WeakReturn F → Returns F

theorem provideTrim [AliasTheory] [w : WeakTrimTheory] : TrimTheory :=
  AliasTheory.trims w

end OAI.NumberTheory.BSD.RADCOM.Coh
