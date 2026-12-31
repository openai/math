module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tinted.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Reversal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Prism
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Listen
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.ChordPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Safe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Offset
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Mantle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance
public import OAI.ArithmeticGeometry.Langlands.Cyclo

/-!
# A1 interface: movement laws on an ordinary Stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open ArithmeticGeometry.Langlands

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]

open Fabric Filter

/-- Movement around a Frobenius arc acts by the appropriate prime power. -/
def Cyclone {R : Type} [Ring R] (F : Fabric R (Paint K)) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {D}, Safe p D →
  ∀ {ρ : AbsGal ℚ → Matrix Unit Unit ℤ_[p]}, Sound ρ D →
    (∀ v, ρ v () () = (cyclo ℚ p v : ℤ_[p])) →
  ∀ {q : FinPlace ℚ}, q.toPlace ∉ D →
  ∀ {m : ℕ}, Clips (p^m) F →
  ∀ {x y : ℕ}, x ≠ y → ∀ {e e' : Seam K}, Neat e → Neat e' →
  ∀ {d d'} {f : Matrix Unit Unit (F.Op F {seam x y e} d)}
    {g : Matrix Unit Unit (F.Op F {seam y x e'.flip} d')}
    (hf : Tinted m ρ f) (hg : Tinted m ρ g)
    {C}, Nailed F C y q →
  ∀ cf cg (j : ℕ), Offset e e' (j * logPrime q.p) →
    ((g () ()).restrict cg).comp ((f () ()).restrict cf) =
      q.p.val ^ j • (Op.id F C).pay (add_nonneg (hf () ()).nn (hg () ()).nn)

/-- The ordinary coefficient armor contract for a Stage.
Use also `Tinted.triangle`, `Tinted.reverse`, `Tinted.natural`, etc.,
with these fields. -/
structure Strong (S : Stage K) : Prop where
  spark (U) : Spark (S.F U)
  echo (U) : Echo (S.F U)
  prism (U) : Prism (S.F U)
  backed (U) : Backed (S.F U)
  chevron (U) : Chevron (S.F U)
  clips_digit (p : ℕ) [Fact p.Prime] (m) : Clips (p^m) (S.F (digit p m))
  mantle {p : ℕ} [Fact p.Prime] {D} (hs : Safe p D)
    {I : Type} [Fintype I] [DecidableEq I] {ρ : AbsGal ℚ → Matrix I I ℤ_[p]}
    (hr : Sound ρ D) :
    ∀ᶠ C in atTop, Mantle ρ D C (fun m => S.F (digit p m))
  cyclone {U} : Cyclone (S.F U)
