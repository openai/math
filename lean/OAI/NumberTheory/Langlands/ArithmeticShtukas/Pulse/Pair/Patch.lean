module

public import OAI.NumberTheory.Langlands.Digit.Catalyst
public import OAI.ArithmeticGeometry.Langlands.IntegerMap

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Read
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Scene.SceneDigit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Single

/-! Local input to the scalar installation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open ArithmeticGeometry.Langlands

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {L : Lines ι E} {i : ι}

open Digit Real

abbrev band (L : Lines ι E) (Λ : Period ι) (i : ι) (W : Band) :
    Scene ι E Unit := ⟨L, Λ, Sheet.single i W.l W.h⟩

def Patch {Λ : Period ι} (T : PlaceTower) (s : Scale Λ.rat L i) (W : Band) : Prop :=
  let S := band L Λ i W
  ∀ (p : Nat.Primes) (v : AbovePrime E p), S.Good v →
  ∀ (κ : s.F →+* Cp p), (∀ x, κ (GField.incl s.incl x) = algebraMap _ _ (T.cast E v x)) →
  ∀ (t : ℝ), 0 < t →
  ∃ b, S.through T v b t ∧
    ∃ d : Rel (Λ.fin p.val) b →+ DepthRing p (exp (-W.l) * t),
      Fr.path (Λ.fin p.val) b (S.path T v) t = catalyst (exp (-W.h)) (exp (-W.l)) t d ∧
      ∀ x : Λ.rat, d (digit _ _ ⟨place _ x, x.property p.val⟩) =
        depthMk p _ (integerMap κ (s.y x))

def Patches : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField} {Λ : Period ι} {L : Lines ι E} {i},
    ∀ T (s : Scale Λ.rat L i) W, Patch T s W

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
