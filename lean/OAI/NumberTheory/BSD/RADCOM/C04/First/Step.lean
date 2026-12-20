module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fee
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Koszul cost inequality
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR

section
variable (T : First) {d : Dim T.M} {w w' : ℝ}

/-- Step along a radix. -/
structure Step (p : Nat.Primes) (s : ℝ) (x : T.L d w) (y : T.L d w') : Prop where
  map : (T.rad d p s w' w).map y = x
  len : len y = len x

/-- Split a step into arms for a, b. -/
def Fork (p : Nat.Primes) (s : ℝ) (a b : T.L d w) (y : T.L d w') : Prop :=
  ∃ A : IMat d d, A.Small T.K s ∧ (T.mat A w' w).map y ≤ a ∧
    (T.mat (IMat.radixMat d p s - A) w' w).map y ≤ b

/-- Two steps in two directions. -/
structure TwoStep (p q : Nat.Primes) (s : ℝ) {w''} (x : T.L d w)
    (y : T.L d w') (z : T.L d w'') : Prop where
  pxy : T.Step p s x y
  qxy : T.Step q s x y
  pyz : T.Step p s y z
  qyz : T.Step q s y z

end

class Koszul : Prop where
  concave {ι : Type} {U : Ultrafilter ι} {T : ι → First} {d : ∀ i, Dim (T i).M}
    (hT : ∀ᶠ i in U, (T i).Valid)
    {p q} (hpq : p ≠ q) {s : ℝ} (hs : 0 ≤ s)
    {w w' w'' : ℝ} (hw : 0 ≤ w) (hw' : w + s = w') (hw'' : w' + s = w'')
    {x : ∀ i, (T i).L (d i) w}
    {y : ∀ i, (T i).L (d i) w'}
    {z : ∀ i, (T i).L (d i) w''}
    (hstep : ∀ᶠ i in U, (T i).TwoStep p q s (x i) (y i) (z i)) :
    fee U T x + fee U T z ≤ 2 * fee U T y

  split {ι : Type} {U : Ultrafilter ι} {T : ι → First} {d : ∀ i, Dim (T i).M}
    (hT : ∀ᶠ i in U, (T i).Valid)
    {p q} (hpq : p ≠ q) {s : ℝ} (hs : 0 ≤ s)
    {w w' w'' : ℝ} (hw : 0 ≤ w) (hw' : w + s = w') (hw'' : w' + s = w'')
    {x : ∀ i, (T i).L (d i) w}
    {y : ∀ i, (T i).L (d i) w'}
    {z : ∀ i, (T i).L (d i) w''}
    (hstep : ∀ᶠ i in U, (T i).TwoStep p q s (x i) (y i) (z i))
    {a b : ∀ i, (T i).L (d i) w}
    (hab : ∀ᶠ i in U, a i ⊔ b i = x i)
    (hp : ∀ᶠ i in U, (T i).Fork p s (a i) (b i) (y i))
    (hq : ∀ᶠ i in U, (T i).Fork q s (a i) (b i) (y i)) :
    fee U T a + fee U T b + fee U T z ≤
      2 * fee U T y + fee U T (fun i => a i ⊓ b i)

end OAI.NumberTheory.BSD.RADCOM.First
