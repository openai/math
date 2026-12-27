module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P2
open H SharedCat

universe u

structure Tape (A : Arith.{u}) where
  /-- Bundle of width `w`; zero in nonpositive widths -/
  obj (w : ℝ) : A.C
  /-- For effective pin `P` and `v = w + P.width`: inclusion onto `P`-cut -/
  incl (w v : ℝ) (P : Pole) : obj w ⟶ obj v
  /-- Prior cut (sections satisfying `P`) for effective `P` -/
  cut (w : ℝ) (P : Pole) : Cut (obj w)

namespace Tape
variable {A : Arith.{u}}

class Base (T : Tape A) : Prop where
  neutral (w : ℝ) : Neutral (T.obj w)
  mass (w : ℝ) : mass (T.obj w) = w⁺
  size (w : ℝ) {P : Pole} (hP : 0 ≤ P) : size (T.cut w P) = (w - P.width)⁺
  rational (w : ℝ) {P : Pole} (hP : 0 ≤ P) : Rational (T.cut w P)
  sup (w : ℝ) {P Q : Pole} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    T.cut w (P ⊔ Q) = T.cut w P ⊓ T.cut w Q
  zero (w : ℝ) : T.incl w w 0 = 𝟙 _
  add {w v u : ℝ} {P Q : Pole} (hw : 0 ≤ w) (hP : 0 ≤ P) (pP : P.IsPin)
      (hQ : 0 ≤ Q) (pQ : Q.IsPin) (hv : v = w + P.width) (hu : u = v + Q.width) :
    T.incl w v P ≫ T.incl v u Q = T.incl w u (P + Q)
  map_cut {w v : ℝ} {P Q : Pole} (hw : 0 ≤ w) (hP : 0 ≤ P) (pP : P.IsPin)
      (hQ : 0 ≤ Q) (hv : v = w + P.width) :
    pushCut (T.incl w v P) (T.cut w Q) = T.cut v (P + Q)

variable (T : Tape A)

noncomputable def radix (p : Nat.Primes) (w v : ℝ) : T.obj w ⟶ T.obj v :=
  T.incl w v ((v-w) • Pole.atBase (.finite p))

variable [T.Base]

instance (w : ℝ) : Neutral (T.obj w) := Base.neutral _

@[simp] theorem mass_obj (w : ℝ) : mass (T.obj w) = w⁺ := Base.mass _

theorem size_cut (w : ℝ) {P : Pole} (hP : 0 ≤ P) :
    size (T.cut w P) = (w - P.width)⁺ := Base.size _ hP

theorem rational_cut (w : ℝ) {P : Pole} (hP : 0 ≤ P) :
    Rational (T.cut w P) := Base.rational _ hP

theorem cut_sup (w : ℝ) {P Q : Pole} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    T.cut w (P ⊔ Q) = T.cut w P ⊓ T.cut w Q := Base.sup _ hP hQ

theorem cut_antitone (w : ℝ) {P Q : Pole} (hP : 0 ≤ P) (h : P ≤ Q) :
    T.cut w Q ≤ T.cut w P := by
  simpa [sup_eq_right.mpr h] using
    (T.cut_sup w hP (hP.trans h)).trans_le inf_le_left

@[simp] theorem incl_zero (w : ℝ) : T.incl w w 0 = 𝟙 _ := Base.zero _

@[simp] theorem radix_self (p : Nat.Primes) (w : ℝ) : T.radix p w w = 𝟙 _ := by
  simp [radix]

end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
