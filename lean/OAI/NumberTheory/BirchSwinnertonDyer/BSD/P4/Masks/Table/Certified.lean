module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table

open P2 Filter
open scoped Classical

variable {P : Pencil} {a : ℚ} {I : Type} (T : Table P a I)

/-- Sweep depths up on `A`, down outside `A`. -/
def perturb (A : Set I) (t : ℝ) : Table P a I where
  pt := T.pt
  dep i := if i ∈ A then T.dep i * (1+t) else T.dep i * (1-t)

lemma perturb_pt (A t i) : (T.perturb A t).pt i = T.pt i := rfl

lemma perturb_on {A} {i} (hi : i ∈ A) (t) :
    (T.perturb A t).dep i = T.dep i * (1+t) :=
  _root_.ite_eq_left hi

lemma perturb_off {A} {i} (hi : i ∉ A) (t) :
    (T.perturb A t).dep i = T.dep i * (1-t) :=
  _root_.ite_eq_right hi

lemma perturb_zero (A) : T.perturb A 0 = T := by simp [perturb]

/-- Each singleton obtainable as an intersection of d selectors. -/
def Sep (d : ℕ) (S : Set (Set I)) : Prop :=
  ∀ i : I, ∃ A : Fin d → Set I, (∀ j, A j ∈ S) ∧ (⋂ j, A j) = {i}

variable [Fintype I]

/-- Full list of depths. -/
structure Full : Prop where
  pos : 0 < a
  dep_pos (i : I) : 0 < T.dep i
  total : ∑ i, T.dep i = (a : ℝ)

/-- Separated-selector family with property H on all redistributed tables. -/
def Series (d : ℕ) (H : Table P a I → Prop) : Prop :=
  ∃ S : Set (Set I), Sep d S ∧ ∀ A ∈ S, ∀ t : ℚ, |t| < 1 →
    (T.perturb A t).Full ∧ H (T.perturb A t)

/-- Through jets slightly deeper than requested,
recover sections up to rank ε · k (so o(dim) in the limit). -/
structure Inverse {K : Type} [Field K] (e : Qbar →+* K)
    (ε : ℝ) (k : ℕ) (R : I → Matrix (Col P a k) (Col P a k) K) : Prop where
  kills (i z) : JetZero P a e k (T.pt i) (T.dep i + ε) z → (R i).mulVec z = 0
  loss : ((∑ i, R i) - 1).rank ≤ ε * k

def LocalRec {K : Type} [NormedField K] (e : Qbar →+* K) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let k := Nat.factorial n
    ∃ R, T.Inverse e ε k R ∧ ∀ i r s, ‖R i r s‖ ≤ Real.exp (k * (c + ε))

/-- Global recovery at price q. -/
def Rec (F : Level) (E : Finset (Place ℚ)) (q : Pole) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    let k := Nat.factorial n
    ∃ R, T.Inverse (RingHom.id Qbar) ε k R ∧ ∀ i r s,
      R i r s ∈ F.toIntermediateField ∧ ∀ x : AbsPlace,
        x.abs (R i r s) ≤ Real.exp (k * (q (.inl x) + if x.base ∈ E then ε else 0))

/-- Direct global recovery certificate. -/
def Direct (d : ℕ) (F : Level) (E : Finset (Place ℚ)) (q : Pole) : Prop :=
  T.Series d (fun U => U.Rec F E q)

/-- Certified by either strategy. The price q for this certification
need not be the final price — can improve by local estimates later. -/
inductive Certified : Prop
  | single {F E q} (hq : 0 ≤ q) (pin : q.IsPin)
      (recovers : T.Rec F E q)
      (cheap : ∀ x : AbsPlace, T.FullLocal x.abs (q (.inl x)))
  | direct {d F E q} (hd : 0 < d) (hq : 0 ≤ q) (pin : q.IsPin)
      (allRec : T.Direct d F E q)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table
