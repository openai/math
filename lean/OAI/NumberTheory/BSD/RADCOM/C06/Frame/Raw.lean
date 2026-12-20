module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open scoped Quaternion
open Sheet

/-- Square increment, phase on first index. -/
def step (i j : ℕ) (q : ℍ) : HMat ℕ :=
  (QMat.unitRow j + QMat.scalar q * QMat.unitRow i).sq

/-- Mixed difference at zero. -/
def diff (f : HMat ℕ → ℝ) (A B : HMat ℕ) : ℝ :=
  f (A+B) + f 0 - f A - f B

/-- Sum of two mixed differences. `f` is on perturbations.
`i,j` along one side, `m,n` resp. along the other. -/
def gap (f : HMat ℕ → ℝ) (i j m n : ℕ) (q : ℍ) : ℝ :=
  diff f (step i j q) (step m n q) +
    diff f (step i j (-q)) (step m n (-q))

lemma diff_comm (f A B) : diff f A B = diff f B A := by
  unfold diff
  rw [add_comm A B, sub_right_comm]

lemma gap_comm (f i j m n q) : gap f i j m n q = gap f m n i j q := by
  unfold gap
  rw [diff_comm, diff_comm f (step i j (-q))]

/-- Require moments for pairs of like kind within Ω. -/
structure Gaps (f : HMat ℕ → ℝ) (Ω : Set Pos) (δ : ℝ) : Prop where
  gap_one {x y} : Sw Ω x y → x ≠ y → gap f x.b y.b x.a y.a 1 = 0
  gap_i {x y} : Sw Ω x y → x ≠ y → x.src = .M → δ ≤ gap f x.b y.b x.a y.a qi

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length]

/-- One pen on a finite pattern. -/
structure Raw (P : Pen T C) (p : Finset Pos) (δ : ℝ) : Prop where
  ex : P.Ex
  linear : P.Linear
  supp : P.supp = marks p
  mem {A} : A.PD (marks p) → A ∈ P.dom
  diag {A} : A.PD (marks p) → A.Diagonal →
    (P.obj A).rk = ∏ x ∈ p, (A.diagonal x.b + A.diagonal x.a)
  gaps : Gaps (fun W => (P.obj (W + base p)).rk) p δ

/-- Seed supply. A single positive δ works for all arities and
all like-kind pairs within each. -/
def Seed (T : Tower) (C : Sheet) [C.Linear KB] [C.Length] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (p : Finset Pos) (c : Color), 2 ≤ p.card →
    (∀ x ∈ p, x.kind = (0, c)) →
    ∃ P : Pen T C, Raw P p δ

end OAI.NumberTheory.BSD.RADCOM.SF
