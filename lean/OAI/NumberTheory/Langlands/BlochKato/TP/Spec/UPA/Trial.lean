module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Test
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Frequency

/-!
# Finite trials

Only plain budgets used. The second pass here exploits the lengths and
equivariance obtained in the preliminary output.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

structure Request (T σ : Type) where
  term : Term T σ
  k : ℕ
  b : ℝ
  pos : 0 < b

variable {ι T X σ : Type} [CommRing X]

/-- Diagonal padding cost. -/
def pad (u : ℝ) : Plain ι := fun _ => (u,u)

/-- Membership in some positive band. -/
def Positive (B : Spectrum X) (x : X) :=
  ∃ I : Band, I.Pos ∧ x ∈ B.part I

def trialInput (B : Budget X (Plain ι)) (u : ℝ) (d x : X) : Kind ι True → Prop
  | .rect P => B.slice P.band x = x
  | .bit _ b =>
    B.cut 1 x = x ∧ B.cut 1 (x*x) = B.cut 1 (d*x) ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → B.cut a x ∈ B.box (a • b.q + pad (u^2))

/-- A term numerator multiplied by d^k. -/
def num (M : Model (Plain ι) T X) (d : X) (x : σ → X)
    (t : Term T σ) (k : ℕ) : X :=
  d^k * t.numer d (fun b => M.B.cut b) (fun a => M.actor a * d) x

def OnTarget (B : Budget X (Plain ι)) (Q : Rect ι) (u : ℝ) (y : X) :=
  B.Above Q.lo y ∧ B.Below (Q.hi+u) y ∧ y ∈ B.box (Q.box + pad u)

variable [Fintype ι]

structure Trial (M : Model (Plain ι) T X) (D : Test ι T True)
    (J : Finset (Request T D.s.index)) where
  u : ℝ
  pos : 0 < u
  d : X
  x : D.s.index → X
  low : M.B.Below (u^2) d
  cheap : d ∈ M.B.box (pad (u^2))
  d_pos : Positive M.B.toSpectrum d
  x_pos : ∀ i, Positive M.B.toSpectrum (x i)
  input : ∀ i, trialInput M.B u d (x i) (D.k i)
  box : ∀ i, M.B.slice (D.k i).P.band (x i) ∈ M.B.box (D.k i).P.box
  active : ¬ ∀ i, d * M.B.slice (D.k i).P.band (x i) = 0
  gap : ∀ r ∈ J, EmptyGap M.B.toSpectrum r.b u (num M d x r.term r.k)
  bounded : ∀ t k, Bounded M.B.toSpectrum (num M d x t k)
  target : ∀ j k, 0 < k →
    let y := num M d x (D.term j) k
    OnTarget M.B (D.Q j) u y → y=0

def Success (M : Model (Plain ι) T X) (D : Test ι T True) :=
  ∀ J u₀, 0 < u₀ → ∃ t : Trial M D J, t.u ≤ u₀

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
