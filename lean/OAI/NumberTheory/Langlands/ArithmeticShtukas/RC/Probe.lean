module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Term
public import OAI.NumberTheory.Langlands.Law.Basic

/-! # Word probes and responses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law

variable {N I L K H D : Ac.{0}} [Tensor N] [Tensor I] [Tensor L] [Tensor K]

/-- Homogeneous test on a parallel family. Takes the rank of dot product
against these coefficient words on a wire `Y`. -/
structure Probe (i : TFun N I) (l : TFun N L) (ι : Type) where
  Y : N
  word : ι → Word i l Y Y

variable {i : TFun N I} {l : TFun N L} {ι κ : Type}

def Probe.fmt (q : Probe i l ι) (r : Arena i l K) : Fmt K ι :=
  ⟨r.wire q.Y, r.wire q.Y, fun a => r.sub.eval (q.word a)⟩

/-- Target response to a family of probes indexed by `κ`. -/
structure Reply (κ : Type) where
  src : ℝ
  tgt : ℝ
  rank : κ → ℝ

def Reply.square (x : ℝ) (r : κ → ℝ) : Reply κ := ⟨x,x,r⟩

def Reply.Close (u v : Reply κ) (ε : ℝ) : Prop :=
  |u.src - v.src| < ε ∧ |u.tgt - v.tgt| < ε ∧ ∀ t, |u.rank t - v.rank t| < ε

variable [Fintype ι]

namespace Arena

open CategoryTheory.Langlands

variable (r : Arena i l K) (q : κ → Probe i l ι)

/-- Internal response in a measured shape. -/
def response [Abel H] [Measured H] (S : BiAF H K H) (p : Fmt H ι) : Reply κ where
  src := len H p.src
  tgt := len H p.tgt
  rank t := (len H).rk (p.pair S ((q t).fmt r))

variable [Abel K] [Measured K]

/-- Reply approximable by responses in `K`. -/
def Feasible (v : Reply κ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p, (r.response q (tensorBi K) p).Close v ε

/-- Square mass-one tuple can approximately realize the test ranks. -/
def Solvable (v : κ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (X : K), len K X = 1 ∧ ∃ x,
    ∀ t, |(r.response q (tensorBi K) ⟨X,X,x⟩).rank t - v t| < ε

theorem feasible_of_solvable {v : κ → ℝ} (h : r.Solvable q v) :
    r.Feasible q (.square 1 v) := by
  intro ε hε
  obtain ⟨X,hx,x,H⟩ := h ε hε
  have k : |len K X - 1| < ε := by simpa [hx]
  exact ⟨⟨_,_,x⟩,k,k,H⟩

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
