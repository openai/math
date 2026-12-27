module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision.LineExpr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-! A few common line expressions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped Classical
namespace BSD.P2.Collision

def pin (p : Pole) : Expr := .atom (.pin p)
def atX (x : Qbar) : Expr := .atom (.jet () (some x))

def meet {ι : Type*} (s : Finset ι) (f : ι → Expr) : Expr :=
  if h : s.Nonempty then s.toList.foldr (fun i => (f i).inf) (f h.choose) else .const 0

section
variable {ι : Type*} {s : Finset ι}

lemma all_meet (hs : s.Nonempty) (f : ι → Expr) (Q : Expr → Prop)
    (hq : ∀ e d, Q (e.inf d) ↔ Q e ∧ Q d) :
    Q (meet s f) ↔ ∀ i ∈ s, Q (f i) := by
  have fold (l : List ι) : Q (l.foldr (fun i => (f i).inf) (f hs.choose)) ↔
      (∀ i ∈ l, Q (f i)) ∧ Q (f hs.choose) := by
    induction l <;> simp [*, and_assoc]
  simpa [meet,_root_.dite_eq_left hs] using (fold s.toList).trans
    (and_iff_left_of_imp (fun h => h _ (Finset.mem_toList.mpr hs.choose_spec)))

end

/-- Normalize the jet score to fractions of a polynomial degree. -/
def jet (a : ℚ) (x : Qbar) := (atX x).scale (a:ℝ)⁻¹

abbrev Valid (p : Pole) : Prop := p.IsPin ∧ 0 < p

def node (j : ℕ) (D : Qbar) : Qbar := j + D⁻¹

/-- Ample archimedean overhead constant for translations centered at j. -/
def pad (j : ℕ) : ℝ := 8*(j:ℝ) + 100

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
