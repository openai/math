module

public import OAI.NumberTheory.EffectiveVojta.Statements

/-!
# Two algorithms from a single proof search

A query carries either a prescribed constant or a request for a positive bound.
The answer gives a cut and a slack bound. The wrappers implement the two output
conventions and share a criterion for correctness and termination.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta

set_option synthInstance.maxSize 1000

/-- The specifications in `UniformSolver` and `PrescribedConstantSolver`, for a pair of algorithms. -/
structure SolverSpecification (solve : Input →. Cut × ℤ) (prescribe : Input × ℤ →. Cut) : Prop where
  solve_partrec : Partrec solve
  solve_spec (u) (P : Problem) (α : P.K) :
    P.Encoded α u →
    ∃ e C, (e, C) ∈ solve u ∧ 0 < C ∧ P.Solved α e C
  prescribe_partrec : Partrec prescribe
  prescribe_spec (u) (P : Problem) (α : P.K) :
    P.Encoded α u → 0 < topologicalKrullDim P.X →
    ∀ C : ℤ, ∃ e ∈ prescribe (u, C), P.Solved α e C

theorem SolverSpecification.theorems {solve prescribe} (h : SolverSpecification solve prescribe) :
    UniformSolver ∧ PrescribedConstantSolver :=
  ⟨⟨_, h.solve_partrec, h.solve_spec⟩, ⟨_, h.prescribe_partrec, h.prescribe_spec⟩⟩

namespace Algorithm

/-- Either (1, 1): find positive constant, or (0, C): prescribed. -/
abbrev Mode := ℕ × ℤ

/-- Parameters: (coarse absolute) degree bound, tolerance, mode. -/
abbrev Params := (ℕ × RatCode) × Mode

/-- Query and answer types for the proof search subroutine. -/
abbrev Query := (Coeff × List (EqPatch × Packet)) × Params

abbrev Answer := Cut × ℕ

def issue (u : Input) (m : Mode) : Query :=
  (u.1, (u.1.1.length * u.2.1, u.2.2), m)

attribute [local irreducible] Partrec Primrec

open Primrec in
theorem primrec_issue : Primrec₂ issue :=
  .mk (pair (fst.comp fst) (pair (pair
    (nat_mul.comp (list_length.comp (fst.comp (fst.comp fst))) (fst.comp (snd.comp fst)))
    (snd.comp (snd.comp fst))) snd))

abbrev Step := Query → ℕ → Option Answer

def solveStep (s : Step) (u : Input) (n : ℕ) : Option (Cut × ℤ) :=
  (s (issue u (1, 1)) n).map fun a => (a.1, Int.ofNat a.2.succ)

def prescribeStep (s : Step) (p : Input × ℤ) (n : ℕ) : Option Cut :=
  (s (issue p.1 (0, p.2)) n).map Prod.fst

def solve (s : Step) : Input →. Cut × ℤ := fun u => Nat.rfindOpt (solveStep s u)
def prescribe (s : Step) : Input × ℤ →. Cut := fun p => Nat.rfindOpt (prescribeStep s p)
def run (s : Step) : Query →. Answer := fun q => Nat.rfindOpt (s q)

private theorem find_map {α β : Type} (f : ℕ → Option α) (g : α → β) :
    Nat.rfindOpt (fun n => (f n).map g) = (Nat.rfindOpt f).map g := by
  simp only [Nat.rfindOpt, Part.map_bind, Option.isSome_map]
  congr 1
  funext n
  cases f n <;> simp

/-- Reading the constant, given mode and sufficient slack. -/
def budget (m : Mode) (slack : ℕ) : ℤ := m.1 * (slack : ℤ) + m.2

/-- Permission to use the mode. -/
def Allowed (P : Problem) (m : Mode) : Prop :=
  0 < topologicalKrullDim P.X ∨ m = (1, 1)

/-- Promise for the search query. -/
def Promise (q : Query) : Prop :=
  ∃ (P : Problem) (α : P.K) (u : Input) (m : Mode), P.Encoded α u ∧ Allowed P m ∧ q = issue u m

private theorem primrec_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp (Primrec.nat_mul.comp (.const 2) .id)

/-- Reduction of the targets to correctness of the search. -/
theorem algorithms_correct {s : Step} (hs : Partrec (run s))
    (h : ∀ (P : Problem) (α : P.K) (u : Input), P.Encoded α u →
      ∀ m, Allowed P m → ∃ a ∈ run s (issue u m), P.Solved α a.1 (budget m a.2)) :
    SolverSpecification (solve s) (prescribe s) := by
  unfold solve prescribe solveStep prescribeStep
  simp only [find_map]
  constructor
  · have hq : Primrec (fun u => issue u (1, 1)) := primrec_issue.comp .id (.const _)
    have ha : Primrec (fun a : Answer => (a.1, Int.ofNat a.2.succ)) :=
      .pair .fst (primrec_ofNat.comp (.comp .succ .snd))
    exact (hs.comp hq.to_comp).map ((ha.comp .snd).to_comp.to₂)
  · intro u P α hu
    obtain ⟨a, ha, he⟩ := h P α u hu (1, 1) (.inr rfl)
    refine ⟨a.1, a.2.succ, Part.mem_map _ ha, by positivity, ?_⟩
    simpa [budget] using he
  · have hq : Primrec (fun p : Input × ℤ => issue p.1 (0, p.2)) :=
      primrec_issue.comp .fst (.pair (.const _) .snd)
    exact (hs.comp hq.to_comp).map ((Computable.fst.comp .snd).to₂)
  · intro u P α hu hd C
    obtain ⟨a, ha, he⟩ := h P α u hu (0, C) (.inl hd)
    exact ⟨a.1, Part.mem_map _ ha, by simpa [budget] using he⟩

end Algorithm
end OAI.NumberTheory.EffectiveVojta
