module

public import OAI.NumberTheory.BSD.C06.Frame.Good
public import OAI.NumberTheory.BSD.C06.Forge.TestDef
public import OAI.NumberTheory.BSD.C06.Orient.Edges

/-!
# Two-edge scores of a good state
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C06

open Edge Pattern

variable {σ τ : Type}

/-- Standard same-kind two-edge pattern. -/
def Pattern.dbl (c : Color) (i j : σ) : Pattern σ :=
  single (base c) i ∪ single (twin c) j

theorem Pattern.scope_dbl (c : Color) (i j : σ) :
    (dbl c i j).scope = (base c).scope ∪ (twin c).scope := by
  rw [dbl, scope_union, scope_single, scope_single]
  rw [scope_single, scope_single]
  exact base_twin_disjoint c

@[simp] theorem Pattern.map_dbl (k : σ → τ) (c : Color) (i j : σ) :
    (dbl c i j).map k = dbl c (k i) (k j) := by
  simp [dbl]

namespace Frame.Good

/-- Backtracking half-trace (or mixed comparison when i ≠ j). -/
def traceTest (F : Good σ) (c : Color) (i j : σ) : ℝ :=
  testPair (base c) (twin c) (F.poly (.dbl c i j))

/-- Commute-through-phase version for the M pair. -/
def phaseTest (F : Good σ) (i j : σ) : ℝ :=
  testPhase (base .M) (twin .M) (F.poly (.dbl .M i j))

theorem continuous_traceTest (c : Color) (i j : σ) :
    Continuous (fun F : Good σ => F.traceTest c i j) :=
  (testPair _ _).continuous.comp (continuous_poly _)

theorem continuous_phaseTest (i j : σ) :
    Continuous (fun F : Good σ => F.phaseTest i j) :=
  (testPhase _ _).continuous.comp (continuous_poly _)

@[simp] theorem traceTest_res (F : Good σ) (k : τ → σ) (c : Color) (i j : τ) :
    (F.res k).traceTest c i j = F.traceTest c (k i) (k j) := by simp [traceTest]

@[simp] theorem phaseTest_res (F : Good σ) (k : τ → σ) (i j : τ) :
    (F.res k).phaseTest i j = F.phaseTest (k i) (k j) := by simp [phaseTest]

variable {r : ℝ}

/-- Letter i has full backtracking and fails phase-commutation by the gap 1-r. -/
def Live (F : Frame.Good σ) (r : ℝ) (i : σ) : Prop :=
  F.traceTest .E i i = 1 ∧ F.traceTest .M i i = 1 ∧ F.phaseTest i i < r

lemma measurableSet_live (r : ℝ) (i : σ) :
    MeasurableSet {F : Frame.Good σ | F.Live r i} :=
  (isClosed_eq (continuous_traceTest .E i i) (continuous_const (y := (1:ℝ)))).measurableSet.inter
    ((isClosed_eq (continuous_traceTest .M i i) (continuous_const (y := (1:ℝ)))).measurableSet.inter
     (isOpen_lt (continuous_phaseTest i i) (continuous_const (y := r))).measurableSet)

@[simp] lemma live_res (F : Frame.Good σ) (k : τ → σ) (i : τ) :
    (F.res k).Live r i ↔ F.Live r (k i) := by simp [Live]

/-- Mixed scores good up to small ε (phase bounded by the fixed r). -/
def Mixed (F : Frame.Good σ) (r ε : ℝ) (i j : σ) : Prop :=
  1 - ε ≤ F.traceTest .E i j ∧ 1 - ε ≤ F.traceTest .M i j ∧ F.phaseTest i j ≤ r

end Frame.Good
end OAI.NumberTheory.BSD.C06
