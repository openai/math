module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Divisibility
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PuncturedLine
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Meridians

/-!
# Removing a priori poles
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter
variable {s : P.Strip}

def Rep (s : P.Strip) (M : Matrix n n s.total.A) : Prop :=
  ∃ T : Matrix n n P.A[X], T.map s.ringMap = M

omit [DecidableEq n]

lemma some_rep (M : Matrix n n s.total.A) :
    ∃ k : ℕ, Rep s (s.ringMap (s.poly ^ k) • M) := by
  obtain ⟨k,h⟩ : ∃ k : ℕ, ∀ i j, ∃ f, s.ringMap f = s.ringMap (s.poly ^ k) * M i j := by
    apply Filter.Eventually.exists (f := atTop)
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    obtain ⟨k,g,e⟩ := denom s (M i j)
    filter_upwards [eventually_ge_atTop k] with v hv
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hv
    refine ⟨s.poly ^ v * g, ?_⟩
    rw [map_mul,← e,pow_add,map_mul]; ring
  choose f hf using h
  exact ⟨k,Matrix.of f,Matrix.ext hf⟩

lemma remove {p : P.H.Pt} (l : Line p.toRingHom s.poly)
    {M : Matrix n n s.total.A}
    (test : ∀ (k : ℕ) (_ : k ≠ 0) (T : Matrix n n P.A[X]),
      T.map s.ringMap = s.ringMap (s.poly ^ k) • M →
      ∀ c, ev p.toRingHom c s.poly = 0 → T.map (ev p.toRingHom c) = 0) :
    Rep s M := by
  obtain ⟨k,h⟩ := some_rep M
  induction k with
  | zero => simpa using h
  | succ k ih =>
    obtain ⟨T,e⟩ := h
    obtain ⟨U,rfl⟩ := l.dvd_mat (test (k+1) (by omega) T e)
    rw [mat_map_smul,pow_succ',map_mul,mul_smul] at e
    exact ih ⟨U,Matrix.ext (fun i j =>
      s.unit.mul_right_inj.mp (congrFun (congrFun e i) j))⟩
