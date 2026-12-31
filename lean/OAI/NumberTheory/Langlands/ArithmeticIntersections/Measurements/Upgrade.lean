module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SpectrumAPI
public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.StateLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Blend

/-!
# Upgrade interface for vertical spectra

A law for upgrading (improving the grade of) polynomial expressions in
frequency projections at a vertical record. A direct specialization is
the test that a chosen projected Witt component passes a depth threshold.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter MeasureTheory
open scoped ENNReal

/-- A polynomial upgrade program over an alphabet `M`.

Given: a vertical record of a symbol valued in `M`. Therefore we can use signals in
the spectral algebra for Boolean predicates on `M` (bits).
* `V` indexes some cell projections of bits, used as variables in a polynomial.
* `R` indexes parameters taking values in the algebraic closure.
* Require that, universally for cell decompositions, the output signal is supported
  on a specified noncentral cell, when scalars and parameters are supported on all
  central cells (and preserve all supports), and variables have the indicated supports.
-/
structure UpgradeProgram (p : ℕ) [Fact p.Prime] (M : Type) where
  V : Type
  [finite : Finite V]
  R : Type
  [finiteR : Finite R]
  bit : V → Set M
  cut : V → Cell Plane
  compact : ∀ i, (cut i).CompactVert
  polynomial : MvPolynomial (V ⊕ R) (QpBar p)
  target : Cell Plane
  noncentral : ¬ target.IsCentral
  supported {A : Type 1} [CommRing A] [Algebra (QpBar p) A]
      (P : CellCuts Plane A) (x : V → A) (r : R → A)
      (hx : ∀ i, P.On (cut i) (x i))
      (hr : ∀ c : Cell Plane, c.IsCentral → ∀ i, P.On c (r i))
      (hbase : ∀ c : Cell Plane, c.IsCentral → ∀ y, P.On c (algebraMap (QpBar p) A y))
      (hr' : ∀ c x, P.On c x → ∀ i, P.On c (r i * x))
      (hbase' : ∀ c x, P.On c x → ∀ y : QpBar p, P.On c (y • x)) :
    P.On target (MvPolynomial.aeval (Sum.elim x r) polynomial)

attribute [instance] UpgradeProgram.finite UpgradeProgram.finiteR

variable {p : ℕ} [Fact p.Prime] {N L M : Type} {hxH : Book N → Set L → Prop}

instance (S : Spectrum p hxH) (t : ℝ) : NormedAlgebra (QpBar p) (S.A t) :=
  NormedAlgebra.restrictScalars (QpBar p) (Cp p) (S.A t)

instance (S : Spectrum p hxH) (t : ℝ) : IsScalarTower (QpBar p) (Cp p) (S.A t) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- Output of an upgrade program, applied at a recorded symbol. -/
def UpgradeProgram.output (P : UpgradeProgram p M) (S : Spectrum p hxH)
    (a : Apt N) (t : ℝ) (f : L → M) (r : P.R → QpBar p) : S.A t :=
  MvPolynomial.aeval (Sum.elim
    (fun i => (S.cuts t a).proj (P.cut i) (S.bit t (f ⁻¹' P.bit i)))
    (fun j => algebraMap (QpBar p) (S.A t) (r j))) P.polynomial

/-- Along an ultrafilter of states, a record is held means: the cost of
installing that record tends to zero. -/
def holds {ι : Type*} (U : Ultrafilter ι) (c : ι → LocalScene p N) [Finite L]
    (x : ∀ i, State (c i).D.data L) (site : Book N) (u : Set L) : Prop :=
  State.Free U x fun i => (c i).D.record site (bitOf u)

theorem free_record_iff {ι : Type*} {U : Ultrafilter ι} {c : ι → LocalScene p N}
    [Finite L] [Finite M] {x : ∀ i, State (c i).D.data L} {site : Book N} {f : L → M} :
    State.Free U x (fun i => (c i).D.record site f) ↔
      ∀ u, holds U c x site (f ⁻¹' u) := by
  unfold holds
  rw [← State.free_iSup]
  exact iff_of_eq (congrArg (State.Free U x) (funext fun i => by
    rw [iSup_apply]
    exact Scene.record_bits ..))

/-- Family of vertical spectra with cell upgrade tests. -/
class VerticalSystem where
  spectrum {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] [Finite L] [Nonempty L]
    (U : Ultrafilter ℕ) (hU : U.toFilter ≤ atTop)
    (c : ℕ → LocalScene p N) (x : ∀ n, State (c n).D.data L) :
    Spectrum p (holds U c x)
  /-- Test. Parameters: program, apartment, vertical time, polynomial parameters,
  target grade. -/
  upgrade {p : ℕ} [Fact p.Prime] {N M : Type} [Nontrivial N] [Finite M]
    (c : LocalScene p N) (P : UpgradeProgram p M) (a : Apt N) (t : ℝ)
    (r : P.R → QpBar p) (b : ℝ) : State c.D.data M

namespace VerticalSystem

/-- Laws of a vertical system. The gap bound in particular gives the converse
to detection: the test is free if the output already has the target grade
(and the vertical record is free). -/
class Law [S : VerticalSystem] : Prop where
  record_le_upgrade {p : ℕ} [Fact p.Prime] {N M : Type} [Nontrivial N] [Finite M]
    (c : LocalScene p N) (P : UpgradeProgram p M) (a : Apt N) (t r b) :
    c.D.record (0,t) id ≤ upgrade c P a t r b
  vert_upgrade {p : ℕ} [Fact p.Prime] {N M : Type} [Nontrivial N] [Finite M]
    (c : LocalScene p N) (P : UpgradeProgram p M) (a : Apt N) (t r b s) :
    c.D.vertState s (upgrade c P a t r b) = upgrade c P a (t + s) r b
  blend_upgrade {p : ℕ} [Fact p.Prime] {N M : Type} [Nontrivial N] [Finite M]
    (c : LocalScene p N) (P : UpgradeProgram p M) (a : Apt N)
    {ι : Type} [Finite ι] (w : Weight ι) (t : ι → ℝ) (r) (b : ι → ℝ) :
    c.D.Blend w (upgrade c P a (w.bary t) r (w.bary b)).val
      (fun i => (upgrade c P a (t i) r (b i)).val)
  detect_upgrade {p : ℕ} [Fact p.Prime] {N L M : Type} [Nontrivial N]
    [Finite L] [Finite M] [Nonempty L]
    {U : Ultrafilter ℕ} (hU : U.toFilter ≤ atTop) {c : ℕ → LocalScene p N}
    {x : ∀ n, State (c n).D.data L} {P : UpgradeProgram p M} {f : L → M}
    {a t r b} :
    State.Free U x (fun n => (upgrade (c n) P a t r b).pull f) →
    Grade (P.output (spectrum U hU c x) a t f r) b
  gap_upgrade {p : ℕ} [Fact p.Prime] {N L M : Type} [Nontrivial N]
    [Finite L] [Finite M] [Nonempty L]
    {U : Ultrafilter ℕ} {hU : U.toFilter ≤ atTop} {c : ℕ → LocalScene p N}
    {x : ∀ n, State (c n).D.data L} {P : UpgradeProgram p M} {f : L → M}
    {a t r d} (h : State.Free U x (fun n => (c n).D.record (0,t) f))
    (hd : Grade (P.output (spectrum U hU c x) a t f r) d) (b : ℝ) :
    State.gapLim U x (fun n => (upgrade (c n) P a t r b).pull f) ≤
      ENNReal.ofReal (b - d) * Λ Plane P.target

export Law (record_le_upgrade vert_upgrade blend_upgrade detect_upgrade gap_upgrade)

variable [VerticalSystem] [Law] [Nontrivial N] [Finite M] [Finite L]
variable {U : Ultrafilter ℕ} {c : ℕ → LocalScene p N}
variable {x : ∀ n, State (c n).D.data L} {P : UpgradeProgram p M} {f : L → M}
variable {a : Apt N} {t : ℝ} {r : P.R → QpBar p} {b : ℝ}

theorem record_of_upgrade
    (h : State.Free U x (fun n => (upgrade (c n) P a t r b).pull f)) :
    State.Free U x (fun n => (c n).D.record (0,t) f) := by
  refine h.mono le_rfl fun n => ?_
  simpa using State.pull_mono f (record_le_upgrade (c n) P a t r b)

theorem free_upgrade_iff [Nonempty L] (hU : U.toFilter ≤ atTop) :
    State.Free U x (fun n => (upgrade (c n) P a t r b).pull f) ↔
      State.Free U x (fun n => (c n).D.record (0,t) f) ∧
      Grade (P.output (spectrum U hU c x) a t f r) b := by
  refine ⟨fun h => ⟨record_of_upgrade h, detect_upgrade hU h⟩, fun h => ?_⟩
  apply nonpos_iff_eq_zero.mp
  exact (gap_upgrade h.1 h.2 b).trans_eq (by simp)

theorem gap_upgrade_grade (c : LocalScene p N) (P : UpgradeProgram p M) (a : Apt N)
    (t r d b) :
    State.gap (upgrade c P a t r d) (upgrade c P a t r b) ≤
      ENNReal.ofReal (b - d) * Λ Plane P.target := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    rw [Subsingleton.elim (upgrade _ _ _ _ _ d) (upgrade _ _ _ _ _ b), State.gap_self]
    exact zero_le
  | inr h =>
    let U : Ultrafilter ℕ := .of atTop
    have hU : U.toFilter ≤ atTop := Ultrafilter.of_le _
    let x (_ : ℕ) := upgrade c P a t r d
    have h : State.Free U x (fun _ => (upgrade c P a t r d).pull id) := by simp [x]
    obtain ⟨h1,h2⟩ := (free_upgrade_iff hU (c := fun _ => c)).mp h
    simpa [x] using gap_upgrade h1 h2 b

theorem upgrade_mono (c : LocalScene p N) (P : UpgradeProgram p M) (a : Apt N)
    (t r) : Monotone (upgrade c P a t r) := by
  intro b d h
  apply State.gap_eq_zero.mp
  apply nonpos_iff_eq_zero.mp
  exact (gap_upgrade_grade ..).trans_eq
    (by simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h)])

end VerticalSystem
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
