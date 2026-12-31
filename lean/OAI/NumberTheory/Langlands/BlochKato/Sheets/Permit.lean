module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Fair

/-!
# Rectangular ray certificates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} {R : Radar F} {M : F.Model} {p : Nat.Primes}

/-- Phase-varying family, measurable via *simple approximation* for the jet gaps. -/
def Soft (R : Radar F) (f : PhasePair G p → F) : Prop :=
  ∃ a : ℕ → SimpleFunc (PhasePair G p) F,
    ∀ᵐ z ∂legMeasure G p,
      Tendsto (fun n => R.j p z (a n z) (f z)) atTop (𝓝 0) ∧
      Tendsto (fun n => R.j p z (f z) (a n z)) atTop (𝓝 0)

/-- Lies between bounded shifts of the intrinsic anchor (exactly). -/
def Housed (M : F.Model) (p : Nat.Primes) (s c : ℝ) (Y : ℝ → F) : Prop :=
  ∀ t, F.triangle p s (t+c) M.val ≤ Y t ∧ Y t ≤ F.triangle p s (t-c) M.val

structure Centered (R : Radar F) (M : F.Model) (b : Basin F p) : Prop where
  bounded : ∃ c, ∀ᵐ z ∂legMeasure G p, ∀ s, Housed M p s.val c (b.Y z s)
  floats : ∀ᵐ z ∂legMeasure G p, ∀ s,
    (shadow R M p z).Floats s.val (b.Y z s) 0
  soft (s t) : Soft R (fun z => b.Y z s t)

structure Centers (R : Radar F) (M : F.Model) {S} (b : Trial F S) : Prop where
  good (p : S) : p.val ∈ B.good
  center (p : S) : Centered R M (b p)

namespace Permit
variable (R : Radar F) (M : F.Model) (b : Basin F p)

/-- Allowed jets (rectangle kernel contained). -/
structure Allowed (k : PhasePair G p → F) : Prop where
  soft : Soft R k
  rectangle : ∃ d : ℝ, 0 ≤ d ∧ ∀ᵐ z ∂legMeasure G p,
    F.rect p d d M.val ≤ k z ∧ k z ≤ M.val

/-- List of depth T translations. -/
abbrev Band (s T : ℝ) := Finset ↥(Set.Icc 0 (T/s))

def span (p : Nat.Primes) {s T} (l : Band s T) (x : F) :=
  l.sup fun y => F.monoCut p (T-s*y.val) y.val x

/-- MS deep-span read. For phase-adaptive lists (separate choice on finitely many
parts). No finite thickness specified: testing in the whole jet gap. These are in
fact bounded-slab tests for centered tilts, since `Housed` includes the necessary
deep slab kernel, P bounded here. -/
def Read (P : PhasePair G p → Curve b.m) (k : PhasePair G p → F) : Prop :=
  ∃ L : Filter ℝ, L.NeBot ∧ L ≤ atTop ∧ ∀ (s : b.m.Index)
    (l : (T : ℝ) → SimpleFunc (PhasePair G p) (Band s.val T)),
    Tendsto (fun T => ∫⁻ z,
      ENNReal.ofReal (s.val/T) * R.j p z (span p (l T z) (k z))
        (b.Y z s (T+(P z).eval s.val)) ∂legMeasure G p) L (𝓝 0)

/-- Twice codimension above polygon budget. -/
def excess (P : PhasePair G p → Curve b.m) (k : PhasePair G p → F) (z : PhasePair G p) : ℝ :=
  2 * (R.j p z M.val (k z)).toReal - ‖P z‖^2

/-- Local budget (twice). The cost integral exists automatically under the
hypotheses (admissible M; allowed k). -/
def Quota (A : Panel G b.m p) (n twice : ℝ) : Prop :=
  let P := fun z => n • A.shape z
  ∃ k, Allowed R M k ∧ Read R b P k ∧
     (∫ z, excess R M b P k z ∂legMeasure G p) ≤ twice

/-- All shape panels on this basin are paid, at every sufficiently large size
(may depend on panel). -/
def Funded (twice : ℝ) : Prop :=
  ∀ A, ∀ᶠ n : ℝ in atTop, Quota R M b A n twice

/-- Certificate (X5) for panel A. -/
def Certificate {S} (t : Trial F S) (A : t.Panels) (cost : ℝ) : Prop :=
  ∃ᶠ n : ℝ in atTop, ∃ d : S → ℝ, (∑ p, d p) ≤ 2*cost ∧
    ∀ p : S, Quota R M (t p) (A p) n (d p)

/-- Deep-read criterion and costs. Hands off to Variance's integrated bounds. -/
structure Laws : Prop where
  integrable {p : Nat.Primes} (hp : p ∈ B.good) {k : PhasePair G p → F} (ok : Allowed R M k) :
    (∀ᵐ z ∂legMeasure G p, R.j p z M.val (k z) ≠ ⊤) ∧
    Integrable (fun z => (R.j p z M.val (k z)).toReal) (legMeasure G p)
  level {S : Finset Nat.Primes} {t : Trial F S} (h : Centers R M t) : t.Level R M
  pays {S : Finset Nat.Primes} {t : Trial F S} (h : Centers R M t)
    {A : t.Panels} {cost : ℝ} (hc : Certificate R M t A cost) : t.Receipted R M A cost

theorem certificate_funded {S : Finset Nat.Primes} {t : Trial F S} {d : S → ℝ}
    (h : ∀ p : S, Funded R M (t p) (d p)) (A : t.Panels) :
    Certificate R M t A ((∑ p, d p)/2) := by
  have ev : ∀ᶠ n in atTop, ∀ p : S, Quota R M (t p) (A p) n (d p) :=
    eventually_all.mpr fun p => h p (A p)
  exact (ev.mono fun _ hn => ⟨d, by linarith, hn⟩).frequently

end Permit

end OAI.NumberTheory.Langlands.BlochKato.Sheets
