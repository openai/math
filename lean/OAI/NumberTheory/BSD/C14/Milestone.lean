module

public import OAI.NumberTheory.BSD.C14.Rates
public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.C15.Mixed.Slot
public import OAI.NumberTheory.BSD.C15.Pencil.Basic
public import OAI.NumberTheory.BSD.C15.Pencil.RectDefs
public import OAI.NumberTheory.BSD.C15.PK.Test
public import OAI.NumberTheory.BSD.C04.LocalEval.PlacePoint
public import OAI.NumberTheory.BSD.LogPrime

@[expose] public section

set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14

open Mixed C15.PK

variable {X : Case} {S : ArithSys} (F : Mixed.Bank X S)

/-- Return at p for axis i and center c, at width W and rate R.
See Rates.lean for the precise self-rank fee and gap bounds. -/
def Return (p : Nat.Primes) (R : ℝ) (W : ℚ) (i : Fin X.a) (c : ℚ) : Prop :=
  ∃ Y, Returning (S.place p) R W (F.obj ((slot X i 0).line c W))
    (F.J _ (slot X i 0).z.row 0 (1e-300 * (W : ℝ))) Y

/-- The two-prime comparison's probe at q:
shortening by the q-bracket to thickness 0.03 n kills a large cut
(with specialization length at the point, i.e. the interval normalized
by duration; we parametrize over the evidence of evaluation and of
positivity of duration, since these enter the construction of the point).
-/
def Test (i : Fin X.a) (c : ℚ) (n : ℕ) (ρ : ℚ) (q : Nat.Primes)
    (T : (F.obj ((slot X i 1).line c n)).DCut)
    (U : (F.obj ((slot X i 2).line c (q.val * n : ℕ))).DCut) : Prop :=
  ∀ [AC.BarePlace.EvalGap] (ht : 0 < (ρ : ℝ) * logp q) (k : Weier),
    let P := (S.place q).point _ ht
    let s := (slot X i 1).line c n
    let t := (slot X i 2).line c (q.val * n : ℕ)
    let a := (slot X i 1).z
    let b := (slot X i 2).z
    ∃ Z ≤ P.dspec _ (F.rect s t (s+t) T U),
      0.98 * len (F.rect s t (s+t) T U) ≤ len Z ∧
      (F.test P (some q) (s+t) Z).Kill (k.weight a + q.val • k.weight b)
        (C15.PK.bracket (k.pencil X.E a) (k.pencil X.E b ^ q.val)) (0.03 * (n : ℚ))

/-- Admissible for comparison. -/
def Admissible (p : Nat.Primes) (R : ℝ) (i : Fin X.a) (c : ℚ) (j n : ℕ) :
    (F.obj ((slot X i j).line c n)).DCut → Prop :=
  Comparing (S.place p) R n _ (F.J _ (slot X i j).z.row 0 (1e-8 * (n : ℝ)))

/-- Compare at axis i, center c, rate R. -/
def Compare (p : Nat.Primes) (R : ℝ) (i : Fin X.a) (c : ℚ) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ρ : ℚ, 0 < ρ ∧ ρ < 0.0001 ∧
    ∀ᶠ q : Nat.Primes in cofinite, ∀ T U,
      Admissible F p R i c 1 n T →
      Admissible F p R i c 2 (q.val * n) U →
      Test F i c n ρ q T U

/-- Recurrence and uniform comparison. -/
def Milestone (X : Case) : Prop :=
  ∃ S : ArithSys, ∃ F : Mixed.Bank X S,
  ∀ R₀ : ℝ, ∃ (p : Nat.Primes) (R : ℝ) (W : ℚ),
    X.E.Good p ∧ 0 < R ∧ R₀ ≤ R ∧ 1 ≤ W ∧
    ∀ i : Fin X.a, ∃ c : ℤ,
      R ≤ |(c : ℝ)| ∧ Return F p R W i c ∧ Compare F p R i c

end OAI.NumberTheory.BSD.C14
