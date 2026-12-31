module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-!
# Recovery of charges: statement schema

For the main theorem `sep` is separation on neutrals.

`Clock` abstracts the clock of P1, with n the integer clock value.
We allow arbitrary variation in the arithmetic family along it (in
particular, both unscaled and scaled cases). The starting limit T
is to be full trimmed and have infinitely many pairwise coprime places,
as in P1 (retained there by constant weight place passage). Array
realization is specified by bridges: a required wire is literally a
bundle arising as limit of the corresponding arrays, up to specified
integral isomorphism; all structural maps and matrix actions prescribed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Arith

/-- There is an arithmetic frame realizing the arrays in T. -/
class RealizationAPI : Prop where
  realize {I : Type} {R : I → Arith} [∀ i, Full (R i)]
    (c : Clock I) {J : ∀ i, Ribbon (R i).B} (hJ : ∀ i, (J i).Valid)
    {T L : Arith} [Full T] [Trimmed T] {s : Map T L}
    (l : ALim c.U R s) :
    ∃ F : Frame c T.B, F.Ground ∧ Nonempty (F.Realization J l.pass)

/-- Recovery in a strong extension, for such a realization. -/
def RecoveryStatement (sep : ∀ R : Arith, [Full R] → Prop) : Prop :=
  ∀ {I : Type} {R : I → Arith} [∀ i, Full (R i)]
    (_hsep : ∀ i, sep (R i))
    {c : Clock I} {J : ∀ i, Ribbon (R i).B} (_hJ : ∀ i, (J i).Valid)
    {T L : Arith} [Full T] [Trimmed T] {s : Map T L}
    (v : ℕ → T.Place) (_hv : Pairwise fun i j => (v i).Coprime (v j))
    (l : ALim c.U R s)
    {F : Frame c T.B} (_hF : F.Ground) (_a : F.Realization J l.pass)
    (n : ℕ) (_hn : 0 < n),
    ∃ (S : Arith) (_ : Full S) (_ : Trimmed S) (m : Map T S)
      (hm : m.Strong) (hs : S.Reg),
      Nonempty ((F.push m.bundleT).Realization J (l.passAlong m hm hs)) ∧
      HasRecovery (F.push m.bundleT) n

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
