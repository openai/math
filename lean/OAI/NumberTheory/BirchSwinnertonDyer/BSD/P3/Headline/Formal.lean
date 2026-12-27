module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.PlanF.Selmer


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
open _root_.CategoryTheory CategoryTheory _root_.CategoryTheory.Limits CategoryTheory.Limits

open Raw Common Selmer

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
  (h : FieldUnram ℚ K S) (r : Ref K)
  {C : P4.Context} (D : Sheet C) {J : Finset ℝ}

/-- Sharp compact comparison by evaluation.

The arrow `alphaC .f` in degree j goes from ordinary compact-support cohomology
(after W_D) to degree j compact arithmetic cohomology. It also commutes
with:
* coefficient maps: `alpha_naturalityC`
* coefficient connecting maps: `alpha_δC`
* arrows from local cohomology: `laurentAlpha_toCompactAtC`
-/
theorem compactF
    (two : ⟨2, Nat.prime_two⟩ ∈ S) (live : (J : Set ℝ) ⊆ C.model.axes)
    (hne : J.Nonempty)
    (M : FRep (GalS K S)) (hm : Admissible S M.obj) :
    let α := (geographic i h r).alphaC .f D J M
    (∀ j < (J.card : ℤ), IsIso (α j)) ∧
      Mono (α J.card) ∧ (Nontrivial M.obj → ¬ Epi (α J.card)) :=
  let c := (geographic_fcomparison i h r two D live hne).compact M hm
  ⟨c.iso, c.mono _ le_rfl, (geographic_partitions i h r).fsharp D live hne M hm⟩

/-- Selmer comparison. Local conditions in degree one are encoded by local
coefficient changes (these always exist: `Condition.codes_nonempty`).

`Identifies`: evaluation on W_D of the Selmer group identifies it with
the kernel in meromorphic H¹ cut out by Laurent expansion with the
encoded coefficient changes. In particular this kernel is independent
of choices (`Identifies.independent`); the identification is natural
in coefficients (`PlanF.eval_natural`, `Identifies.natural`).
-/
theorem selmerF
    (two : ⟨2, Nat.prime_two⟩ ∈ S) (live : (J : Set ℝ) ⊆ C.model.axes)
    (axes : 2 ≤ J.card)
    (M : FRep (GalS K S)) (hm : Admissible S M.obj)
    (u : Condition r M) (codes : u.Codes) :
    Identifies (PlanF.eval (geographic i h r) D J u)
      (PlanF.test (u := u) (geographic i h r) D J codes) :=
  PlanF.comparison (A := geographic i h r) (u := u) codes
    (geographic_fcomparison i h r two D live (nonempty axes)) axes hm

variable {A : AV K} {p : Nat.Primes} (ready : Ready A p S)

/-- In particular, compare the classical p^n-Selmer group of A to the kernel
using local Kummer conditions. -/
theorem selmer_classicalF
    (live : (J : Set ℝ) ⊆ C.model.axes)
    (axes : 2 ≤ J.card)
    (n : ℕ) (codes : (ready.kummer n r).Codes) :
    Identifies (PlanF.kummerEval (geographic i ready.unram r) D J ready n)
      (PlanF.test (geographic i ready.unram r) D J codes) :=
  PlanF.classical_comparison ready n
    (geographic_fcomparison i ready.unram r ready.two D live (nonempty axes)) axes codes

universe v u

/-- Replay (derived, length, pro recovery), with formal interiors. -/
theorem derivedF
    (two : ⟨2, Nat.prime_two⟩ ∈ S) (live : (J : Set ℝ) ⊆ C.model.axes)
    (hne : J.Nonempty) :
    (geographic i h r).DerivedF.{v,u} D J two :=
  let c := geographic_fcomparison i h r two D live hne
  have pos (hj : 2 ≤ J.card) : 0 < shortRange J := by unfold shortRange; omega
  (geographic i h r).deriveF D J two (fun q l M hm => (c.compact M hm).iso q l)
    (fun hj M hm => (c.mero M hm).iso 0 (pos hj))
    (fun hj w M _ => (c.any w M).iso 0 (pos hj))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
