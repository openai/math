module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.RangeAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selmer.Comparison


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open Raw Common Selmer

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
  (h : FieldUnram ℚ K S) (r : Ref K)
  {C : P4.Context} (D : Sheet C) {J : Finset ℝ}

/-- Sharp compact comparison by evaluation.

The arrow `alpha` in degree j goes from ordinary compact-support cohomology
(after W_D) to degree j compact arithmetic cohomology. It also commutes
with:
* coefficient maps: `alpha_naturality`
* coefficient connecting maps: `alpha_δ`
* arrows from local cohomology: `laurentAlpha_toCompactAt`
-/
theorem compact
    (two : ⟨2, Nat.prime_two⟩ ∈ S) (live : (J : Set ℝ) ⊆ C.model.axes)
    (hne : J.Nonempty)
    (M : FRep (GalS K S)) (hm : Admissible S M.obj) :
    let α := (geographic i h r).alpha D J M
    (∀ j < (J.card : ℤ), IsIso (α j)) ∧
      Mono (α J.card) ∧ (Nontrivial M.obj → ¬ Epi (α J.card)) :=
  let c := (geographic_comparison i h r two D live hne).compact M hm
  ⟨c.iso, c.mono _ le_rfl, (geographic_partitions i h r).sharp D live hne M hm⟩

lemma nonempty (axes : 2 ≤ J.card) : J.Nonempty :=
  Finset.card_pos.mp (by omega)

/-- Selmer comparison. Local conditions in degree one are encoded by local
coefficient changes (these always exist: `Condition.codes_nonempty`).

`Identifies`: evaluation on W_D of the Selmer group identifies it with
the kernel in meromorphic H¹ cut out by Laurent expansion with the
encoded coefficient changes. In particular this kernel is independent
of choices (`Identifies.independent`); the identification is natural
in coefficients (`Selmer.eval_natural`, `Identifies.natural`).
-/
theorem selmer
    (two : ⟨2, Nat.prime_two⟩ ∈ S) (live : (J : Set ℝ) ⊆ C.model.axes)
    (axes : 2 ≤ J.card)
    (M : FRep (GalS K S)) (hm : Admissible S M.obj)
    (u : Condition r M) (codes : u.Codes) :
    Identifies (Selmer.eval (geographic i h r) D J u) (test (u:=u) (geographic i h r) D J codes) :=
  comparison (A:=geographic i h r) (u:=u) codes (geographic_comparison i h r two D live (nonempty axes)) axes hm

variable {A : AV K} {p : Nat.Primes} (ready : Ready A p S)

/-- In particular, compare the classical p^n-Selmer group of A to the kernel
using local Kummer conditions. -/
theorem selmer_classical
    (live : (J : Set ℝ) ⊆ C.model.axes)
    (axes : 2 ≤ J.card)
    (n : ℕ) (codes : (ready.kummer n r).Codes) :
    Identifies (kummerEval (geographic i ready.unram r) D J ready n)
      (test (geographic i ready.unram r) D J codes) :=
  classical_comparison ready n
    (geographic_comparison i ready.unram r ready.two D live (nonempty axes)) axes codes

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Headline
