module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Picker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial.Embark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Stencil.Stencil


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest
open P4 Raw Recovery Filter

variable {C : Context}

private lemma Trial.rise (T : Trial C) (sol : Recovery.Results C)
    (h : Recovery.Ready C T.J) : T.Standing where
  h0 M v := (sol.low T.D h M v).1
  h1 M v := (sol.low T.D h M v).2
  fin M hm := sol.finite_u T.D h M hm
  iso v := (sol.low_two T.D T.J _ (primary_mu₁ T.two T.two) h v).2.1
  dyad := sol.dyad_T T.D h T.two

/-- The bound for any ready block, standard sheet.
S is any finite set containing both primes. -/
public theorem spill (sol : Recovery.Results C)
    {J} (r : Recovery.Ready C J) (S : Finset Nat.Primes)
    {p : Nat.Primes} (h : dyad ∈ S) (hp : p ∈ S) (neq : p ≠ dyad)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, (rational S).T (Sheet.base C) J (muPower hp n) <
      (S.card + ε) * Real.log (p.val ^ n : ℕ) := by
  have odd : 2 < p.val := lt_of_le_of_ne p.property.two_le (fun e => neq (Subtype.ext e.symm))
  let T : Trial C :=
    ⟨⟨J,r.live,(show 3 ≤ 5 by decide).trans r.size⟩,S,h,Stencil.plan S⟩
  obtain ⟨u,eff⟩ := Stencil.effaces S h hp odd
  let t : T.Starter := Stencil.stamp S h 1
  have s := T.rise sol r
  have ok := T.success s
  exact T.spill s ok (T.winning ok) t p hp u (fun n => ⟨Stencil.stamp S hp n,eff n⟩) pos

public theorem finish (C : Context) : Challenge C := by
  intro sol p neq ε pos
  obtain ⟨J,live,card⟩ := C.model.infinite_axes.exists_subset_card_eq 5
  have r : Recovery.Ready C J := ⟨live,card.ge⟩
  let S : Finset Nat.Primes := {p,dyad}
  have h : dyad ∈ S := by simp [S]
  have hp : p ∈ S := by simp [S]
  obtain ⟨n,big,bound⟩ :=
    ((eventually_gt_atTop 0).and (spill sol r S h hp neq pos)).exists
  exact ⟨S,Sheet.base C,J,n,hp,h,r,big,bound.le⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest
