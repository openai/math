module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns.ColumnBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Crystal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StoreLaws

/-!
# Integral jet coordinates at almost all primes

By crystalline integral comparison on simple beads, then packing,
then passage to the Lie quotient.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Filter

section
variable {C : Context} (P : Pool C) {V : Primary} {p : Nat.Primes}
  {b : Basis V.obj.ι ℚ_[p] (V.dR p)}

theorem crystal (hb : V.CrystalBasis b) :
    (P.jetD V p).IntegralAt (C.R.fi p) b ∧
    (P.jetN V p).IntegralAt (C.R.fi p) b.dualBasis := by
  have h n := (P.trial n).crystal hb (show 1 ≤ (p : ℕ) from p.prop.pos)
  exact ⟨⟨fun i => ((P.has_jetD V p).col _).over_fi (fun n => (h n).1.col i),
      fun i => ((P.has_jetD V p).row _).over_fi (fun n => (h n).1.row i)⟩,
    ⟨fun i => ((P.has_jetN V p).col _).over_fi (fun n => (h n).2.col i),
      fun i => ((P.has_jetN V p).row _).over_fi (fun n => (h n).2.row i)⟩⟩

theorem crystal_J (hb : V.CrystalBasis b) {κ : Type}
    (c : Basis κ ℚ_[p] (V.tangent p))
    (hc : ∀ j, ∃ i, V.tan p (b i) = c j)
    (ht : ∀ i, V.tan p (b i) = 0 ∨ ∃ j, V.tan p (b i) = c j) :
    (P.jetJ V p).IntegralAt (C.R.fi p) c := by
  classical
  refine (P.crystal hb).1.quotient (V.tan p) _ c hc ?_
    (p := (P.projJ V).finite p) (r := (P.incJ V).finite p)
    ?_ (fun _ _ => C.R.af_aAQ_mem p _) (fun _ _ => C.R.af_aAQ_mem p _)
    (P.jetD_projJ V p)
  · intro j i
    rcases ht i with h|⟨k,h⟩
    · simp [h]
    · by_cases h' : k = j <;> simp [h,h']
  let F := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp,incJ_projJ,F.map_id]
  rfl

end

variable (C : Context) (V : Primary)

theorem stored_jetD :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℚ_[p] (V.dR p)),
        (∀ i, V.Stored (b i)) ∧
        ∀ P : Pool C, (P.jetD V p).IntegralAt (C.R.fi p) b := by
  filter_upwards [V.eventually_crystalBasis] with p hp
  obtain ⟨b,hb⟩ := hp
  exact ⟨_, inferInstance, b, hb.stored, fun P => (P.crystal hb).1⟩

theorem integral_jetD :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℚ_[p] (V.dR p)),
        ∀ P : Pool C, (P.jetD V p).IntegralAt (C.R.fi p) b := by
  filter_upwards [stored_jetD C V] with p hp
  obtain ⟨ι,i,b,_,h⟩ := hp
  exact ⟨ι,i,b,h⟩

theorem integral_jetJ :
    ∀ᶠ p : Nat.Primes in cofinite,
      ∀ {κ : Type} [Fintype κ] (_ : Basis κ ℚ_[p] (V.tangent p)),
        ∃ b : Basis κ ℚ_[p] (V.tangent p),
          ∀ P : Pool C, (P.jetJ V p).IntegralAt (C.R.fi p) b := by
  filter_upwards [V.eventually_crystalBasis] with p hp
  obtain ⟨b,hb⟩ := hp
  intro κ _ e
  obtain ⟨c,hc,ht⟩ := hb.quotient e
  exact ⟨c, fun P => P.crystal_J hb c hc ht⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
