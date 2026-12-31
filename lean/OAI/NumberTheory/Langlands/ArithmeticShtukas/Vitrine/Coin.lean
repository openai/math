module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.Weight
public import OAI.NumberTheory.Langlands.Low.Plus.PlusPack
import OAI.NumberTheory.Langlands.UFrame.SpoolMap

/-!
# Unit identification for slot batteries, even on pre-repetition neutrals
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

open ArithmeticIntersections Arith Low

variable [Transverse.BaseStrongAPI] [LargeBatteryAPI] (B : Base) [B.Valid] [B.R.NeutralTensor]
    {Ω : Store.{0}} {D : ChartBook Ω} {M : PackOn D B.R.N} {I : Type} (U : UFrame I)

local notation "s" => SpoolData.length B.R.N
local notation "R" => U.spool fun _ => s

/-- The battery even as object pre-repetition; a sequence of neutrals. -/
def coin (p : M.Small (len B.R.N)) (j : (Plus.book U D).Chart) : R :=
  ⟨fun i => M.bat (j i), 1, .of_forall fun _ => (p _).le⟩

theorem coin_bank (p : M.Small (len B.R.N)) (h : M.Rich (len B.R.N))
    {b} (hb : (U.store fun _ => Ω).Bank b)
    {K : Type} [Countable K] (J : K → (Plus.book U D).Chart) :
    ∃ j, (Plus.book U D).loc j ≤ b ∧ ∀ k,
      Nonempty (IsoA (coin B U p j ⊗ₒ coin B U p (J k)) (coin B U p j ⊗ₒ tUnit R)) := by
  obtain ⟨b,rfl⟩ := U.cls_surjective b
  have ex i : ∃ j, (Ω.Bank (b i) → D.loc j ≤ b i) ∧ ∀ k,
      Nonempty (IsoA (M.bat j ⊗ₒ M.bat (J k i)) (M.bat j ⊗ₒ tUnit _)) := by
    have a := fun r hr => Weight.neutral B M h (b := r) hr
      (fun k => M.bat (J k i)) (fun _ => tUnit _) fun k => by rw [len_tUnit]; exact p _
    by_cases h : Ω.Bank (b i)
    · obtain ⟨j,l,t⟩ := a _ h
      exact ⟨j,fun _ => l,t⟩
    · obtain ⟨j,-,t⟩ := a _ Ω.bank_top
      exact ⟨j,fun e => (h e).elim,t⟩
  choose j l t using ex
  exact ⟨j,(U.cls_le ..).mpr (((U.store_bank _ b).mp hb).mono l),
    fun k => ⟨U.spoolIso _ _ _ fun i => (t i k).some⟩⟩

omit [B.Valid] [Transverse.BaseStrongAPI] [LargeBatteryAPI] in
theorem coin_spent (p : M.Small (len B.R.N)) (j : (Plus.book U D).Chart)
    {C : Ac.{0}} [Tensor C] {G : TFun R C} (l : Plus.Local G) :
    Plus.adapter G (coin B U p j) = (Plus.pack l p).bat j :=
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
