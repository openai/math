module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.SWallet

/-!
# Fixed setting

A reference basin, primary, guarded closed punctures and new prime p.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open _root_.CategoryTheory CategoryTheory P4

structure Setting where
  B : Basin
  S : Finset Nat.Primes
  hs : Guarded S
  p : Nat.Primes
  hp : p ∉ S
  Y : Primary
  hy : Entry S Y
  /-- Reference axis for the increment (free to vary). -/
  spare : ℝ
  spare_live : spare ∈ B.model.axes
  spare_fresh : spare ∉ Set.range B.axis

namespace Setting

variable (s : Setting)

abbrev R := s.B.R
abbrev W := s.R.W
abbrev A := Wallet s.W
abbrev SA := SWallet s.B
abbrev report : s.SA ⥤ s.A := SWallet.free s.B
abbrev J := s.Y.obj ⟶ s.Y.obj

theorem spare_ne (n : ℕ) : s.spare ≠ s.B.axis n :=
  fun e => s.spare_fresh ⟨_,e.symm⟩

lemma good : s.Y.obj.GoodAt s.p := s.hy _ s.hp

abbrev S' := insert s.p s.S

lemma subset : (s.S : Set Nat.Primes) ⊆ s.S' := Finset.subset_insert ..

lemma hs' : Guarded s.S' := s.hs.subset s.subset
lemma hy' : Entry s.S' s.Y := s.hy.subset s.subset

lemma large : T₀ ^ 2 < Real.log s.p := s.hs _ s.hp

@[instance_reducible] def k : Schedule ℝ where
  o := s.spare
  l := Real.log s.p
  big := by nlinarith [s.large,T₀_large]
  axes := s.B.model.axes
  has := s.spare_live
  another := ⟨s.B.axis 0,s.B.live 0,(s.spare_ne 0).symm⟩
  span := 5 * T₀
  roomy := by linarith [T₀_large]
  margin := by nlinarith [s.large,T₀_large]

abbrev SeatPlan := Keys s.k s.SA s.J

end Setting

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
