module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixRebase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Coherence

/-!
# Reduction transactions

Specialization for ordinary integral and finite frames. See
`reduceBase` and `redBase` (`Scalar.Rebase`) for readings and
compatibility with window growth, stacks, units, family evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory Log SharedCat

variable (R : Realization) [R.World]
variable {m n k : ℕ} [NeZero m] [NeZero n] [NeZero k]

abbrev reduceBase (m : ℕ) [NeZero m] : R.frame.Rebase (R.framem m) where
  F := R.reduceHom m
  ok := R.reduceHom_supported m
  eq := rfl

abbrev redBase (h : m ∣ n) : (R.framem n).Rebase (R.framem m) where
  F := R.redHom h
  ok := R.redHom_supported h
  eq := R.framem_baseChange h

variable {I : Type} [Finite I] [LinearOrder I]

abbrev reduceTxn (m : ℕ) [NeZero m] (B : AxBlock ℝ I) :
    Txn (Obj.change (R.reduceOver m B.s)) (TMap.id _)
      (R.frame.mat B) ((R.framem m).mat B) :=
  (R.reduceBase m).txn B

abbrev redTxn (h : m ∣ n) (B : AxBlock ℝ I) :
    Txn (Obj.change (R.redOver h B.s)) (TMap.id _)
      ((R.framem n).mat B) ((R.framem m).mat B) :=
  (R.redBase h).txn B

section
variable (B : AxBlock ℝ I)

theorem reduceTxn_trans (h : m ∣ n) (x : Pt (R.frame.mat B)) :
    (R.redTxn h B).pt ((R.reduceTxn n B).pt x) = (R.reduceTxn m B).pt x :=
  (R.reduceBase n).trans B (R.redBase h) (R.reduceBase m)
    (congrArg PlotHom.f (R.reduceHom_trans h)) x

theorem redTxn_refl (x : Pt ((R.framem m).mat B)) :
    (R.redTxn (dvd_refl m) B).pt x = x :=
  (R.redBase (dvd_refl m)).self B (congrArg PlotHom.f (R.redHom_refl m)) x

theorem redTxn_trans (h : m ∣ n) (g : k ∣ m) (x : Pt ((R.framem n).mat B)) :
    (R.redTxn g B).pt ((R.redTxn h B).pt x) = (R.redTxn (g.trans h) B).pt x :=
  (R.redBase h).trans B (R.redBase g) (R.redBase (g.trans h))
    (congrArg PlotHom.f (R.redHom_trans h g)) x
end

variable {ι : Type}

abbrev freduceTxn (m : ℕ) [NeZero m] (b : Budget ι) (B : ι → AxBlock ℝ I) :=
  (R.reduceBase m).ftxn b B

abbrev fredTxn (h : m ∣ n) (b : Budget ι) (B : ι → AxBlock ℝ I) :=
  (R.redBase h).ftxn b B

section
variable (b : Budget ι) (B : ι → AxBlock ℝ I)

theorem freduceTxn_trans (h : m ∣ n) (x : Pt (R.frame.fmat b B)) :
    (R.fredTxn h b B).pt ((R.freduceTxn n b B).pt x) = (R.freduceTxn m b B).pt x :=
  (R.reduceBase n).ftrans b B (R.redBase h) (R.reduceBase m)
    (congrArg PlotHom.f (R.reduceHom_trans h)) x

theorem fredTxn_refl (x : Pt ((R.framem m).fmat b B)) :
    (R.fredTxn (dvd_refl m) b B).pt x = x :=
  (R.redBase (dvd_refl m)).fself b B (congrArg PlotHom.f (R.redHom_refl m)) x

theorem fredTxn_trans (h : m ∣ n) (g : k ∣ m) (x : Pt ((R.framem n).fmat b B)) :
    (R.fredTxn g b B).pt ((R.fredTxn h b B).pt x) = (R.fredTxn (g.trans h) b B).pt x :=
  (R.redBase h).ftrans b B (R.redBase g) (R.redBase (g.trans h))
    (congrArg PlotHom.f (R.redHom_trans h g)) x
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
