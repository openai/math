module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Mask
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Const
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Cell
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Neutral

/-!
# Calibration with masks

Formula for the mixed entry of the rank Gram matrix of an identity cone
intersected with any mask. Nat residue conditions reserve enough fresh axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open Cones Sheet MeasureTheory

/-- Where we calibrate. -/
structure CalPair (y : Finset ℕ) (B : Box) (i j : ℕ)
    (e l : ℝ) (A : HMat ℕ) : Prop where
  mem : i ∈ y
  fresh : j ∉ y
  mod : j % 8 = 0
  nonneg : 0 ≤ e
  slope : B.nuHi ≤ l
  dp : A.DP (y ∪ {j})
  small : ∀ t ∈ B.cc, e < cap (A.diagonal i) (A.diagonal j) t

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {Ps : GoodSet} [W.RRegular Ps] {G : QGroup}
  (v : PhaseV T W Ps G)

/-- Quotient for calibration. -/
abbrev calQ (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (m : Set (Z G)) : Pen T W.G :=
  v.eventQOn {j} B w (.one i j) (.coneConst {i} e l) (v.maskKer {j} B w m)

/-- Its Gram, using the specified tests (in the neutral category,
pushed to generic). -/
abbrev calGram (Y : Tests T W.N) (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ)
    (m : Set (Z G)) (A : HMat ℕ) : HMat ℕ :=
  (v.calQ B w i j e l m).gram Y.g Ob.rk A

structure Calibration (Y : Tests T W.N) (y : Finset ℕ) (c : ℝ) : Prop where
  cross {B i j e l A m} (p : CalPair y B i j e l A) (hm : MeasurableSet m) (w : ℝ) :
    v.calGram Y B w i j e l m A i j =
      (c * ∏ k ∈ y.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece m).hypo, Trials.D e l (x.1.t,x.2) • x.1.s ∂v.intensity.μ

end OAI.NumberTheory.BSD.RADCOM.PhaseV
