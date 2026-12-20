module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.CalPair
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs

/-!
# Calibration rules

* The two pure entries, PSD.
* Extend calibration from legal trial widths.
* Specialization and evaluated charge for a row annihilating at a given phase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseV

open MeasureTheory
open scoped Quaternion

section

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
  {P : GoodSet} [W.RRegular P] {G : QGroup}
  (v : PhaseV T W P G) (Y : Tests T W.N) (y : Finset ℕ) (c : ℝ)

/-- Cross formula at trial widths only. -/
structure TrialCalibration : Prop where
  cross {B i j e l A U} (pair : CalPair y B i j e l A)
    (q : Trials.Width) (trial : q.Legal B e l)
    (a : A.diagonal i = q.a) (b : A.diagonal j = q.c)
    (hU : MeasurableSet U) (w : ℝ) :
    v.calGram Y B w i j e l U A i j =
      (c * ∏ k ∈ y.erase i, A.diagonal k) •
        ∫ x in (B.profile.piece U).hypo, Trials.D e l (x.1.t,x.2) • x.1.s ∂v.intensity.μ

variable (B : Box) (w : ℝ) (i j : ℕ) (e l : ℝ) (U : Set (Z G)) (A : HMat ℕ)

structure PureEntries : Prop where
  psd : 0 ≤ v.calGram Y B w i j e l U A
  left : (v.calGram Y B w i j e l U A).diagonal i =
    (c * ∏ k ∈ y.erase i, A.diagonal k) *
      ∫ x in (B.profile.piece U).hypo, x.1.R * Trials.D e l (x.1.t,x.2) ∂v.intensity.μ
  right : (v.calGram Y B w i j e l U A).diagonal j =
    (c * ∏ k ∈ y.erase i, A.diagonal k) *
      ∫ x in (B.profile.piece U).hypo, Trials.D e l (x.1.t,x.2) ∂v.intensity.μ

variable (p : Nat.Primes) (d : ℝ)

abbrev calSpec : Pen T W.C :=
  (v.calSlot B w i j e l).specQ (W.place p) d (v.calKer B w i j e l U)

variable [EvalTheory]

structure LocalCalibration : Prop where
  pec : (v.slot {j} B w).SpecPEC (v.calSlot B w i j e l).dom
    (v.calKer B w i j e l U) (W.place p) d
  scale (ω : (W.place p).Ev) :
    (v.calSpec B w i j e l U p d).gram Y.c ω.len.obj A =
      d • v.calGram Y B w i j e l U A
  charge (ω : (W.place p).Ev) (s : ℍ) (ε : ℝ)
    (h : ∀ z ∈ B.strip, z ∈ U → dist z.s s ≤ ε) :
    ((v.calSpec B w i j e l U p d).gram Y.c ω.len.obj A).quad
        (QMat.unitRow i - QMat.scalar s * QMat.unitRow j).adj ≤
      (d * (c * ∏ k ∈ y.erase i, A.diagonal k) * (e / B.nuLo)) *
        ε ^ 2 * v.intensity.m (B.profile.piece U)

end

class CalibrationTheory : Prop where
  entries {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {G} {v : PhaseV T W P G} {y c K} {Y : Tests T W.N}
    (hv : v.Valid y c K) (hm : v.Masks y) (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good)
    {B i j e l A U} (pair : CalPair y B i j e l A)
    (hU : MeasurableSet U) (w : ℝ) :
    v.PureEntries Y y c B w i j e l U A
  extend {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {G} {v : PhaseV T W P G} {y c K} {Y : Tests T W.N}
    (hv : v.Valid y c K) (hm : v.Masks y) (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good)
    (cal : v.TrialCalibration Y y c) :
    v.Calibration Y y c
  loc [EvalTheory] {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.TorComplete] {P : GoodSet} [W.RRegular P]
    {G} {v : PhaseV T W P G} {y c K} {Y : Tests T W.N}
    (hv : v.Local y c K) (hm : v.Masks y) (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good)
    (cal : v.Calibration Y y c)
    {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
    {B i j e l A U} (pair : CalPair y B i j e l A)
    (hU : MeasurableSet U) (w : ℝ) :
    v.LocalCalibration Y y c B w i j e l U A p d

end OAI.NumberTheory.BSD.RADCOM.PhaseV
