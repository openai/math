module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawCoherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.Reduction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Evaluate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Apply

/-!
# Matrix evaluation at finite level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive Log

variable (R : Realization)

/-- Evaluation at finite level on arbitrary matrices. -/
abbrev evalMod (m : ℕ) : Raw (End (R.Wmod m)) ⥤ R.sat.RAb :=
  Raw.evaluate _

/-- Evaluation at finite level on matrices over a subring. -/
abbrev read (m : ℕ) (S : Subring (End (R.Wmod m))) : RawOver S ⥤ R.sat.RAb :=
  RawOver.evaluate S

/-- Evaluation at finite level on the abelian envelope. -/
abbrev apply (m : ℕ) (S : Subring (End (R.Wmod m))) : Obj (RawOver S) ⥤ R.sat.RAb :=
  R.sat.apply (R.read m S)

abbrev applyReps (m : ℕ) (S : Subring (End (R.Wmod m))) :
    reps _ ⋙ R.apply m S ≅ R.read m S :=
  R.sat.applyReps _


open SharedCat.Adic
open Raw.Frame

variable {m n : ℕ} (h : m ∣ n)

theorem isReduction_trans : IsReduction m (R.trans h) :=
  (P3.CoeffMod.isReduction_cast h).map R.coeff

theorem flatRed_trans [NeZero n] (k : ℕ) (he : n = k * m) :
    FlatRed m k (R.trans h) := by
  obtain ⟨hk, hm⟩ := mul_ne_zero_iff.mp (he ▸ NeZero.ne n : k * m ≠ 0)
  exact (P3.CoeffMod.flatRed_cast h k he hk hm).map R.coeff

section Raw

variable (X : Raw (End (R.Wmod n)))

abbrev redFrame : Raw.Frame (R.red h) X :=
  restrict (R.red h) (Raw.evaluateFrame _)

theorem compatible_redFrame :
    Compatible (RingHom.id _) (R.red h) X (R.trans h) :=
  fun _ _ => (R.trans_red h _).symm

/-- Coefficient reduction for evaluations on arbitrary matrices. -/
def evalTrans :
    R.evalMod n ⟶ Raw.baseChange (R.red h) ⋙ R.evalMod m :=
  natTrans Raw.evaluateFrame (R.redFrame h) (R.trans h) (fun _ => (R.trans_red h _).symm)

theorem isReduction_evalTrans : IsReduction m ((R.evalTrans h).app X) :=
  (R.isReduction_trans h).transport (Raw.evaluateFrame X) (R.redFrame h X)
    (R.compatible_redFrame h X)

theorem flatRed_evalTrans [NeZero n] (k : ℕ) (he : n = k * m) :
    FlatRed m k ((R.evalTrans h).app X) :=
  (R.flatRed_trans h k he).transport (Raw.evaluateFrame X) (R.redFrame h X)
    (R.compatible_redFrame h X)

end Raw

variable {S : Subring (End (R.Wmod n))} {T : Subring (End (R.Wmod m))}
    (hS : ∀ x ∈ S, R.red h x ∈ T)

/-- Coefficient reduction for evaluations on matrices over a subring. -/
def readTrans :
    R.read n S ⟶ RawOver.baseChange (R.red h) hS ⋙ R.read m T :=
  Functor.whiskerLeft (RawOver.forget S) (R.evalTrans h)

/-- Coefficient reduction arrow applied on the abelian envelope.
In general it exhibits actual reduction **only on represented matrices**. -/
def applyTrans :
    R.apply n S ⟶ Obj.change (RawOver.baseChange (R.red h) hS) ⋙ R.apply m T :=
  R.sat.applyMap (R.readTrans h hS)

variable (X : RawOver S)

theorem isReduction_readTrans : IsReduction m ((R.readTrans h hS).app X) :=
  R.isReduction_evalTrans h X.raw

theorem flatRed_readTrans [NeZero n] (k : ℕ) (he : n = k * m) :
    FlatRed m k ((R.readTrans h hS).app X) :=
  R.flatRed_evalTrans h X.raw k he

@[reassoc]
theorem applyTrans_reps :
    (R.applyTrans h hS).app ((reps _).obj X) ≫
      (R.applyReps m T).hom.app ((RawOver.baseChange (R.red h) hS).obj X) =
    (R.applyReps n S).hom.app X ≫ (R.readTrans h hS).app X :=
  R.sat.applyMap_reps (R.readTrans h hS) X


@[reassoc]
theorem applyTrans_reps_inv :
    (R.applyReps n S).inv.app X ≫ (R.applyTrans h hS).app ((reps _).obj X) =
    (R.readTrans h hS).app X ≫
      (R.applyReps m T).inv.app ((RawOver.baseChange (R.red h) hS).obj X) := by
  let a := (R.applyReps n S).app X
  let b := (R.applyReps m T).app ((RawOver.baseChange (R.red h) hS).obj X)
  exact a.inv_comp_eq.mpr ((b.eq_comp_inv.mpr (R.applyTrans_reps h hS X)).trans
    (Category.assoc _ _ _))

theorem isReduction_applyTrans : IsReduction m ((R.applyTrans h hS).app ((reps _).obj X)) :=
  (R.isReduction_readTrans h hS X).of_iso ((R.applyReps n S).app X).symm
    ((R.applyReps m T).app ((RawOver.baseChange (R.red h) hS).obj X)).symm
    (R.applyTrans_reps_inv h hS X)

theorem flatRed_applyTrans [NeZero n] (k : ℕ) (he : n = k * m) :
    FlatRed m k ((R.applyTrans h hS).app ((reps _).obj X)) :=
  (R.flatRed_readTrans h hS X k he).of_iso ((R.applyReps n S).app X).symm
    ((R.applyReps m T).app ((RawOver.baseChange (R.red h) hS).obj X)).symm
    (R.applyTrans_reps_inv h hS X)


theorem isReduction_applyTrans_of_rep {A : Obj (RawOver S)} (hA : (reps _).essImage A) :
    IsReduction m ((R.applyTrans h hS).app A) := by
  obtain ⟨B, ⟨e⟩⟩ := hA
  exact (R.isReduction_applyTrans h hS B).of_iso
    ((R.apply n S).mapIso e)
    ((Obj.change (RawOver.baseChange (R.red h) hS) ⋙ R.apply m T).mapIso e)
    ((R.applyTrans h hS).naturality _)

theorem flatRed_applyTrans_of_rep [NeZero n]
    {A : Obj (RawOver S)} (hA : (reps _).essImage A) (k : ℕ) (he : n = k * m) :
    FlatRed m k ((R.applyTrans h hS).app A) := by
  obtain ⟨B, ⟨e⟩⟩ := hA
  exact (R.flatRed_applyTrans h hS B k he).of_iso
    ((R.apply n S).mapIso e)
    ((Obj.change (RawOver.baseChange (R.red h) hS) ⋙ R.apply m T).mapIso e)
    ((R.applyTrans h hS).naturality _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
