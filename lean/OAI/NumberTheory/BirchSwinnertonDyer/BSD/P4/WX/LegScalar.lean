module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PullSheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MatrixFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Plain.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rendering

/-!
# Scalar comparison

At the trivial slice, `scalar` compares with the original scalar sheaf.
Its sensor formula is `scan_scalar`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C)

/-- Original arithmetic matrix sheaf of the scalar word. -/
abbrev scalarMat : Room C.R W.B (.ord W.b W.I) :=
  Plain C.R W.b W.B

private noncomputable opaque scalarSeal :
    {f : PullSheet (LegTwist.slice 0)
         (Plain C.R W.b W.B) (W.XG (.clear _) (fun _ => 1)) //
      ∀ (s : W.Probe) (x : Pt (Plain C.R W.b W.B)),
        ((W.scan (ModelPlan.Valid.one W.b W.allows)).test s).pt (f.pt x) =
          s.scalarTest.pt x} := by
  exact W.scalarFolded

/-- Comparison of the scalar word with the original arithmetic matrix sheaf,
on ordinary (leg-free) twists. -/
noncomputable def scalar :
    PullSheet (LegTwist.slice 0) W.scalarMat (W.XG (.clear _) (fun _ => 1)) := W.scalarSeal.val

theorem scan_scalar (s : W.Probe) (x : Pt W.scalarMat) :
    ((W.scan (ModelPlan.Valid.one W.b W.allows)).test s).pt (W.scalar.pt x) =
      s.scalarTest.pt x :=
  W.scalarSeal.property s x

attribute [local instance] Vec.pushId

theorem push_scalar (s : W.Probe) :
    (Plain.scan C.R W.b W.B).Push (W.scan (ModelPlan.Valid.one W.b W.allows))
      W.scalar.txn s s (.id _) where
  rays := LegTwist.slice_rays _ 0
  rays' := .id _
  pt x := by rw [PullSheet.txn_pt, Txn.pt_id]; exact W.scan_scalar s x

variable (g : Glass C.R)

/-- Coefficient change version. -/
abbrev scalarG :
    PullSheet (LegTwist.slice 0)
      ((Sh.push (g.change W)).obj W.scalarMat)
      (W.XG g (fun _ => 1)) :=
  (W.scalar.push _).post (eqToIso (W.XG_trans (.clear _) g _).symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
