module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Defs

/-!
# Tasks for profile pixel calibration
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn

class DawnTheory : Prop where
  law {b : Bank} (x : Target b) : x.Law

namespace Target

open Sheet Cones

variable {b : Bank} (x : Target b)

/-- Event tail and profile laws. -/
structure Form : Prop where
  fine : x.F.Fine
  supp : x.F.supp = x.axes
  dom : x.F.dom = x.tail
  pixel : Pixel x.F x.X x.l x.r
  dp {a c : HMat ℕ} : a.DP b.y → c.DP x.z →
    x.X (a+c) = ((b.v.loom a c).net b.B b.w).event b.B x.p x.ev

/-- Compare a paired system to the unary system with no offset. -/
def ComparesTo (u : Target b) (a : HMat ℕ) : Prop :=
  ∃ S c D e w,
    Compare u.F u.X u.l u.r S x.F x.X x.l x.r c D e ∧
    w ∈ D ∧ w + c = a ∧ u.Spot w

end Target

class FormTheory : Prop where
  form {b : Bank} (x : Target b) : x.Form

class ComparisonTheory : Prop where
  compares {b : Bank} (x : Target b) {i j a} (p : x.Pair i j)
    (s : x.Spot a) (off : ∃ t, ∀ g, x.p.tag i g = g + t) :
    ∃ u : Target b, u.z = {j} ∧ u.p = .one i j ∧ x.ComparesTo u a

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn
