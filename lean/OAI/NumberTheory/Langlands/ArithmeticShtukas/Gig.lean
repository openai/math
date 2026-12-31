module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AtLevel
public import OAI.NumberTheory.Langlands.Donor.Cyclo
public import OAI.NumberTheory.Langlands.WireSys.Image

/-!
# Samples for the horizontal system

At a donor `d`, we rotate samples by the image of `d.good`: effectively,
the image of inertia. Sample points interpolate the translates at all
`(1,g⁻¹)*F^k` with `g∈d.good`. For this, cuts are taken in the joined
horizontal level.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]

structure Gig (d : Donor T.K) (F : TFun B.R.N (FB C)) extends Mixer d.p C where
  still : Still T.D.sub.sys F

namespace Gig

variable {d : Donor T.K} {F : TFun B.R.N (FB C)} (w : Gig d F)

abbrev I (d : Donor T.K) := ℤ × d.good

def move (i : I d) : T.Z := (1,(i.2 : T.K)⁻¹) * d.F ^ i.1

def check : Soundcheck d.p (T.atLevel d.joined).sys F where
  toMixer := w.toMixer
  I := I d
  z i := Cyc.pow (d.chi i.2) (Cyc.base d.p i.1)
  still i := w.still.comp ((T.D.action.act (move i)).comp (T.atLevel d.joined).incl)

def rung (d : Donor T.K) (n : ℕ) : (T.atLevel d.joined).sys.Sub :=
  (T.atLevel d.joined).incl.comap (T.atLevel (d.rung n))

end Gig
end OAI.NumberTheory.Langlands.ArithmeticShtukas
