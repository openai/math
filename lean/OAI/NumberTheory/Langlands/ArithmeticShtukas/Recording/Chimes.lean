module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.Chime.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Sustain
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
Existence of probes across a recording.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands
open BLine Cyc FB Filter FundamentalCurve Hum
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] {L : T.Lock}
variable [GenericKit.{0}] [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
variable {p : ℕ} [Fact p.Prime]
variable {g : TFun B.R.N (FB C)}

namespace Recording
variable (r : Recording L (g.seq (genT C)).wireSys p)
variable (W : Set (BLine (K p)) → Rack.Gens (system C) (K p) → Prop)

def Chimes : Prop :=
  ∀ {X} (ha : Active (g X)) (x : (L.prod Bool).Flag X) (ε : ℝ), 0 < ε →
    ∃ χ : Chime W ha.row,
      (∀ n f, r.Drop n f → χ.Cross ε (lagPt p n).val (f.flag x)) ∧
      ∀ᶠ z in residual (Pt p), χ.Cross ε z.val (r.duo.flag x z)

end Recording
end OAI.NumberTheory.Langlands.ArithmeticShtukas
