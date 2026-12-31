module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Playback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Chimes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Refrain
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Grain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sunup
import OAI.NumberTheory.Langlands.GenericCylinder

/-! From a singing recording to the calibrated shear chimes. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open CategoryTheory.Langlands
open FundamentalCurve WireSys Cyc FB Rack
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
variable {L : T.Lock} {d : Donor T.K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable [Subsingleton (Eval C)]
variable {V : TFun B.R.N (FB C)} {s : Still T.D.sub.sys V} {f : Cantata d V}
variable {r : Recording L (V.seq (genT C)).wireSys d.p}
variable [VelocityKit.{0}] [LMS.CompletionTheory.{0}]
variable [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [MarkGeoAPI.{0,0}]

theorem Plays.chimes (hr : r.Plays s f) (hf : Chorus d s f)
    (W : Set (BLine (K d.p)) → Gens (system C) (K d.p) → Prop)
    (o : ∀ U c, W U c → IsOpen U)
    (mark : ∀ U c, W U c → f.Refrain U c) :
    r.Chimes W := by
  refine Day.chimes ?_ (HasGrain.sprigs L (Grain.has L)) ?_
  · refine day r W o (fun z => (f.view z).comp (window hr.good)) (fun z => (hr.swing z).symm) ?_ ?_
    · intro Y k
      exact hf.jump (window hr.good k) ((T.atLevel_anti hr.good) k.property)
    · intro U c hw D hd od t ht Y k
      exact mark U c hw hd od ht (window hr.good k)
  · intro X hx
    change 0 < rk (⊤ : Sb (gen C (V X))) at hx
    rw [Sb.rk_top, len_gen] at hx
    exact ⟨_, hx, fun e => evlen_scalar e _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
