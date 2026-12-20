module
public import OAI.NumberTheory.BSD.RADCOM.C02.Productive
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Stage
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.MapsHN
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Fields
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Price
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Params
public import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Link
public import OAI.NumberTheory.HeckeWeil.G.Refraction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open Filter OAI.NumberTheory.HeckeWeil AR G

structure Engine where
  field : NF
  stage : Stage (Tape.weight field)

/-- The same separator threshold `D₀` for all engines we use. -/
structure Engine.Ok (s : Engine) (D₀ : ℕ → ℕ) : Prop where
  field : Tape.FieldOK s.field
  refined : s.stage.Refined
  productive : C02.Productive s.field (fun v x => ‖v.2 x‖) (fun _ => True) D₀ s.stage
  book : s.stage.Paged

/-- First system, with an engine over the same field. -/
structure Cart where
  T : First
  stage : Stage (Tape.weight T.big)

abbrev Cart.engine (c : Cart) : Engine := ⟨c.T.big, c.stage⟩

variable [RecognitionAPI.{1}]

/-- Tapes admit lifts into engine arithmetic, at total rank one. -/
def Cart.Joint (c : Cart) (w : ℝ) : Prop :=
  ∀ d, total (c.T.arith d w).L = 1 →
    ∃ (r : c.stage.F) (G : (c.T.arith d w).X → (c.stage.arch r).X),
      Find.IsLink _ _ G ∧ (c.T.arith d w).MapsHN (c.stage.arch r) G

structure Cart.Ready (c : Cart) (C : ℝ) (E : Curve) (g R W n : ℕ) : Prop where
  valid : c.T.Valid
  price : c.T.Price C
  joint : c.Joint W
  copies : ∃ copies : ℕ, 0 < copies ∧ ∀ i,
    c.T.M.val i = (Tape.n i * R)^g * W * Module.finrank ℚ c.T.K * copies
  field : c.T.K = E.packetField (Find.torStage g n)

/-- Uniform price and threshold; simultaneous engines. -/
class Company [RecognitionAPI.{1}] : Prop where
  group :
    ∃ (C : ℝ) (D₀ : ℕ → ℕ), 0 < C ∧
    ∀ (s : Finset Curve), s.Nonempty → ∀ (g R W : ℕ), 0 < R → 0 < W →
      ∃ e : ℕ → Engine, (∀ n, (e n).Ok D₀) ∧
        Tendsto (fun n => (e n).field) atTop atTop ∧
        ∀ E ∈ s, ∃ c : ℕ → Cart, (fun n => (c n).engine) = e ∧
          ∀ n, (c n).Ready C E g R W n

end OAI.NumberTheory.BSD.RADCOM.C04.Join
