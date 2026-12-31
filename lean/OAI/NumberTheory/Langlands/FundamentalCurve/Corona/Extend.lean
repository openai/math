module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Rise
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CoreAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleCarries

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division]
open Extension Transform.Apogee

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {s : Scalar R} {l : t.Label G} {a : Sample P G}


variable [Division.Laws] [PencilExtension.{0}] [API] [HeightAPI]
variable [TapeMap.PhaseAPI] [TapeMap.CoreMapAPI] [OptimizationAPI]

variable [T2Space G] [SecondCountableTopology G]

theorem extend {m : PrimeMotion P G} (sc : SlotConclusion)
    (hs : s.Valid) (ph : l.Phase m) (full : t.Full)
    {S : Arith} [Ambient S] {Q : PrimePlaces S} {g : Map R S}
    (conn : g.Matches P Q t.uses) (form : S.FormComplete) :
    ∃ (b : Sample Q G) (r : Scalar S), High l m.sample s g b r := by
  let r : Scalar S := fun z => g.cT.mapUnit (s z)
  have vr : r.Valid :=
    { add := fun x y => (congrArg g.cT.mapUnit (hs.add x y)).trans (g.cT.mapUnit_add ..)
      mul := fun x y => (congrArg g.cT.mapUnit (hs.mul x y)).trans (g.cT.mapUnit_seq ..)
      one := (congrArg g.cT.mapUnit hs.one).trans g.cT.mapUnit_aid }
  have ph' := TapeMap.PhaseAPI.phase_map conn ph
  have full' := TapeMap.TapeAPI.full_map conn full
  have h := ph.slotSetup full
  have h' := ph'.slotSetup full'
  refine ⟨(m.extend g Q).sample, r, conn, ?_, fun _ => rfl,
    fun _ => (TapeMap.LabelAPI.map conn h.tape h.label).regular,
    rise sc vr ph' full' form⟩
  apply h.good.optimizerLaws.toAction.carries h'.good.optimizerLaws.toAction
  intro A F hF
  rw [m.sample_extend]
  have conn' : g.Matches P Q m.sample.uses := by
    rw [m.sample_uses]
    exact conn.mono ph.subset
  exact TapeMap.CoreMapAPI.family conn' hF

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
