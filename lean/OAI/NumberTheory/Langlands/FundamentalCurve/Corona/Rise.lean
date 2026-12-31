module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Zenith
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotConclusion.SlotConclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup.SetupHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight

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


variable [T2Space G] [SecondCountableTopology G] [OptimizationAPI]
variable {m : PrimeMotion P G}

omit [Division] in
lemma dawn [Jet.SetupAPI] (hs : s.Valid) (ph : l.Phase m) (full : t.Full) :
    Dawn l m.sample s where
  valid := hs
  scales := ((ph.slotSetup full).heightSetup hs false (by simp)).scales
  setup := ph.slotSetup full
  slot _ _ h b := ⟨ph.firm h, .inr b⟩

lemma rise [Division.Laws] [PencilExtension.{0}] [API] [HeightAPI]
    (sc : SlotConclusion)
    (hs : s.Valid) (ph : l.Phase m) (full : t.Full)
    (form : R.FormComplete) :
    Zenith l m.sample s := by
  have hf : true = true → R.FormComplete := fun _ => form
  have d := dawn hs ph full
  have ht := d.setup.heightSetup hs true hf
  have facts := API.apogee d.setup
  refine ⟨stage m.sample true, _, actual m.sample.D s true, d,
    ⟨actual_good ht, actual_total ht, m.unitary_heightRep s true⟩, facts.valid hf, ?_⟩
  intro w f reg short
  obtain ⟨ok,h,_⟩ := (sc full ph hs true hf).2.2 f reg short w
  exact ⟨_, facts.actual hf ok, Heat.actual h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
