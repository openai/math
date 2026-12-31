module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Spinto
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bravo
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.SampleTour
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fork
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DeformProof
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RotatesProof
public import OAI.ArithmeticGeometry.Langlands.WindowDescentAPI.WindowDescent
public import OAI.NumberTheory.Langlands.Absorption
import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.PortraitMaker
import OAI.NumberTheory.Langlands.PortraitTrial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Unison
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.GigValid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttain
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullClear
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-! Final assembly at a prime, with inputs listed here. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

open EN ArithmeticIntersections Arith Meters FundamentalCurve LatticeModifications

variable [GenericKit.{0}] [VelocityKit.{0}] [HaveSun]
    {B : Base} [B.Valid] [Full B.R] [SlopeTensor B.R]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {d : Donor T.K} [(B.prime d.p).Central]
    {f : Festival B P R} [f.lift.Good] [f.sky.Good] [f.sky.Grouped]
    {s : SkySample (B.prime d.p) C}

open Mixed

variable [(s.projection.seq (genT C)).wireSys.Attained]

public theorem applause [Absorption T.K] [B.R.GroupingKit]
    [BoxBranchAPI] [EvalRank] [WindowDescentAPI]
    [Transverse.BaseStrongAPI] [HaveWindow] [TowerAPI] [LevelSourceAPI]
    [SingleLevelActionAPI] [ArtinLevelAPI] [GLift.CueAPI]
    [Rack.NatTransferWorks.{0,0}]
    [Recital.API] [ForkAPI] [CurtainAPI]
    {k : Spindle B.R} {l : Flow B k} {m : Marking B}
    (hk : k.Valid B.pal Set.univ 1) (hl : l.Good P) (hm : l.marking P ≤ m)
    (hf : f.Ready d.p) (hslot : ∀ b, (f.screen.slot b).Valid Set.univ Physical.rate b)
    (ha : s.Actual) (he : s.e = d.eval)
    (hu : (s.tour m).Valid)
    (hmo : ∀ {S U}, Guitar S U →
      (f.lift.vocal s).Motions (f.choir s.e) S U ((s.tour m).raw S U)) :
    ∃ t a, s.Portrays t ∧
      Bravo d f s.projection t a (s.tour m).mixer s.e (f.lift.vocal s) := by
  obtain ⟨t,ht⟩ := s.exists_portrait T
  let w : Gig d s.projection := ⟨(s.tour m).mixer,t⟩
  have hs : w.still.Staged d.eval := he ▸ ht.staged
  have v := check_valid w hs hu.mixer
  have univ : UniversalTransverse T.D.sub.sys.mass := by
    rw [show T.D.sub.sys.mass = len B.R.N from funext neutral_mass]
    exact (Transverse.BaseStrongAPI.strong B).universal
  have := T.complete.complete
  have : (T.atLevel d.joined).sys.Complete := by unfold Tower.atLevel; infer_instance
  have song := sing (rotates T f.lift) hf hslot ha ht v hu rfl hmo
  have sep := (song 1).1
  have r : w.Parade := {
    valid := v
    buffer := (WindowDescentAPI.common B).neutral
    transverse := univ.hasTransverse _ rfl
    indep := inferInstance
    resonant := resonant v ht hu rfl hk (ForkAPI.tuning hk) (hl.deforms hk hm)
    separates := sep
    staged := hs
    quiet := fun x h => (T.full_clear x).mp h
  }
  obtain ⟨a,music⟩ := CurtainAPI.encores r
  exact ⟨t,a,ht,{
    chorus := music.chorus
    rhythm := music.rhythm
    staged := hs
    mixer := hu.mixer
    refrain := music.refrain
    cantabile b := (song b).2 _ music.shows
    onto x := by
      obtain ⟨g,h,e⟩ := Absorption.inertia d x
      exact ⟨g,d.mem_good h,e⟩
    transverse := univ
    faithful n g hg h := sep n g hg fun _ _ x => h x
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
