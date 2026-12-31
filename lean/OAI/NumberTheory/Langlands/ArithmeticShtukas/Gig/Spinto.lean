module

public import OAI.NumberTheory.Langlands.GenericCylinder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Curtain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.API
public import OAI.NumberTheory.Langlands.LatticeModifications.SkySample.Portrays.PortraitHears
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.Soloist
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Stage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.SampleRay
import OAI.NumberTheory.Langlands.MultiPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGoodPull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.GroupedPull

/-! Horizontal arithmetic sun supplies the sampling hypothesis for cyclotomic rows. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open CategoryTheory.Langlands

open EN ArithmeticIntersections Arith Meters FundamentalCurve LatticeModifications

variable [GenericKit.{0}] [VelocityKit.{0}] [HaveSun]
    {B : Base} [B.Valid] [Full B.R] [SlopeTensor B.R]
    {T : Tower B}
    {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {d : Donor T.K} [(B.prime d.p).Central]
    {f : Festival B P R} [f.lift.Good] [f.sky.Good] [f.sky.Grouped]
    {s : SkySample (B.prime d.p) C}
    {w : Gig d s.projection}

omit [VelocityKit.{0}] [B.Valid] in
private lemma separates (h : Recital.Separates w.stems) : w.Separates := by
  intro n g hg he
  by_cases p : n = 0
  · rw [p, d.rung_zero]
    exact hg
  let i : I d := (0,⟨_,d.good.inv_mem hg⟩)
  let j : I d := (0,1)
  have hh := h n (Nat.pos_of_ne_zero p) i j rfl rfl
  have e := not_not.mp (mt hh <| by
    rintro ⟨X,x,xr,xh,ne⟩
    have mi : move i = (1,g) := by simp [move,i]
    have mj : move j = 1 := by simp [move,j]
    apply ne
    apply congrArg (w.still ·)
    rw [mi,mj,T.D.action.act_one]
    exact he x xh xr)
  have hc : d.chip n g⁻¹ = d.chip n 1 := Units.ext e
  rw [map_inv,map_one,inv_eq_one] at hc
  exact ⟨hg,hc⟩

variable [Recital.API] [EvalRank] [B.R.GroupingKit]
  [T.D.sub.sys.Complete] [(T.atLevel d.joined).sys.Complete]
  {u : Tour d.p C}

public lemma sing (hr : Rotates T f.lift) (h : f.Ready d.p)
    (q : ∀ b, (f.screen.slot b).Valid Set.univ Physical.rate b)
    (ha : s.Actual) (hs : s.Portrays w.still) (hw : w.check.Valid) (hu : u.Valid)
    (he : w.toMixer = u.mixer)
    (hm : ∀ {S U}, Guitar S U →
      (f.lift.vocal s).Motions (f.choir s.e) S U (u.raw S U)) (b : PosReal) :
    w.Separates ∧ ∀ a, w.check.Shows a →
      Cantabile a ((f.choir s.e).model b) (fun A => f.rep.wire (R b A))
        (fun x => (f.lift.vocal s).draw (repeated x)) := by
  have hv : (f.lift.vocal s).Good := (h.member s ha).vocal
  have hh : w.Hears f.lift 1 s.e (f.lift.vocal s).draw :=
    hs.hears f.lift 1 (f.lift.sample_ray 1 s.h s.e s.k)
  obtain ⟨sep,song⟩ := Recital.API.perform (s := w.check) (t := w.stems)
    (q b) ((h.calibrated.choir s.e).player b) hw (hv.pullSeq (R b)) hu he
    (fun g _ => hm g b) (by
      intro E n ζ p A x wave st
      exact sung _ _ _ _ _ hr hh E n ζ p (fun z => repeated (x z))
        ⟨wave.continuous,wave.steady,wave.cheap,wave.agreement⟩ st)
  exact ⟨separates sep,song⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
