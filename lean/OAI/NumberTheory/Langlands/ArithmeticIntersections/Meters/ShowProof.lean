module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Show
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Pit.PitReal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Pit.PitOrd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala.Pit.PitOld
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.LeafReady
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseReady
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Carrying

/-!
# Joint show proof
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open ArithmeticGeometry.Langlands

open Arith Measurements Reel BX Selection Digit Gala
open scoped PF.PrimeCentral

theorem showAPI [VerticalSystem] [CueAPI] [MeterMotion.{0}]
    [EvalExtreme] [LMS.DichotomyAPI.{0}] (conv : LMS.ConvolutionAPI.{0})
    [∀ p : Nat.Primes, IsAlgClosed (Ground p)] [Jensen.DebtTransfer.{0,0,0,0,0,0}]
    [PaintAPI] [CarryingAPI]
    [PacketAPI] [CatalystAPI] [Pricing] [Digit.RowAPI]
    [ReadingGlow] [BoxBranchAPI] :
    ShowAPI := by
  constructor
  intro _ _ B _ _ _ _ E g s T a hg u h
  obtain ⟨a',va,cross⟩ := Archive.exists_across (B.preserves_push g.v.m)
    hg.venue.strong hg.host.valid
  have phys {stockN : Counts} [StackBook stockN] (d : DialWeight u.single) : (Physical.album d T).tailor.Ready T E s :=
    Physical.ready
  have ord {stockN : Counts} [StackBook stockN] (o : Frame u) : (Ordinary.album o T s E).tailor.Ready T E s :=
    Ordinary.ready
  refine ⟨a', hg, va, cross, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact fun d => ⟨(phys d).valid (hg.air h), (phys d).toPaidUp.tight (hg.air h)⟩
  · intro _ _
    exact fun o => (ord o).valid (hg.air _)
  · intro _ _
    exact fun o => (ord o).toPaidUp.tight (hg.air _)
  intro p hp
  apply joint_of_hosts (p := ⟨p,hp⟩) conv hg
  intro S V q e
  refine q.iUnion e (fun c => q.iUnion e ?_)
  intro b
  let := b
  change q.Hosts e (banner s T h a')
  refine q.union e (q.union e (q.archive e va cross) (q.iUnion e ?_)) (q.iUnion e ?_)

  · exact fun d => q.host e h (phys d) ((Physical.stencil_valid T).multi _) (q.physical e h d)
  · exact fun o => q.host e _ (ord o) (Ordinary.strong_valid _ _ _)
      (q.ordinary e (h.trans o.prop.symm))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

