module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Playback
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Bellows
public import OAI.NumberTheory.Langlands.LatticeModifications.LagSmoke
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Swivel

/-! Twist. Portrait transferred to an archived record. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Plays

open CategoryTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications EN _root_.Filter _root_.Topology

variable {B : Base} [HaveSun] [EvalRank] [B.R.Full] [SlopeTensor B.R]
variable {T : Tower B} [T.ProductLaws] [Evaluators T.K] [T.D.sub.sys.Complete]
variable {K : LabelKit} {N : Sky K B.R}
variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]

variable {L : T.Lock} {d : Donor T.K} [(B.prime d.p).Central]
variable {s : SkySample (B.prime d.p) C}
    {r : Recording L (s.projection.seq (genT C)).wireSys d.p}
    {t t₀ : Still T.D.sub.sys s.projection} {a : Cantata d s.projection}

theorem twist_bound (h : r.Plays t a) (hs : s.Portrays t₀)
    {k : T.K} (e : t = t₀.comp (T.D.action.act (1,k)))
    (G : GLift N) [G.Good] {A : Lab K} {x : State N.gen A}
    {b : L.unary.Flag ((G.regs 1).onNeutral A)}
    (hb : G.Archive L x 1 ((L.shift (1,k)).flag b))
    (y : RayBeam (State (N.fiber s.e) A)) {δ : ℝ}
    (he : ∀ u, 0 ≤ u → dist (N.fiberSun s.e (dilate u x)) (y.point u) ≤ δ*u) :
    dist (r.still.flag b) ((G.vocal s).score y.dir) ≤ δ := by
  rw [h.still, e, WireSys.Emb.comp_flag, WireSys.Emb.comp_flag, ← incl_shift_flag]
  refine le_of_tendsto (hs.tendsto_score G x _ ?_ y)
    ((eventually_gt_atTop 0).mono fun u hu => (div_le_iff₀ hu).mpr (he u hu.le))
  rw [← WireSys.Emb.comp_flag]
  exact hb

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Plays
