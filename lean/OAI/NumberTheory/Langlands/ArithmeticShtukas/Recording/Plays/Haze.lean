module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Playback
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Bellows
public import OAI.NumberTheory.Langlands.LatticeModifications.LagSmoke

/-! Portrait transferred to an archived record. -/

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
    {t : Still T.D.sub.sys s.projection} {a : Cantata d s.projection}
    (h : r.Plays t a) (hs : s.Portrays t)
    (G : GLift N) [G.Good] {A : Lab K} {x : State N.gen A}
    {b : L.unary.Flag ((G.regs 1).onNeutral A)} (hb : G.Archive L x 1 b)
include h hs hb

variable (y : RayBeam (State (N.fiber s.e) A))

theorem smoke :
    Tendsto (fun u => dist (N.fiberSun s.e (dilate u x)) (y.point u) / u)
      atTop (𝓝 (dist (r.still.flag b) ((G.vocal s).score y.dir))) := by
  rw [h.still, WireSys.Emb.comp_flag]
  exact hs.tendsto_score G x _ (by rw [← WireSys.Emb.comp_flag]; exact hb) y

theorem bound {e : ℝ}
    (he : ∀ u, 0 ≤ u → dist (N.fiberSun s.e (dilate u x)) (y.point u) ≤ e*u) :
    dist (r.still.flag b) ((G.vocal s).score y.dir) ≤ e :=
  le_of_tendsto (smoke h hs G hb y)
    ((eventually_gt_atTop 0).mono fun u hu => (div_le_iff₀ hu).mpr (he u hu.le))

theorem exact_score
    (he : ∀ u, 0 ≤ u → N.fiberSun s.e (dilate u x) = y.point u) :
    r.still.flag b = (G.vocal s).score y.dir :=
  dist_le_zero.mp (bound h hs G hb y (by intro u hu; rw [he u hu, dist_self, zero_mul]))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Plays
