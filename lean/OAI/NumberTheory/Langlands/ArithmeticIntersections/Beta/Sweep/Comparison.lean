module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Sweep.Tour
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Ordinary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Festival
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PicksNested
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.Jensen.CellMarks
import OAI.NumberTheory.Langlands.LMS.Embedding

/-! # Comparison upgrades to the whole ramp -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Mixed Arith

variable {p : Nat.Primes} {a : Params p} {R : Arith}

namespace Sweep

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

variable (q : Sweep a)


variable [IsAlgClosed (C p)] (D : Chamber a) [HaveSun] [EvalRank]
  [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
  [BoxBranchAPI] {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [Full B.R]
  {s : Spindle B.R} {d : Flow B s} {T : PlaceTower}
  (hx : 0 < (q.X s).rank)

  (hs : s.Valid B.pal Set.univ 1) (hd : d.Good T)
  (dom : (Study.line (C p)).Domain D.box.trunk)

include hs hd dom

/-- Membership in the joint chorus; for blade. -/
theorem chorus_mem [Arith.SolarGrouping B.R]
    {n} (inc : d.marking T ≤ n) (j : n.JointAt p)
    {v : B.R.Place} (hv : v.SectorOf (B.prime p))
    (under : v.Under (B.place q.b.F (.finite q.b.v))) :
    q.atPlace D hx v ∈ chorus n D v (q.row hx) := by
  refine ⟨q.atPlace D hx (B.prime p), funext (fun _ => (SolarGrouping.res_canSun hv _).symm),
    q.good D hx, fun e he => ?_⟩
  have on := j e dom
  exact q.tour D hx (window_id _) hs hd
    ((B.subsector_prime q.fits.over).picks_of_under under he)
    dom on (fun _ h => on.markOn (inc _ _ _ _ _ h))

open Reel LForm Jensen
variable [GenericKit.{0}]
  {N : Ac.{0}} [Abel N] [TauDepth N] [Measured N] [LocalCore N]
  [SemTensor N] [TailTensor N] [Subsingleton (Eval N)] [LengthComplete N]
  {r : RowFun B.R.B (FB N)} {shelf : Shelf p (BF N)} {G : Festival shelf}
  {e : (B.prime p).Eval} {f : e.system.Embedding ((FB.system N).pull r)}

/-- Membership in the iced repertoire; for boundary. -/
theorem iced (op : G.OpenFor s (d.marking T) e f)
    (pick : e.Picks (B.place q.b.F (.finite q.b.v)))
    {U : BLine (C p) → Set (BLine (C p))}
    (mU : ∀ v ∈ D.box.bd, v ∈ U v) (oU : ∀ v ∈ D.box.bd, IsOpen (U v)) :
    (G.wings mU oU).Iced D.center_mem
      (fun i => (r.row (q.row hx)).asCell (f (q.tip D hx e i))) := by
  let A := r.row (q.row hx)
  let φ : e.system (q.row hx) → FB.system N A := fun x => f x
  have w : Window φ :=
    ⟨f.isometry _, f.monotone _, f.rk_map, f.map_shift, f.map_sup, f.gap_map⟩
  have on := G.joint D.box.isOpen_trunk
  obtain ⟨_,m,l⟩ := q.tour D hx w hs hd pick dom on (fun _ h => on.markOn (op.embed h))
  exact ⟨_, cellMarkOn_of_signed (fun σ => (m.signed σ).asCell),
    l.map (φ := A.asCell) (by
      change UniformContinuous (fun x => A.asCell x)
      simp only [← place_baseCoord]
      exact (baseCoord A).lip_place.uniformContinuous)⟩

end Sweep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
