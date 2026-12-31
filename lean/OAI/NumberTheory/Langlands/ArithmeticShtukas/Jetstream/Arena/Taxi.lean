module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Bipro

/-!
# Fusing gauges

A single comparison works for fusing finite columns, loading columns
into an ultraproduct, and acting by a spectator.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}
open LatticeModifications PIT

namespace Arena
variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {D : Ac.{0}} [Abel D]

@[instance_reducible]
def fuse (F : Fuse C D) (x : ∀ i, Arena (C i) n) : Arena D n where
  obj v := F.obj fun i => (x i).obj v
  edge v w g := F.map fun i => (x i).edge v w g
  hi v := F.cut fun i => (x i).hi v
  lo v := F.cut fun i => (x i).lo v

structure Taxi (F : Fuse C D) (x : ∀ i, Arena (C i) n) (y : Arena D n) where
  seat (v) : F.Seam (fun i => (x i).obj v) (y.obj v)
  edges (v w) (g : Edge v w) :
    (seat v).Arrow (seat w) (fun i => (x i).edge v w g) (y.edge v w g)
  roof (v) : (seat v).Cut (fun i => (x i).hi v) (y.hi v)
  floor (v) : (seat v).Cut (fun i => (x i).lo v) (y.lo v)



@[instance_reducible]
def commute (F : Fuse C D) (x : ∀ i, Arena (C i) n) :
    Taxi F x (fuse F x) where
  seat _ := F.link _
  edges _ _ _ := F.arrow_map _
  roof _ := F.cut_cut _
  floor _ := F.cut_cut _

open Fuse.Seam

theorem Taxi.gauge_iso {F : Fuse C D} {x : ∀ i, Arena (C i) n} {y : Arena D n}
    (c : Taxi F x y) (k) (t : Runway) :
    Nonempty (IsoA (F.obj (fun i => (x i).gauge k t)) (y.gauge k t)) := by
  let row l : F.Seam (fun i => (x i).row l) (y.row l) :=
    bp (fun v => c.seat v)
  have df (l) : (row l).Arrow (row (l+1))
      (fun i => diff _ (x i).edge l) (diff _ y.edge l) :=
    arrow_diff _ _ (fun _ _ => c.edges _ _)
  have ar : (row (t.src k)).Arrow (row (t.tgt k))
      (fun i => (x i).arrow k t) (y.arrow k t) := by
    cases t with
    | mid => exact aid_arrow (row k)
    | target => exact df k
    | source =>
      cases k
      · exact zero_arrow _ _
      · exact df _
  have u (l) : (row l).Cut (fun i => (x i).upper l) (y.upper l) :=
    cut_prodPi _ (fun _ => c.roof _)
  have b (l) : (row l).Cut (fun i => (x i).lower l) (y.lower l) :=
    cut_prodPi _ (fun _ => c.floor _)
  exact (ar.push (u _)).defect_iso (b _)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
