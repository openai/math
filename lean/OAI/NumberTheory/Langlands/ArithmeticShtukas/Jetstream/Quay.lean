module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Lading
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Crosswind

/-!
# Loading arena cost to the EP spaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications Coat Cloud Cube Yard
open scoped Ac _root_.Topology
open Filter

variable [Wires.ExtensionKit.{0,0}] {q : Boat} {w : Height} {n : ℕ}

structure Quay (d : Vtx n → q.Dish w) where
  hi : ∀ v, (d v).aCuts
  lo : ∀ v, (d v).aCuts
  here : ∀ v u, Edge v u → (d v).AH (d u)
  there : ∀ v u, Edge v u → (d v).EH (d u)
  reads : ∀ v u g, (d v).ReadsA (d u) (here v u g) (there v u g)

namespace Quay
variable {d : Vtx n → q.Dish w} (e : Quay d)

@[instance_reducible]
def before (i : q.I) : Arena (q.A.socket w).H.C n where
  obj v := (d v).a i
  edge v u g := e.here v u g i
  hi v := e.hi v i
  lo v := e.lo v i

@[instance_reducible]
def after : Arena (q.E.socket w).H.C n where
  obj v := (d v).ep
  edge := e.there
  hi v := (d v).feeA (e.hi v)
  lo v := (d v).feeA (e.lo v)

lemma diffReads (k) (v : Layer n k) (u : Layer n (k+1)) :
    (d v).ReadsA (d u)
      (fun i => bipro.entry (diff _ (e.before i).edge k) u v)
      (bipro.entry (diff _ e.after.edge k) u v) := by
  simp only [diff, bipro.entry_matrix]
  by_cases g : Edge v.val u.val
  · simp only [inc_edge g]
    exact (e.reads _ _ g).times _
  · simp only [inc_zero g]
    exact Boat.Dish.zeroA _ _

private lemma zeroCase {x y : q.Dish w} {f : x.AH y} {g : x.EH y}
    (h : ∀ i, f i = 0) (j : g = 0) : x.ReadsA y f g := by
  rw [funext h,j]; exact x.zeroA y

set_option backward.isDefEq.respectTransparency.types false in
lemma cellReads (k : ℕ) (t : Runway) (v : Layer n (t.src k)) (u : Layer n (t.tgt k)) :
    (d v).ReadsA (d u)
      (fun i => bipro.entry ((e.before i).arrow k t) u v)
      (bipro.entry (e.after.arrow k t) u v) := by
  cases t with
  | mid =>
    simp only [Arena.arrow,Runway.src,Runway.tgt] at *
    by_cases h : u = v
    · subst u; simp only [bipro.entry_aid]; exact Boat.Dish.readsAid _
    · apply zeroCase
      · exact fun _ => bipro.entry_aid_ne _ h
      · exact bipro.entry_aid_ne _ h
  | source =>
    cases k
    · simp only [Arena.arrow, Round.incoming, Runway.src,Runway.tgt,Nat.reduceSub,bipro.entry_zero]
      exact Boat.Dish.zeroA _ _
    · exact e.diffReads _ _ _
  | target => exact e.diffReads _ _ _


theorem unload (k : ℕ) :
    Tendsto (fun i => (e.before i).cost (len _) k) q.U.f (𝓝 (e.after.cost (len _) k)) := by
  have gauges (t) :
      Tendsto (fun i => len _ ((e.before i).gauge k t)) q.U.f (𝓝 (len _ (e.after.gauge k t))) := by
    simp only [Arena.gauge,Arena.defect_length]
    exact Boat.raft_lim
      (fun v : Layer n (t.src k) => d v)
      (fun v : Layer n (t.tgt k) => d v)
      _ _ (e.cellReads k t)
      (fun i v => e.hi v i) (fun i v => e.lo v i)
  exact tendsto_const_nhds.max ((gauges _).sub ((gauges _).add (gauges _)))

end Quay
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
