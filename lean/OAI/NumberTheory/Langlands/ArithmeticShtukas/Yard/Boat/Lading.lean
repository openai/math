module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Dish.Ash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.Interval

/-!
# Loading cubical gauges over a cabin

Biproduct-cell test for convergence of gaps across measured charts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat

open LatticeModifications Coat Cloud
open scoped Ac _root_.Topology
open Filter

variable [Wires.ExtensionKit.{0,0}] {q : Boat} {w : Height}

private lemma ship_gap_j (X : q.N) (s t : q.Bags w X) :
    Tendsto (fun i => gap (s i) (t i)) q.U.f
      (𝓝 (gap (q.ship w X s) (q.ship w X t))) := by
  unfold gap
  rw [← (q.ferry w).inf]
  exact ((q.ferry w).size _ _).sub ((q.ferry w).size _ _)

namespace Dish
variable {x y : q.Dish w} {f : x.AH y} {g : x.EH y}

theorem ReadsA.gap_lim (h : x.ReadsA y f g)
    (s : x.aCuts) (t : y.aCuts) :
    Tendsto (fun i => gap ((f i).push (s i)) (t i)) q.U.f
      (𝓝 (gap (g.push (x.feeA s)) (y.feeA t))) := by
  obtain ⟨u,v,m⟩ := h
  rw [← v.eq, feeA, feeA, rise, ← (q.ferry w).push]
  exact (ship_gap_j ..).congr (fun i => (sq_gap_push (m i) _ _).symm)

lemma readsAid (x : q.Dish w) : x.ReadsA x (fun _ => aid _) (aid _) :=
  ⟨_, q.seesA_id w _, fun i => by
    rw [Mount.Fits, (q.A.eye w).map_aid (q.each x.X i)]; exact Sq.square_aid _⟩

lemma ReadsA.minus (h : x.ReadsA y f g) :
    x.ReadsA y (fun i => -f i) (-g) := by
  obtain ⟨_,h,a⟩ := h
  refine ⟨_,h.neg,fun i => ?_⟩
  rw [Mount.Fits, Bench.Eye.map_neg]
  exact Sq.Square.neg (a i)

lemma ReadsA.times (h : x.ReadsA y f g) (n : ℤ) :
    x.ReadsA y (fun i => n • f i) (n • g) := by
  induction n using Int.induction_on with
  | zero => simpa using x.zeroA y
  | succ i ih => simpa [add_smul] using ih.add h
  | pred i ih => simpa only [sub_eq_add_neg, add_smul, neg_smul, one_smul] using ih.add h.minus

end Dish

variable {ι : Type} [Fintype ι] (x : ι → q.Dish w)

@[instance_reducible]
private def raft : Pier x where
  d := biproData _
  a _ := biproData _


private lemma raft_fee (s : ∀ i j, Sb ((x j).a i)) :
    (raft x).bp.iso.hom.push ((raft x).gather.feeA (fun i => Sb.prodPi (s i))) =
      Sb.prodPi (fun j => (x j).feeA (fun i => s i j)) := by
  apply le_antisymm
  · refine Sb.le_prodPi_iff.mpr (fun j => ?_)
    erw [← Mor.seq_push, BiproData.iso_hom_proj]
    exact ((raft x).projA j).inc (.of_forall fun _ => (Sb.push_proj_prodPi ..).le)
  refine Sb.prodPi_le_iff.mpr (fun j => Mor.push_le_iff.mp ?_)
  rw [← (raft x).bp.incl_iso_hom j,Mor.seq_push]
  exact Mor.push_mono _ (((raft x).inclA j).inc
    (.of_forall fun i => Mor.push_le_iff.mpr (Sb.pull_incl_prodPi (s i) j).ge))

omit [Wires.ExtensionKit] in
private lemma gap_space {C : Ac.{0}} [Abel C] [Measured C] {X Y : C}
    (i : IsoA X Y) (P Q : Sb X) :
    gap (i.hom.push P) (i.hom.push Q) = gap P Q := by
  apply le_antisymm (Mor.gap_push ..)
  simpa only [← Mor.seq_push,i.hom_inv,Mor.aid_push] using i.inv.gap_push (i.hom.push P) (i.hom.push Q)

theorem raft_lim {κ : Type} [Fintype κ] (y : κ → q.Dish w)
    (f : ∀ i, Mor (bipro fun j => (x j).a i) (bipro fun j => (y j).a i))
    (g : Mor (bipro fun j => (x j).ep) (bipro fun j => (y j).ep))
    (h : ∀ j k, (x j).ReadsA (y k)
      (fun i => bipro.entry (f i) k j) (bipro.entry g k j))
    (s : ∀ i j, Sb ((x j).a i))
    (t : ∀ i k, Sb ((y k).a i)) :
    Tendsto (fun i => gap ((f i).push (Sb.prodPi (s i))) (Sb.prodPi (t i)))
      q.U.f (𝓝 (gap (g.push (Sb.prodPi fun j => (x j).feeA (fun i => s i j)))
        (Sb.prodPi fun j => (y j).feeA (fun i => t i j)))) := by
  have m : (raft x).gather.ReadsA (raft y).gather f
      ((raft x).bp.iso.hom ≫ₐ g ≫ₐ (raft y).bp.iso.inv) := by
    refine Pier.cellA _ _ (fun j k => ?_)
    erw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc, BiproData.incl_iso_hom, BiproData.iso_inv_proj]
    exact h j k
  have l := m.gap_lim (fun i => Sb.prodPi (s i)) (fun i => Sb.prodPi (t i))
  erw [← gap_space (raft y).bp.iso, ← Mor.seq_push,
    Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, Mor.seq_push,
    raft_fee, raft_fee] at l
  exact l

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat
