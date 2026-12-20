module
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Turn
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Timer

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

namespace Bill
variable {R : Inv.Roll} (q : Bill t r R)

attribute [local instance] Theater.stringMod

abbrev proj (i) : q.fogs.Hom (q.fog i) := LinearMap.proj i

variable {q}

lemma fog_price {F : t.Frame r} (x : F.Track q.fogs) :
    x.H ≤ ∑ i, (x.map (q.proj i)).H := by
  let l := fun i => (x.map (q.proj i)).live
  refine le_trans (F.good.H_mono (Live.pi (f := fun z i => (x.map (q.proj i)).sig z) l) ?_)
    (F.good.H_pi l)
  exact fun _ _ e => funext fun k => funext fun i => congrFun (congrFun e i) k

lemma fog_steady (v w : q.Screen) {s} (g : t.Motor r) (j : Bool)
    (l : v.roots ⊆ s) (k : w.roots ⊆ s) (m : g.root ∈ s)
    (d : Disjoint v.roots w.roots) (dv : g.root ∉ v.roots) (dw : g.root ∉ w.roots)
    (δ : ℝ) (h : ∀ i, (q.pile i).Steady δ) :
    (w.track k + (gears g m).turn j (v.track l)).H ≤
      ∑ i, (q.pile i).e + Fintype.card q.I * δ := by
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,← Finset.sum_add_distrib]
  apply (fog_price _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have z := (h i).rate (v.lane i) (w.lane i) g (l (v.mem i)) (k (w.mem i)) m
    (Finset.disjoint_iff_ne.mp d _ (v.mem i) _ (w.mem i))
    (ne_of_mem_of_not_mem (v.mem i) dv) (ne_of_mem_of_not_mem (w.mem i) dw) j
  rw [Track.add_map]
  apply le_trans (Track.change_le ?_) z
  exact Agree.add (.refl _) ((gears g m).turn_map j (v.track l) (q.proj i)).symm

variable (v w : q.Screen) (g : t.Motor r) (j : Bool) {s}

lemma turn_live (l : v.roots ⊆ s) (m : g.root ∈ s) :
    L₀ (insert g.root v.roots) ((gears g m).turn j (v.track l)).sig := by
  have x := pass_live g v.tune (L₀_sub (Finset.subset_insert g.root _) v.over.live)
    (L₀_mem _ (Finset.mem_insert_self ..))
  cases j
  · exact Live.map x (- ·)
  · exact x

/-- By noise steadiness and DPI, opposite bend on noise keeps
test entropy low. -/
lemma screened {p : q.receipt.Entry} (y : p.Seat) (i)
    (l : v.roots ⊆ s) (k : w.roots ⊆ s) (m : g.root ∈ s) (n : y.root ∈ s)
    (d : Disjoint v.roots w.roots) (dv : g.root ∉ v.roots) (dw : g.root ∉ w.roots)
    (yv : y.root ∉ v.roots) (yw : y.root ∉ w.roots) (yg : y.root ≠ g.root)
    (δ : ℝ) (h : ∀ i, (q.pile i).Steady δ) :
    (((y.sing n).pair (w.track k + (gears g m).turn j (v.track l))).map (q.test i)).H ≤
      q.receipt.ask i p + Fintype.card q.I * δ := by
  have z := w.time y i k n _ yw (Finset.insert_subset m l)
    (by simp [d.symm,yv,dw,yg.symm]) (turn_live v g j l m)
  linarith only [z,fog_steady v w g j l k m d dv dw δ h]
