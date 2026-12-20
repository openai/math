module
public import OAI.NumberTheory.EllipticRank.Gate.Bridge.Screen
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Triad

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

namespace Screen
variable {q} (w : q.Screen)
variable {p : q.receipt.Entry} (v : p.Seat) (i : R.Ω)
variable {s} (l : w.roots ⊆ s) (k : v.root ∈ s)
variable (n : (t.clean r s).Track q.fogs)

/-- Perturb noise on disjoint roots; test entropy increases by at
most the noise entropy increment (DPI). -/
lemma time (m : v.root ∉ w.roots)
    {u} (e : u ⊆ s) (d : Disjoint ({v.root} ∪ w.roots) u) (h : L₀ u n.sig) :
    (((v.sing k).pair (w.track l + n)).map (q.test i)).H ≤
      q.receipt.ask i p + (w.track l + n).H - ∑ j, (q.pile j).e := by
  let s' := ({v.root} ∪ w.roots) ∪ u
  have e' : s' ⊆ s := Finset.union_subset
    (Finset.union_subset (Finset.singleton_subset_iff.mpr k) l) e
  have dis : Disjoint ({v.root} : Finset _) w.roots := by simpa
  have o := v.over.pair w.over dis
  let g (a : t.Ω r) := (v.note a,(w.track l+n).sig a)
  have eq : (fun a => (v.note a,w.fog a)) + (fun a => (0,n.sig a)) = g :=
    funext fun _ => Prod.ext (add_zero _) rfl
  have y : L₀ u (fun a => ((0 : q.src.Label), n.sig a)) := Live.map h (Prod.mk (0 : q.src.Label))
  have j := o.dpi y d (q.eat i)

  have z : L₀ s' g := eq ▸ Live.map₂ (L₀_sub Finset.subset_union_left o.live)
    (L₀_sub Finset.subset_union_right y) (·+·)
  have price : H₀ ({v.root} ∪ w.roots) ((q.eat i) ∘ fun a => (v.note a,w.fog a)) = q.receipt.ask i p := w.price v m i
  rw [eq,price,H₀_pair dis v.L w.over.live,w.rate,
    ← H₀_subset e' z] at j
  change H₀ s' ((q.eat i) ∘ g) ≤ _ at j
  rw [← H₀_subset e' (Live.map z (q.eat i)),
    ← H₀_subset (Finset.singleton_subset_iff.mpr k) v.L] at j
  refine j.trans ?_
  calc
    _ ≤ H₀ s v.note + (w.track l + n).H - (H₀ s v.note + ∑ j, (q.pile j).e)
        + q.receipt.ask i p :=
      add_le_add (sub_le_sub ((good_roots ..).H_pair (v.on k)
        (w.track l+n).live) le_rfl) le_rfl
    _ = _ := by ring
