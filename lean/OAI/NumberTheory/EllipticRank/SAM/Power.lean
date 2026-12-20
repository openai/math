module
public import OAI.NumberTheory.EllipticRank.SAM.Zig
public import OAI.NumberTheory.EllipticRank.SAM.Walk

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {I J D : NSA.Obj.{0}}
variable [Testable I] [Testable J] [Testable D] [Nonempty I] [Nonempty J] [Nonempty D]

/-- Large constant in a variance/edge estimate improves under powering.
Movement during gossip controlled by powered edge cost (`range_gap`);
edge cost during gossip controlled by variance drop. Allow extra term F
(intended: expected expansion defect downstairs), transferring a lower bound on
defect to a lower bound on the mean of that term, modulo negligible. -/
theorem Wind.discount {k : ℕˢ} {d : G.R}
    {p : Net I J} {Y : ℕˢ → D → I → V.Flag}
    [G.Small (HFin k)] [Nonempty (HFin k)] [Testable (Trail k J)]
    (large : 32000000 ≤ G.res k)
    (w : Wind p Y k)
    (F : HFin k → D → G.R) (lF : Legal F)
    (h : ∀ i x, variance (Y (hval i) x) ≤ₐ[d]
      12 * F i x + 4000000 * edge p (Y (hval i) x)) :
    (1/48) * ravg (fun x => price (stroll k p) (Y 0 x)) ≤ₐ[d]
      ravg (fun x => ravg fun i => F i x) := by
  have lY : Legal Y := w.lic
  have b :
      ravg (fun _ : HFin k => ravg fun x => variance (Y 0 x)) ≤ₐ[d]
      24 * ravg (fun i => ravg fun x => F i x) +
      8000000 * ravg (fun i : HFin k => ravg fun x => edge p (Y (hval i) x)) +
      16 * ravg (fun i : HFin k => ravg fun x => gap (Y (hval i) x) (Y 0 x)) := by
    focus_sum; intro i; focus_sum; intro x
    have u := variance_slack (Y 0 x) (Y (hval i) x) (a:=1/2) (by norm_num)
    rw [gap_comm (Y 0 x)] at u
    norm_num at u
    trop only [h i x,u]
  rw [ravg_const] at b
  have z :
      32000000 * ravg (fun i : HFin k => ravg fun x => edge p (Y (hval i) x)) ≤
      2 * ravg (fun x => variance (Y 0 x)) := by
    apply le_trans _ (w.range_drop (by trop only [large]))
    apply mul_le_mul_of_nonneg_right large
    focus_sum; intro; focus_sum; intro; exact edge_nonneg _ _
  have nn : 0 ≤ ravg (fun x => edge (stroll k p) (Y 0 x)) := by
    focus_sum; intro; exact edge_nonneg _ _
  unfold price
  rw [ravg_swap (fun x i => F i x), ravg_sub (by legal) (by legal), ravg_mul _ (by legal)]
  trop only [b,z,w.range_gap,nn]

namespace Zig

variable {U : NSA.Obj.{0}} [Testable U] [Nonempty U]
variable {n k : ℕˢ} [G.Small (HFin k)] [Nonempty (HFin k)]
variable [Testable (Deck n D)] [Testable (Trail k (Key J))]
variable (p : Net I U) (c : Net U J)

abbrev Seat (k : ℕˢ) (U I : NSA.Obj.{0}) := HFin k ×ᵢ (U ×ᵢ I)

def seatVal (Y : ℕˢ → Deck n D → Tile U I → V.Flag) (x : Deck n D)
    (s : Seat k U I) (j : I) :=
  Y (hval (ifst s)) x (point (ifst (isnd s)) (isnd (isnd s)) j)

@[legal] theorem legal_seatVal : Legal (@seatVal G kx C) := by unfold seatVal; legal

/-- A block of random updates and one seat selection. -/
structure Block (k : ℕˢ)
    (Y : ℕˢ → Deck n D → Tile U I → V.Flag)
    (Z : Deck n D → I → V.Flag) : Prop where
  lY : Legal Y
  lZ : Legal Z
  within (t x i) : (Y t x i).Within 0 1
  kick (t) : t < k →
    ∃ a, ∃ g : D ⟶ᵢ Key J, Balanced g ∧
      ∀ x s, Y 0 (Deck.write x a s) = Y 0 x ∧
        Y (t+1) (Deck.write x a s) = gossip (move p c (g s)) (Y t x)
  pick : ∃ a, ∃ g : D ⟶ᵢ Seat k U I, Balanced g ∧
    ∀ x s, Z (Deck.write x a s) = seatVal Y x (g s)

variable {p c}

/-- Apply powering to the tile variance bound, transferring defect
to old slices. -/
theorem block_discount {d : G.R} (ex : Expands d V c)
    (large : 32000000 ≤ G.res k)
    {Y : ℕˢ → Deck n D → Tile U I → V.Flag} {Z : Deck n D → I → V.Flag}
    (b : Block p c k Y Z) :
    (1/48) * ravg (fun x => price (stroll k (move p c)) (Y 0 x)) ≤ₐ[d]
      ravg (fun x => price p (Z x)) := by
  have ly : Legal Y := b.lY
  have lz : Legal Z := b.lZ
  have w : Wind (move p c) Y k := by
    refine ⟨ly,?_⟩
    intro t tn q lq
    obtain ⟨a,g,r,h⟩ := b.kick t tn
    rw [Deck.refresh a _]; congr; funext x
    symm; rw [← r.reindex _]; congr; funext s
    rw [(h x s).1,(h x s).2]
  let F (t : HFin k) x := ravg (fun u => ravg fun i => price p
    (fun j => Y (hval t) x (point u i j)))
  have eq : ravg (fun x => price p (Z x)) =
      ravg (fun x => ravg fun i => F i x) := by
    obtain ⟨a,g,r,h⟩ := b.pick
    rw [Deck.refresh a _]; congr; funext x
    simp_rw [h]
    rw [r.reindex (fun s => price p (seatVal Y x s)),ravg_pair _]
    congr; funext; rw [ravg_pair _]; unfold seatVal F; simp
  rw [eq]
  apply w.discount large F (by legal)
  intro t x
  exact bound _ p c (by legal) ex (b.within _ x)

end Zig
end OAI.NumberTheory.EllipticRank.SAM
