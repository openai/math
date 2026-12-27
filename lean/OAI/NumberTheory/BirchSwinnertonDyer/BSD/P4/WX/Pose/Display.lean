module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Ctrl.Ticket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Layout

/-!
# Transport syntax and fees in layouts

In a window with two poses and two samples,
the operation from the first word-family to the second,
the ticket and its gate. Gives geometric data for applying
the explicit switch formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat Log P3.Stars

variable {C : Context} {W V : WX C}

namespace Pose

variable (p q : W.Pose) (X Y : W.α → Ribbon) (i : W.α)

/-- Edge connector in layout from p.root to Y.root. -/
def edge (p : W.Pose) (Y : W.α → Ribbon) (i : W.α) : Spoke :=
  (Y i).edge (W.k i p.root)

/-- The WOp for switch (on a layout). -/
def go : WOp (p.word X i) (q.word Y i) :=
  ((p.edge Y i).go p.root q.root (X i).coeff (Y i).coeff).op

lemma go_axis {s : W.Step V} (j) :
    ((p.go q X Y (s.r j)).reaxis s.e).box =
      (go (W := V) (p.map s.e) (q.map s.e) (X ∘ s.r) (Y ∘ s.r) j).box := by
  unfold go edge
  rw [Spoke.reaxis_go _ _ _ _ _ s.e.injective]
  simp

variable {p q X Y}

namespace Fits

lemma edge_zero (hy : q.Fits Y) (e : p.root = q.root) : p.edge Y i = 0 := by
  unfold edge
  rw [e,hy.root,Ribbon.edge_of_notMem]
  simp [Aster.Leaf]

lemma edge_eq_connector (hx : p.Fits X) (le : (X i).star ≤ (Y i).star) :
    p.edge Y i = (X i).star.connector (Y i).star := by
  rw [edge,hx.root,Ribbon.connector_edge le]

lemma root_eq_root (hx : p.Fits X) (hy : q.Fits Y) :
    (X i).star.root = (Y i).star.root ↔ p.root = q.root := by
  rw [← hx.root,← hy.root,(W.k i).injective.eq_iff]

lemma root_leaf (hx : p.Fits X) (hy : q.Fits Y) (le : (X i).star ≤ (Y i).star)
    (ne : p.root ≠ q.root) : p.root ∈ q.leaves := by
  rw [← hy.mem_leaves i,hx.root,Ribbon.mem_leaves]
  exact ⟨le.1 (X i).star.root_mem,(hx.root_eq_root i hy).not.mpr ne⟩

end Fits

namespace Lays

lemma edge (hy : q.Lays Y) (p : W.Pose) :
    Spoke.Ctrl W.b.u (p.edge Y) := hy.geo.edge _

variable (hx : p.Lays X) (hy : q.Lays Y)

/-- Charge for the layout switch. -/
def ticket : W.Cap :=
  (hy.edge p).ticket hx.geo.coeff

lemma ticket_nonneg : 0 ≤ hx.ticket hy := (hy.edge p).ticket_nonneg _

lemma ticket_apply : hx.ticket hy i = (p.edge Y i).charge (X i).coeff := rfl

lemma ticket_same (e : p.root = q.root) : hx.ticket hy = 0 :=
  Ctrl.ext (funext fun _ => by simp [ticket_apply,hy.edge_zero _ e])

lemma ticket_eq_charge (le : (X i).star ≤ (Y i).star) :
    hx.ticket hy i = (X i).charge (Y i) := by
  rw [ticket_apply,hx.edge_eq_connector i le]

lemma ticket_step (s : W.Step V) :
    s.ctrl (hx.ticket hy) = (hx.step s).ticket (hy.step s) :=
  Ctrl.ext (funext fun _ => by simp [ticket_apply,Pose.edge])

/-- Gate for the layout switch. -/
def gate (p : W.Pose) : Gate W.b W.I :=
  (hy.edge p).gate p.root q.root

variable (p)

lemma wf_gate : (hy.gate p).WF := (hy.edge p).wf_gate ..

lemma go_single : (p.go q X Y i).Single ((hy.gate p).key i) :=
  (hy.edge p).go_single _ _ _ _ _

lemma gate_same (e : p.root = q.root) : hy.gate p = .glob := by
  rw [gate,e,Spoke.Ctrl.gate_same]

lemma cuts_move (ne : p.root ≠ q.root) :
    (hy.gate p).cuts (.leg W.b W.I) = [hy.cut p.root] := by
  rw [gate,(hy.edge p).gate_move ne]
  rfl

variable {p}

include hx in
lemma gate_cuts_sub (le : (X i).star ≤ (Y i).star) :
    (hy.gate p).cuts (.leg W.b W.I) ⊆ hy.box.ps := by
  by_cases e : p.root = q.root
  · simp [hy.gate_same p e]
  rw [hy.cuts_move p e]
  intro a ha
  rw [List.mem_singleton.mp ha]
  exact hy.cut_mem (hx.root_leaf i hy.toFits le e)

lemma cost_go :
    (p.go q X Y i).cost = (W.pole q.root (hx.ticket hy)).eval i :=
  (hy.edge p).cost_go _ _ hx.geo.coeff _ _ (hy.edge_zero i)

end Lays

namespace Fits

lemma switch_same (hx : p.Fits X) (hy : q.Fits Y) (e : p.root = q.root)
    (hs : (X i).Switch (Y i)) :
    Wrd.Rise (X i).coeff (Y i).coeff :=
  (Aster.switch_same ((hx.root_eq_root i hy).mpr e)).mp hs.coeff

lemma switch_move (hx : p.Fits X) (hy : q.Fits Y) (ne : p.root ≠ q.root)
    (hs : (X i).Switch (Y i)) :
    (p.edge Y i).Switch (X i).coeff (Y i).coeff := by
  have n := (hx.root_eq_root i hy).not.mpr ne
  rw [hx.edge_eq_connector i hs.star, Aster.connector_move n]
  exact (Aster.switch_move n).mp hs.coeff

end Fits

namespace Fits
open Ribbon
lemma mat_go (hx : p.Fits X) (hy : q.Fits Y) (hs : (X i).Switch (Y i))
    (ℓ) (g : ℝ → GQ) :
    (p.go q X Y i).mat ℓ (g ∘ W.k i) =
      (normalize (X i) (Y i)).symm
        (signal (X i) (Y i) (identity (X i) (Y i))) ℓ g := by
  rw [go, ← hs.coeff.denorm_go,Function.comp_apply,Function.comp_apply,
    hx.root,hy.root]
  rfl

lemma go_stamp (hx : p.Fits X) (hy : q.Fits Y) (le : (X i).star ≤ (Y i).star) :
    ((p.go q X Y i).reaxis (W.k i)).box =
      (((X i).star.connector (Y i).star).go
        (X i).star.root (Y i).star.root (X i).coeff (Y i).coeff).op.box := by
  rw [go,Spoke.reaxis_go _ _ _ _ _ (W.k i).injective,
    hx.edge_eq_connector i le,hx.root,hy.root]

end Fits
end Pose
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
