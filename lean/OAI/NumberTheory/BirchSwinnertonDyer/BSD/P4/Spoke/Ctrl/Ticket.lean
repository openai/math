module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpinControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox

/-!
# Transport ticket and gate

Specifying the syntax, gate (global / edge), and paying standard charge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Ctrl

open P2 SharedCat Log

variable {α I : Type} {u : α → ℝ} {b : Budget α}
variable {w : α → Spoke}

/-- Ticket for transport charge (pole vector).
Pay at the new root. -/
def ticket (h : Ctrl u w) {x : α → Wrd Unit} (hx : WrdCtrl u x) :
    Caps u :=
  ⟨_, h.charge hx.bare⟩

@[simp] lemma ticket_apply (h : Ctrl u w) {x : α → Wrd Unit} (hx : WrdCtrl u x) (k) :
    h.ticket hx k = (w k).charge (x k) := rfl

lemma ticket_nonneg (h : Ctrl u w) {x : α → Wrd Unit} (hx : WrdCtrl u x) :
    0 ≤ h.ticket hx := fun _ => (h.valid _).charge_nonneg _

def seamCut (h : Ctrl u w) : Cut (P2.Ctrl u Seam) :=
  ⟨⟨_,h.seam⟩,fun _ => seam_nonneg _⟩

@[simp] lemma seamCut_apply (h : Ctrl u w) (k) :
    h.seamCut.val k = (w k).seam := rfl

@[simp] lemma seamCut_atIndex (h : Ctrl u w) (k) :
    h.seamCut.atIndex k = (w k).seamCut := rfl

variable (h : Ctrl b.u w) (i j : I)

open Classical in
def gate : Gate b I :=
  if i = j then .glob
  else .edge i j h.seamCut

@[simp] lemma gate_same : h.gate i i = .glob := by simp [gate]

lemma gate_move {i j : I} (ne : i ≠ j) :
    h.gate i j = .edge i j h.seamCut := by simp [gate,ne]

lemma wf_gate : (h.gate i j).WF := by
  unfold gate
  split
  · trivial
  next ne => exact ⟨ne,h.short⟩

lemma go_key (x y : Wrd Unit) (k) :
    ((w k).go i j x y).key = ((h.gate i j).key k).rev := by
  by_cases e : i = j
  · subst j; simp
  rw [h.gate_move e,go_move _ _ _ e]
  rfl

lemma go_single (x y : Wrd Unit) (k) :
    ((w k).go i j x y).op.Single ((h.gate i j).key k) := by
  simp [h.go_key]

variable {C : Context} {W : WX C} {w : W.α → Spoke} (h : Ctrl W.b.u w)
variable {x : W.α → Wrd Unit}

lemma eval_ticket (i : W.I) (hx : WrdCtrl W.b.u x) (k) :
    (W.pole i (h.ticket hx)).eval k =
      LegTwist.unary i (Pole.uniform ((w k).charge (x k))) := by
  simp [WX.pole_apply]

lemma cost_go (i j : W.I) (hx : WrdCtrl W.b.u x) (y : Wrd Unit) (k)
    (zero : i = j → w k = 0) :
    ((w k).go i j (x k) y).cost = (W.pole j (h.ticket hx)).eval k := by
  rw [Spoke.cost_go _ _ _ _ _ zero, eval_ticket]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Ctrl
