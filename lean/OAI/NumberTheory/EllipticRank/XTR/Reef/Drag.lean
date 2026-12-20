module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Grid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

def Reads {A I : NSA.Obj.{0}} (X : HFinset A → Tape A I → V.Flag) :=
  ∀ S x y, (∀ r i, i ∈ S → x r i = y r i) → X S x = X S y

theorem gate_of_focus {A I : NSA.Obj.{0}} [Testable (Tape A I)]
    {X : HFinset A → Tape A I → V.Flag} (h : Reads X) {S g T} {m : G.R} (p : Pure g S)
    (a : Focus g S → Small T m (cost (X S) (align g))) :
    Small T m (cost (X S) (align g)) := by
  rcases p with ⟨p,u | u⟩
  · have e x : X S (align g x) = X S x := by
      apply h; standardize with u; simp +contextual [Equiv.arrowCongr_apply,u]
    rw [show cost (X S) (align g) = 0 from by simp [cost,e]]
    unfold Small; rw [zero_div]; simp; trop
  · exact a ⟨p,u⟩

namespace Grid
variable {A K B R I : NSA.Obj.{0}} (w : Grid A K B R I)
variable (X : HFinset B → Tape B R → V.Flag)

/-- Form bundle cube by replacing each label with its block, and routing
inputs accordingly. -/
def drag (S) (x) := X (block w S) (write w x)

@[legal] theorem legal_drag : Legal (@drag G κ C) := by unfold drag; legal

variable {X} (h : Reads X)
include h

theorem drag_reads : Reads (drag w X) := by
  intro S x y a; apply h
  intro r j m; obtain ⟨k,_,i,n,rfl⟩ := (mem w ..).mp m
  simpa using a (row w r k) i n

theorem drag_read (S x) : drag w X S (read w x) = X (block w S) x := by
  apply h; intro r j m; obtain ⟨k,_,i,_,rfl⟩ := (mem w ..).mp m; simp

variable [Testable (Tape B R)] [Testable (Tape A I)] (lx : Legal X)
include lx

theorem drag_ex (S r) :
    ex (drag w X S) (drag w X ∅) r = ex (X (block w S)) (X ∅) r := by
  unfold ex; rw [← (balanced w).reindex _]; simp [drag_read w h]

theorem drag_d (S T) :
    d2 (drag w X S) (drag w X T) = d2 (X (block w S)) (X (block w T)) := by
  unfold d2; rw [← (balanced w).reindex _]; simp [drag_read w h]

theorem drag_gap (a b c d) :
    gap (drag w X a) (drag w X b) (drag w X c) (drag w X d) =
    gap (X (block w a)) (X (block w b)) (X (block w c)) (X (block w d)) := by
  simp [gap,drag_d w h lx]

theorem drag_perm (S p) :
    d2 (drag w X S) (fun x => drag w X (himage p S) (align (sew p) x)) =
    d2 (X (block w S)) (fun x => X (himage (move w p) (block w S))
      (align (sew (move w p)) x)) := by
  unfold d2; rw [← (balanced w).reindex _]
  simp [← route_move,drag_read w h,move_block]

theorem drag_gate (S g) :
    cost (drag w X S) (align g) = cost (X (block w S)) (align (push w g)) := by
  unfold cost; rw [← (balanced w).reindex _]
  have d x : drag w X S (align g (read w x)) =
      X (block w S) (align (push w g) x) := by
    apply h
    intro r j m; obtain ⟨k,u,i,_,rfl⟩ := (mem w ..).mp m
    simpa using (route_gate w g x r k i u).symm
  simp [d,drag_read w h]
