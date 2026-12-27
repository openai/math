module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.OpWeft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WeftCoherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Operations on the right input via swap

Apply `OpWeft` results for `w.swap`, `w'.swap` then transport
along `pt_swap`, `rel_swap`, `natRel_swap`. Also direct wrappers.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {L M : W.Limb}

namespace QWeft
variable {g : Glass C.R}
variable {x x' : L.wx.Tray} {y y' : M.wx.Tray} {z z' : W.Tray}
variable (w : QWeft L M g x y z) (w' : QWeft L M g x' y' z')
variable {d : L.wx.T} {e : M.wx.T} {c : W.T}

lemma rel_iff
    {s : Sat (x.slotG g) (x'.slotG g) d}
    {t : Sat (y.slotG g) (y'.slotG g) e}
    {r : Sat (z.slotG g) (z'.slotG g) c} :
    w.stack.Rel w'.stack s t r ↔
      ∀ p q, r.pt (w.stack.pt p q) ≤ w'.stack.pt (s.pt p) (t.pt q) :=
  ⟨Stack.Rel.pt,
    Stack.rel_pt (L.raysLeft M) (L.raysRight M) w'.final_blank.pm.toIsWeak
      w.left_blank.pm.spannedHigh w.right_blank.pm.spannedHigh
      w'.left_blank.pm.spannedHigh w'.right_blank.pm.spannedHigh⟩

lemma rel_swap
    {s : Sat (x.slotG g) (x'.slotG g) d}
    {t : Sat (y.slotG g) (y'.slotG g) e}
    {r : Sat (z.slotG g) (z'.slotG g) c} :
    w.swap.stack.Rel w'.swap.stack t s r ↔ w.stack.Rel w'.stack s t r := by
  rw [rel_iff, rel_iff]
  simp only [w.pt_swap,w'.pt_swap]
  exact forall_comm

lemma natRel_swap
    {s : x.slotG g ⟶ x'.slotG g} {t : y.slotG g ⟶ y'.slotG g}
    {r : z.slotG g ⟶ z'.slotG g} :
    w.swap.stack.NatRel w'.swap.stack t s r ↔ w.stack.NatRel w'.stack s t r := by
  rw [← Stack.rel_ofNat, ← Stack.rel_ofNat]
  exact w.rel_swap w'

end QWeft

variable {y y' : W.α → Wrd M.I} {z z' : W.α → Wrd W.I}

namespace Weft
variable {g : Glass C.R} {x x' : W.α → Wrd L.I}
variable (w : Weft L M x y z) (w' : Weft L M x' y' z')

lemma rel_swap {d e c}
    {s : Sat (L.wx.XG g x) (L.wx.XG g x') d}
    {t : Sat (M.wx.XG g y) (M.wx.XG g y') e}
    {r : Sat (W.XG g z) (W.XG g z') c} :
    (w.swap.stack g).Rel (w'.swap.stack g) t s r ↔ (w.stack g).Rel (w'.stack g) s t r := by
  rw [← w.swap.nil_stack, ← w'.swap.nil_stack, ← w.nil_stack, ← w'.nil_stack]
  exact (w.nil g).rel_swap (w'.nil g)

lemma natRel_swap
    {s : L.wx.XG g x ⟶ L.wx.XG g x'} {t : M.wx.XG g y ⟶ M.wx.XG g y'}
    {r : W.XG g z ⟶ W.XG g z'} :
    (w.swap.stack g).NatRel (w'.swap.stack g) t s r ↔ (w.stack g).NatRel (w'.stack g) s t r := by
  rw [← Stack.rel_ofNat, ← Stack.rel_ofNat]
  exact w.rel_swap w'

end Weft

open scoped Kronecker

variable {f : ∀ i, WOp (y i) (y' i)} {g : ∀ i, WOp (z i) (z' i)}
variable {d : M.wx.T} {e : W.T} {ps : List (Cut M.wx.T)} {rs : List (Cut W.T)}

section
variable {x : W.α → Wrd L.I}
variable (w : Weft L M x y z) (w' : Weft L M x y' z')

/-- Use with `Matches.of_gate`, `.of_works`, etc., on `w.swap`, `w'.swap`. -/
lemma Weft.swap_mat {i p ℓ}
    (h : ((g i).mat p ℓ).submatrix (w'.pair i) (w.pair i) =
      (1 : Matrix _ _ ℤ_[p]) ⊗ₖ (f i).mat p (ℓ ∘ M.e)) :
    ((g i).mat p ℓ).submatrix (w'.swap.pair i) (w.swap.pair i) =
      (f i).mat p (ℓ ∘ M.e) ⊗ₖ 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  exact (congrFun₂ h (b,a) (d,c)).trans (mul_comm _ _)

end

namespace QWeft
variable {x : L.wx.Tray}
variable (w : QWeft L M (.clear _) x ⟨y,ps⟩ ⟨z,rs⟩)
variable (w' : QWeft L M (.clear _) x ⟨y',ps⟩ ⟨z',rs⟩)
variable (h : w.toWeft.swap.Matches w'.toWeft.swap ps rs f g)
variable (hf : M.wx.station.Has ps d f) (hg : W.station.Has rs e g)
variable (hx : x.Solid)
include h hf hg hx

lemma pt_le_right (he : (L.joinMap M).lin₂ d ≤ e)
    (u : Pt x.slot) (v : Pt (M.wx.station.slot y ps)) :
    w'.stack.pt u ((M.wx.station.eval ps d f).pt v) ≤
      (W.station.eval rs e g).pt (w.stack.pt u v) := by
  rw [← w'.pt_swap, ← w.pt_swap]
  exact w.swap.pt_le w'.swap h hf hg hx he v u

lemma pt_eq_right (he : (L.joinMap M).lin₂ d = e)
    (u : Pt x.slot) (v : Pt (M.wx.station.slot y ps)) :
    w'.stack.pt u ((M.wx.station.eval ps d f).pt v) =
      (W.station.eval rs e g).pt (w.stack.pt u v) := by
  rw [← w'.pt_swap, ← w.pt_swap]
  exact w.swap.pt_eq w'.swap h hf hg hx he v u

lemma rel_right (le : e ≤ (L.joinMap M).lin₂ d) :
    w.stack.Rel w'.stack (Sat.id _) (M.wx.station.eval ps d f)
      (W.station.eval rs e g) :=
  (w.rel_swap w').mp (w.swap.rel w'.swap h hf hg hx le)

end QWeft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
