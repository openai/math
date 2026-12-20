module

public import OAI.NumberTheory.BSD.C10.Top.Audit
public import OAI.NumberTheory.BSD.C10.Top.Layout
public import OAI.NumberTheory.BSD.C10.Seat.Match
import OAI.NumberTheory.BSD.C10.Top.LayoutWord

/-!
# Word estimates from an audit

Apply layout statistics on all words and sheets. The weights on
each new sector are products multiplied by column multiplicity;
thus we get the same center formula, and the wordwise correction
form scales by column multiplicity. Width is needed (in particular)
for application of dual variation.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj C11

variable {N M : Stage}
variable [N.Full] [N.Tensor] [N.TensorFlat] [N.TensorVol]
variable [M.Full] [M.Tensor] [M.TensorFlat] [M.TensorVol]
variable [CubeAPI]
variable {c : Carrier N M} {D : N.Obj} {pair : Span (c.cube (.of Bool) D)}
variable {pos row : Type} [Fintype row]

section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {X : M.Obj} {s : c.Seat (.of I) X}
variable {d : Layout D s.coeff row pos I}
variable (hf : s.sub.frame = d.interval c pair)
include hf

lemma frame_sheet (t : Sheet X) :
    (s.sheet t).sub.frame = (d.copies t.idx).interval c pair := by
  rw [Layout.interval_copies]
  simp_rw [← hf]
  exact Subquot.frame_pi_along (fun _ : t.idx => s.sub)
    ((Direct.pi _).map (c.functor (.of I))) t.repr

end

variable [Fintype pos] [DecidableEq pos]
variable {X : M.Obj} {s : c.Seat (.of (pos × Bool)) X}
variable {d : Layout D s.coeff row pos (pos × Bool)}
variable (hf : s.sub.frame = d.interval c pair)
include hf

lemma frame_word (w : Word X (pos × Bool)) :
    (s.word w).sub.frame = (d.word w.toShape).interval c pair := by
  rw [Layout.interval_word]
  exact (s.sqIso_word w).symm.map_frame.symm.trans (by
    rw [Subquot.frame_tensor, Iso.symm_symm]
    simp_rw [hf])

namespace Audit

variable [DecidableEq row] [Nonempty pos] {S : Schedule pos row}
variable {π : c.Profile} {P : Patch} {tiny a ε : ℝ}
variable (h : Audit π pair tiny P a ε)
variable (hfit : d.LetterFit tiny S) (hq : s.q = S.center P.q)
variable {A : Atlas X (pos × Bool)} (m : s.Matches π A) (b : A.Base)

include h hfit hq m b

public theorem numbers : A.Width a ∧ A.DualRaw a P S := by
  suffices hb : ∀ (w : Word X (pos × Bool)) (t : Sheet w.obj),
      BoxField a ((A.col w).d t) (A.W w t) ∧
      DualVariation a ((A.col w).d t) (A.W w t)
        ((Nat.card t.idx : ℝ) • P.raw a S w.coord) by
    exact ⟨⟨h.ha, fun w t => (hb w t).1.width⟩, fun w t => (hb w t).2⟩
  intro w t
  let u := (d.word w.toShape).copies t.idx
  have fr := frame_sheet (frame_word hf w) t
  have ft := hfit.word_copies w.toShape t.idx
  have q : ((s.word w).sheet t).q = S.wordCenter P.q w.coord := by
    rw [Carrier.Seat.sheet_q, Carrier.Seat.word_q, hq]
    rfl
  have ce : u.Center tiny P.q a ((s.word w).sheet t).q := by
    rw [q]
    exact ft.center h.ready.nonneg h.ready.upper
  have box : BoxField a _ _ :=
    ⟨b.box w t, h.ha, (h.stats u).width (s := (s.word w).sheet t) ce fr (m.sheet w t)⟩
  refine ⟨box, ?_⟩
  rw [← ft.raw, ← q]
  exact h.dual (s := (s.word w).sheet t) u fr ce (m.sheet w t) box

end Audit
end OAI.NumberTheory.BSD.C10
