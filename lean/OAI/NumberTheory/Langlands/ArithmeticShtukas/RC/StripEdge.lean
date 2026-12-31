module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Strip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Thread
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Moving strip solutions via loom correspondence -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law Loom

variable {D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E] {L : Loom D E}

theorem Loom.Edge.pass {X : D} {Y : E} {t : L.Tag X Y} {a b : Mor X X} {c d : Mor Y Y}
    (ea : Edge t t a c) (eb : Edge t t b d) (h : Ink.Pass a b) : Ink.Pass c d := by
  obtain ⟨A,ha,ka⟩ := ea
  obtain ⟨B,hb,kb⟩ := eb
  have w : Ink.Pass A B := by
    have hf := L.fst_scales.faithful_one
    refine Ink.Pass.reflect L.fst hf (fun _ _ _ => hf.of_map_isIso) ?_
    apply pass_iso h t.fst.symm
    · apply t.fst.hom_isIso.cancel_right.mp
      simp [ha]
    · apply t.fst.hom_isIso.cancel_right.mp
      simp [hb]
  exact pass_iso (w.map L.snd) t.snd ka kb

variable {N I : Ac.{0}} [Tensor N] [Tensor I] {i : TFun N I} {U V : N}
    {w : N → D} {w' : N → E} {a : Program i U V w} {b : Program i U V w'}
    (t : ∀ X, L.Tag (w X) (w' X))
    (act : ∀ {X Y} (f : Mor (i X) (i Y)), Edge (t X) (t Y) (a.act f) (b.act f))
    (gate : Edge (t U) (t V) a.gate b.gate)
include act gate


theorem eval_edge {X Y : N} (p : Path i U V X Y) :
    Edge (t X) (t Y) (a.eval p) (b.eval p) := by
  induction p with
  | act f => exact act f
  | gate => exact gate
  | add _ _ h k => exact h.add k
  | seq _ _ h k => exact h.seq k

theorem Strip.OK.edge {ι : Type} [Fintype ι] {s : Strip i U V ι}
    {x : ι → Mor (w s.Y) (w s.Y)} {y : ι → Mor (w' s.Y) (w' s.Y)}
    (h : s.OK a x) (e : ∀ j, Edge (t s.Y) (t s.Y) (x j) (y j)) :
    s.OK b y := by
  refine Edge.pass ?_ (act s.e) h
  refine Edge.sum _ (fun j => Edge.seq ?_ (eval_edge t act gate (s.p j)))
  cases j with
  | none => exact Edge.id _
  | some j => exact e j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
