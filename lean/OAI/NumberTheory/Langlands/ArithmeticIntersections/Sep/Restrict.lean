module

public import OAI.NumberTheory.Langlands.AssemblyImage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Trace.TraceMap
public import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Restricting an arithmetic image

Along a row functor, assuming stepwise embeddings preserving caps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open LMS
attribute [local instance] Measured.rows

variable {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : Step → LMS C} {X : Step → LMS D}
  {R : Arith} {Y : LMS R.G} {w : ℝ}

private lemma pull_proj (G : LMS D) (f : RowFun C D) {A B : Row C}
    (h : A.Same B) (x : (G.pull f) h.sum) :
    (G.pull f).proj h x =
      G.proj (f.same h) (G.act (f.sumIso h).symm x) := by
  have e (p : (G.pull f) A) (q : (G.pull f) B) :
      x ≤ (G.pull f).sum h p q ↔ G.act (f.sumIso h).symm x ≤ G.sum (f.same h) p q := by
    rw [pull_sum, ← G.act_le_act (f.sumIso h).symm, act_symm_act]
  simp only [proj, e]
  rfl

def Trace.pull {G : LMS D} (tr : Trace X G) (f : RowFun C D) :
    Trace (fun j => (X j).pull f) (G.pull f) where
  gives {A} x p := tr.gives (A := f.row A) x p
  zero _ := tr.zero _
  act hx e := tr.act hx (f.rowIso e)
  shift hx := tr.shift hx
  sum hx hy h := tr.act (tr.sum hx hy (f.same h)) (f.sumIso h)
  mul hx hy := tr.act (tr.mul hx hy) (f.mulIso _ _)
  sup hx hy := tr.sup hx hy
  inf hx hy := tr.inf hx hy
  proj h _ _ hx := by
    simp only [pull_proj]
    exact tr.proj _ (tr.act hx _)
  lim := tr.lim
  small := tr.small
  metric hx hy := tr.metric hx hy

def changeTarget (Y : LMS R.G) (f : RowFun C D) (g : RowFun D R.B) :
    Embedding (Y.pull (generize (f.seq g))) ((Y.pull (generize g)).pull f) :=
  ((Y.seqPull (f.seq g) _).trans ((Y.pull _).seqPull f g)).trans ((Y.pullSeq g _).pull f)

def Flow.Image.restrict
    {Fc : Flow S w} {Fd : Flow X w} {rd : Readout Y}
    (I : Fd.Image rd) (f : RowFun C D)
    (e : ∀ j, Embedding (S j) ((X j).pull f))
    (cap : ∀ {A x c}, Fc.cap x c → Fd.cap (A := f.row A) (fun j t => e j (x j t)) c) :
    Fc.Image rd where
  T := f.seq I.T
  neutral A := I.neutral (f A)
  tr := ((I.tr.pull f).pre e).restrict (changeTarget Y f I.T)
  traced hx := I.traced (cap hx)
  degree hx _ h := by
    simpa only [RowFun.row_dim] using! I.degree (cap hx) h
  v := I.v
  weight := I.weight
  calibrate := by
    intro A x c hx _ h _ _ hy _ k t ht he
    apply I.calibrate (cap hx) h (cap hy) k ht
    filter_upwards [he] with i hi
    rw [hi]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
