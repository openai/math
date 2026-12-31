module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Paths: words with a single low gate

Only a single low coefficient is moved in the collision lemma.
A path can make repeated use of that gate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {N I L D E K : Ac.{0}} [Tensor N] [Tensor I] [Tensor L] [Tensor K]

inductive Path (i : TFun N I) (U V : N) : N → N → Type where
| act {X Y} : Mor (i X) (i Y) → Path i U V X Y
| gate : Path i U V U V
| add {X Y} : Path i U V X Y → Path i U V X Y → Path i U V X Y
| seq {X Y Z} : Path i U V X Y → Path i U V Y Z → Path i U V X Z

structure Program (i : TFun N I) (U V : N) (w : N → D) where
  act {X Y} : Mor (i X) (i Y) → Mor (w X) (w Y)
  gate : Mor (w U) (w V)

variable {i : TFun N I} {l : TFun N L}
  {X Y Z U V : N} {w : N → D}

namespace Program

variable (a : Program i U V w)

def eval (p : Path i U V X Y) : Mor (w X) (w Y) :=
  Path.rec (motive := fun X Y _ => Mor (w X) (w Y))
    a.act a.gate (fun _ _ x y => x+y) (fun _ _ x y => x ≫ₐ y) p

@[simp] theorem eval_act (f : Mor (i X) (i Y)) : a.eval (.act f) = a.act f := rfl
@[simp] theorem eval_gate : a.eval .gate = a.gate := rfl

@[simp] theorem eval_add (p q : Path i U V X Y) :
    a.eval (.add p q) = a.eval p + a.eval q := rfl

@[simp] theorem eval_seq (p : Path i U V X Y) (q : Path i U V Y Z) :
    a.eval (.seq p q) = a.eval p ≫ₐ a.eval q := rfl

def post (F : AF D E) : Program i U V (fun X => F (w X)) where
  act f := F.map (a.act f)
  gate := F.map a.gate

theorem post_eval (F : AF D E) (p : Path i U V X Y) :
    (a.post F).eval p = F.map (a.eval p) := by
  induction p with
  | act | gate => rfl
  | add _ _ h k => rw [eval_add,eval_add,h,k,F.map_add]
  | seq _ _ h k => rw [eval_seq,eval_seq,h,k,F.map_seq]

theorem intertwine {w' : N → D} (b : Program i U V w')
    (t : ∀ X, Mor (w X) (w' X))
    (ha : ∀ {X Y} (f : Mor (i X) (i Y)), a.act f ≫ₐ t Y = t X ≫ₐ b.act f)
    (hg : a.gate ≫ₐ t V = t U ≫ₐ b.gate)
    (p : Path i U V X Y) :
    a.eval p ≫ₐ t Y = t X ≫ₐ b.eval p := by
  induction p with
  | act => exact ha _
  | gate => exact hg
  | add _ _ h k => rw [eval_add,eval_add,Mor.add_seq,h,k,Mor.seq_add]
  | seq _ _ h k => rw [eval_seq,eval_seq,Mor.seq_assoc,k,← Mor.seq_assoc,h,Mor.seq_assoc]

end Program

structure Gate (l : TFun N L) where
  U : N
  V : N
  arrow : Mor (l U) (l V)

def Arena.program (r : Arena i l K) (g : Gate l) : Program i g.U g.V r.wire where
  act := r.active.cast
  gate := r.low.cast g.arrow

def Compiles (g : Gate l) (s : Path i g.U g.V X Y) (p : Word i l X Y) : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] (r : Arena i l K), (r.program g).eval s = r.sub.eval p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
