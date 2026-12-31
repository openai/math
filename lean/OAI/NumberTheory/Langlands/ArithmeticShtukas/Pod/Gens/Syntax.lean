module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod

/-!
# Polynomial syntax

A free finite syntax with levels and primitive declarations. Right
whiskering is retained since primitive inputs may live on only some
of the wires. Moves do not need to be part of the syntax when those
inputs are free of the store.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod

open scoped Ac

/-- Primitive declarations. All moves fix them. They admit change of
level and rotations; no coherence laws (apart from semantics) required. -/
structure Gens (B : Cloud) (D : DiskChart) where
  Prim (n : ℕ) (X Y : B.N) : Type
  eval {n : ℕ} {X Y : B.N} (P : Prim n X Y) (z : D.Pt) : B.W.Mat X Y
  free {n X Y} (P : Prim n X Y) (m : B.S.Move) (z : D.Pt) :
    B.R.stored.move m (eval P z) = eval P z
  lift {n n' : ℕ} (h : n ≤ n') {X Y} : Prim n X Y → Prim n' X Y
  rot {n X Y} (g : D.Spin) : Prim n X Y → Prim n X Y
  eval_lift {n n' : ℕ} (h : n ≤ n') {X Y} (P : Prim n X Y) (z : D.Pt) :
    eval (lift h P) z = eval P z
  eval_rot {n X Y} (g : D.Spin) (P : Prim n X Y) (z : D.Pt) :
    eval (rot g P) z = eval P (D.rot g z)
  reps (n : ℕ) (g : D.Spin) :
    ∃ h ∈ D.patch n, ∀ {X Y} (P : Prim n X Y) (z : D.Pt),
      eval P (D.rot g z) = eval P (D.rot h z)

namespace Gens

variable {B : Cloud} {D : DiskChart} (G : Gens B D)

/-- Expressions at one level, with variable wires. -/
inductive Expr (n : ℕ) : B.N → B.N → Type
  | prim {X Y} (P : G.Prim n X Y) : Expr n X Y
  | const {X Y} (f : B.W.Mat X Y) : Expr n X Y
  | add {X Y} (a b : Expr n X Y) : Expr n X Y
  | seq {X Y Z} (a : Expr n X Y) (b : Expr n Y Z) : Expr n X Z
  | wr {X Y} (a : Expr n X Y) (Z : B.N) : Expr n (X ⊗ₒ Z) (Y ⊗ₒ Z)

variable {G} {n n' : ℕ} {X Y : B.N}

namespace Expr

/-- Pointwise matrix semantics. -/
@[simp]
def eval : {X Y : B.N} → G.Expr n X Y → D.Pt → B.W.Mat X Y
  | _, _, .prim P, z => G.eval P z
  | _, _, .const f, _ => f
  | _, _, .add a b, z => a.eval z + b.eval z
  | _, _, .seq a b, z => a.eval z ≫ₐ b.eval z
  | _, _, .wr a Z, z => B.R.active.wr (a.eval z) Z

def lift (h : n ≤ n') : {X Y : B.N} → G.Expr n X Y → G.Expr n' X Y
  | _, _, .prim P => .prim (G.lift h P)
  | _, _, .const f => .const f
  | _, _, .add a b => .add (a.lift h) (b.lift h)
  | _, _, .seq a b => .seq (a.lift h) (b.lift h)
  | _, _, .wr a Z => .wr (a.lift h) Z

@[simp]
lemma eval_lift (h : n ≤ n') (a : G.Expr n X Y) (z : D.Pt) :
    (a.lift h).eval z = a.eval z := by
  induction a <;> simp [lift, G.eval_lift, *]

def rot (g : D.Spin) : {X Y : B.N} → G.Expr n X Y → G.Expr n X Y
  | _, _, .prim P => .prim (G.rot g P)
  | _, _, .const f => .const f
  | _, _, .add a b => .add (a.rot g) (b.rot g)
  | _, _, .seq a b => .seq (a.rot g) (b.rot g)
  | _, _, .wr a Z => .wr (a.rot g) Z

@[simp]
lemma eval_rot (g : D.Spin) (a : G.Expr n X Y) (z : D.Pt) :
    (a.rot g).eval z = a.eval (D.rot g z) := by
  induction a <;> simp [rot, G.eval_rot, *]

def move (m : B.S.Move) : {X Y : B.N} → G.Expr n X Y → G.Expr n X Y
  | _, _, .prim P => .prim P
  | _, _, .const f => .const (B.R.stored.move m f)
  | _, _, .add a b => .add (a.move m) (b.move m)
  | _, _, .seq a b => .seq (a.move m) (b.move m)
  | _, _, .wr a Z => .wr (a.move m) Z

@[simp]
lemma eval_move (m : B.S.Move) (a : G.Expr n X Y) (z : D.Pt) :
    (a.move m).eval z = B.R.stored.move m (a.eval z) := by
  induction a <;> simp [move, G.free, *]

def wl (Z : B.N) (a : G.Expr n X Y) : G.Expr n (Z ⊗ₒ X) (Z ⊗ₒ Y) :=
  .seq (.const (B.W.wire.map (tBraid Z X).hom))
    (.seq (a.wr Z) (.const (B.W.wire.map (tBraid Z Y).inv)))

@[simp] lemma eval_wl (Z : B.N) (a : G.Expr n X Y) (z : D.Pt) :
    (a.wl Z).eval z = B.R.active.wl Z (a.eval z) := by simp [wl, Active.wl]

/-- Supports every coefficient. Stronger than a support of the denotation. -/
@[simp]
def Uses (r : B.S.Region) : {X Y : B.N} → G.Expr n X Y → Prop
  | _, _, .prim _ => True
  | _, _, .const f => B.R.stored.Supports r f
  | _, _, .add a b => a.Uses r ∧ b.Uses r
  | _, _, .seq a b => a.Uses r ∧ b.Uses r
  | _, _, .wr a _ => a.Uses r

lemma Uses.mono {r t : B.S.Region} {a : G.Expr n X Y}
    (h : a.Uses r) (hrt : r ≤ t) : a.Uses t := by
  induction a <;> simp only [Uses] at h ⊢
  case const => exact h.mono hrt
  case add i j => exact ⟨i h.1, j h.2⟩
  case seq i j => exact ⟨i h.1, j h.2⟩
  case wr i => exact i h

lemma tiny (a : G.Expr n X Y) : ∃ r, B.S.Tiny r ∧ a.Uses r := by
  induction a <;> simp only [Uses]
  case prim => exact ⟨_, B.S.tiny_bot, trivial⟩
  case const => exact B.R.stored.exists_tiny _
  case wr i => exact i
  all_goals
    rename_i i j
    obtain ⟨_,t,h⟩ := i
    obtain ⟨_,u,g⟩ := j
    exact ⟨_, t.sup u, h.mono le_sup_left, g.mono le_sup_right⟩

lemma Uses.eval {r : B.S.Region} {a : G.Expr n X Y} (h : a.Uses r) (z : D.Pt) :
    B.R.stored.Supports r (a.eval z) := by
  induction a <;> simp only [Uses] at h <;> rw [Expr.eval]
  case prim => intro _ _ _; rw [G.free, G.free]
  case const => exact h
  case add i j => exact (i h.1).add (j h.2)
  case seq i j => exact (i h.1).seq (j h.2)
  case wr i => exact (i h).wr _

lemma separates (z w : D.Pt)
    (h : ∀ {X Y} (P : G.Prim n X Y), G.eval P z = G.eval P w) (a : G.Expr n X Y) :
    a.eval z = a.eval w := by
  induction a <;> simp [*]

end Expr

/-- The pod generated by the declarations. -/
def pod (G : Gens B D) : Pod B D where
  At n {X Y} f := ∃ a : G.Expr n X Y, a.eval = f
  grow {_ _} h {_ _ _} := by rintro ⟨a,rfl⟩; exact ⟨a.lift h, funext (a.eval_lift _)⟩
  at_const _ {_ _} f := ⟨.const f, by funext; rw [Expr.eval]⟩
  at_seq {_ _ _ _ _ _} := by
    rintro ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a.seq b, by funext; rw [Expr.eval]⟩
  at_add {_ _ _ _ _} := by
    rintro ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a.add b, by funext; rw [Expr.eval]⟩
  at_wl X := by rintro ⟨a,rfl⟩; exact ⟨a.wl X, funext (a.eval_wl _)⟩
  at_wr X := by rintro ⟨a,rfl⟩; exact ⟨a.wr X, by funext; rw [Expr.eval]⟩
  at_move m := by rintro ⟨a,rfl⟩; exact ⟨a.move m, funext (a.eval_move _)⟩
  at_rot g := by rintro ⟨a,rfl⟩; exact ⟨a.rot g, funext (a.eval_rot _)⟩
  tiny {_ _ _ _} := by
    rintro ⟨a,rfl⟩
    obtain ⟨_,t,h⟩ := a.tiny
    exact ⟨_,t,h.eval⟩
  reps n g := by
    obtain ⟨h,i,j⟩ := G.reps n g
    refine ⟨h,i,?_⟩
    rintro _ _ _ ⟨a,rfl⟩ z
    exact a.separates _ _ (fun P => j P z)

lemma Expr.at_eval (a : G.Expr n X Y) : G.pod.At n a.eval := ⟨a,rfl⟩

lemma at_prim (P : G.Prim n X Y) : G.pod.At n (G.eval P) :=
  ⟨.prim P, by funext; rw [Expr.eval]⟩

end Gens
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pod
