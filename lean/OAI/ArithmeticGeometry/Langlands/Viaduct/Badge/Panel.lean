module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Dance
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Seat
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Spin.Flip
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Stamp
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Panels: uniform stage wires
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Spin Mosaic Grid Port

variable (S : WireSys W)

/-- All stage members seated on the same wires. -/
structure Panel where
  R : W
  C : W
  massR : S.mass R = 1
  massC : S.mass C = 1
  P : ℕ → ℕ → S.pred (R ⊗ₒ C)

abbrev Rack (X Y : W) := Sleeve (fun _ : ℕ => X) Y

variable {S} {X Y : W}

abbrev Panel.ins (b : Panel S) : Bolts S :=
  ⟨fun _ => b.R, fun _ => b.C, fun _ => b.massR, fun _ => b.massC, b.P⟩

abbrev Panel.deck (b : Panel S) (s t : ℕ → ℕ) (u : Rack b.R X)
    (v : Rack b.C Y) (z : Edge) : S.pred (X ⊗ₒ Y) :=
  seat S (u.p z.1) (v.p z.2) (b.P (s z.1) (t z.2))

variable {L : WireSys W} {r : Word → ℝ}

lemma panel (pk : Packs S.mass) {p : Bolts S} {j : S.Emb L}
    (a : Arrives r p) (g : Sticks j p) :
    ∃ b : Panel S, Arrives r b.ins ∧ Sticks j b.ins := by
  obtain ⟨X, mx, ⟨u⟩⟩ := pk p.R p.massR
  obtain ⟨Y, my, ⟨v⟩⟩ := pk p.C p.massC
  let b : Panel S := ⟨X, Y, mx, my, fun i k => seat S (u.p i) (v.p k) (p.P i k)⟩
  refine ⟨b, ?_, ?_⟩
  · intro w ε he
    obtain ⟨N, h⟩ := a w ε he
    refine ⟨N, ?_⟩
    intro s t hs ht U V mu mv y z
    have f : b.ins.read s t y z = p.read s t
        (y.pre (fun i => u.p (s i))) (z.pre (fun k => v.p (t k))) :=
      funext fun e => seat_seat S _ _ _ (y.p e.1) (z.p e.2)
    rw [f]
    exact h s t hs ht U V mu mv _ _
  · intro ε he
    exact (g ε he).mono fun n h => h.port _ _ (p.massR n) (p.massC n) mx my

variable (S)

/-- Turn a cut. -/
def reverseEdge (A : S.pred (X ⊗ₒ Y)) :=
  S.ten.port (.ofIso (tBraid X Y)) A

lemma reverseEdge_seat {X' Y'} (p : Port X X') (q : Port Y Y') (A : S.pred (X ⊗ₒ Y)) :
    reverseEdge S (seat S p q A) = seat S q p (reverseEdge S A) := by
  unfold reverseEdge seat
  rw [← S.ten.port_trans, ← S.ten.port_trans, tensor_braid]

lemma rk_reverseEdge (A : S.pred (X ⊗ₒ Y)) : rk (reverseEdge S A) = rk A := by
  rw [reverseEdge, S.ten.port_ofIso, S.rk_map_hom]

lemma dist_reverseEdge (A B : S.pred (X ⊗ₒ Y)) :
    dist (reverseEdge S A) (reverseEdge S B) = dist A B := by
  rw [reverseEdge, reverseEdge, S.ten.port_ofIso, S.ten.port_ofIso, S.dist_map_hom]

variable {S}

def Panel.transpose (b : Panel S) : Panel S :=
  ⟨_, _, b.massC, b.massR, fun j i => reverseEdge S (b.P i j)⟩

lemma Panel.transposed {b : Panel S} (a : Arrives r b.ins) :
    Arrives (swapRate r) b.transpose.ins := by
  intro w ε he
  obtain ⟨N, h⟩ := a (w.paint Prod.swap) ε he
  refine ⟨N, ?_⟩
  intro s t hs ht X Y mx my u v
  have g := h t s ht hs Y X my mx v u
  have f : reverseEdge S ((w.paint Prod.swap).eval (b.ins.read t s v u)) =
      w.eval (b.transpose.ins.read s t u v) := by
    rw [Expr.eval_paint, reverseEdge, port_eval]
    refine congrArg w.eval (funext fun e => ?_)
    exact reverseEdge_seat S (v.p e.2) (u.p e.1) (b.P (t e.2) (s e.1))
  rw [← f, rk_reverseEdge]; exact g

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
