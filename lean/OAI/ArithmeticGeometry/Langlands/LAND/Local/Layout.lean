module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Relay
public import OAI.ArithmeticGeometry.Langlands.LAND.Slot
public import OAI.NumberTheory.Langlands.RepeatBasic

/-! # Slot indexing on a clock -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands.ArithmeticIntersections Filter _root_.Topology
open scoped NumberTheory.Langlands.Ac
open Measurements Slot
open scoped NNRat

variable {I : Type}

structure Layout (c : Clock I) where
  len : I → ℕ
  n : ℚ≥0 → I → ℕ
  scale : I → ℝ
  pos i : 0 < scale i
  Ok : ℚ≥0 → I → Prop
  lab {t i} : Ok t i → Bits (len i) (n t i) ≃ (c.binary t).idx i
  cal {t i} : Ok t i → n t i * scale i ^ 2 = (t : ℝ) * Real.log 2
  ae t : ∀ᶠ i in c.U.f, Ok t i

namespace Layout

open NumberTheory.Langlands

variable {c : Clock I} (L : Layout c)

abbrev idx (t : ℚ≥0) (i : I) := Bits (L.len i) (L.n t i)

structure Ready (t u : ℚ≥0) (i : I) : Prop where
  left : L.Ok t i
  right : L.Ok u i
  both : L.Ok (t+u) i
  energy : ((c.binary t).tensor (c.binary u)).energy i = (c.binary (t+u)).energy i

lemma ae_ready (t u : ℚ≥0) : ∀ᶠ i in c.U.f, L.Ready t u i := by
  filter_upwards [L.ae t, L.ae u, L.ae (t+u), (c.same_binary_add t u).1] with i a b d h
  exact ⟨a, b, d, h⟩

def fold (l k k' : ℕ) {m} (h : m = k+k') :
    Bits l k × Bits l k' ≃ Bits l m := h.symm ▸ (unroll l k k').symm

variable {t u : ℚ≥0} {i : I}

lemma n_add (h : L.Ready t u i) : L.n (t+u) i = L.n t i + L.n u i := by
  apply (Nat.cast_injective (R := ℝ))
  apply mul_right_cancel₀ (pow_ne_zero 2 (L.pos i).ne')
  rw [Nat.cast_add, add_mul, L.cal h.left, L.cal h.right, L.cal h.both,
    NNRat.cast_add, add_mul]

def splice (h : L.Ready t u i) : L.idx t i × L.idx u i ≃ L.idx (t+u) i :=
  fold _ _ _ (L.n_add h)

def stitch (h : L.Ready t u i) :
    ((c.binary t).tensor (c.binary u)).idx i ≃ (c.binary (t+u)).idx i :=
  ((L.lab h.left).prodCongr (L.lab h.right)).symm.trans
    ((L.splice h).trans (L.lab h.both))

lemma stitch_lab (h : L.Ready t u i) (a : L.idx t i) (b : L.idx u i) :
    L.stitch h (L.lab h.left a, L.lab h.right b) = L.lab h.both (L.splice h (a,b)) := by
  let e := (L.lab h.left).prodCongr (L.lab h.right)
  exact congrArg (fun x => L.lab h.both (L.splice h x)) (e.symm_apply_apply (a,b))

def relay (t u : ℚ≥0) :
    Relay ((c.binary t).tensor (c.binary u)) (c.binary (t+u)) (L.Ready t u) :=
  Relay.perm (L.ae_ready ..) (fun _ h => h.energy) (fun _ => L.stitch)

lemma relay_m (h : L.Ready t u i) : (L.relay t u).m i = moveMatrix (L.stitch h) :=
  Relay.perm_m _ h

abbrev Gate (c : Clock I) (t : ℚ≥0) := Relay (c.binary t) (c.binary t) (fun _ => True)

def gate (h : L.Ok t i) (g : Gate c t) : MatIso (L.idx t i) (L.idx t i) :=
  (g.mat trivial).pull (L.lab h) (L.lab h)

lemma gate_mat (h : L.Ok t i) (g : Gate c t) (a b : L.idx t i) :
    (L.gate h g).mat a b = g.m i (L.lab h a) (L.lab h b) := rfl

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C} {E : Type}

lemma fold_both (l k k' : ℕ) {m} (h : m = k+k') (z : Cloud S E l) (y : E) :
    S.gate (.ofEquiv (fold l k k' h)) (z.both k k' y) = z.x m y := by
  subst m
  change S.gate (.ofEquiv (unroll ..).symm) (S.gate _ _) = _
  rw [MatIso.ofEquiv_symm, S.gate_symm_gate]

lemma splice_both (h : L.Ready t u i) (z : Cloud S E (L.len i)) (y : E) :
    S.gate (.ofEquiv (L.splice h)) (z.both (L.n t i) (L.n u i) y) = z.x _ y :=
  fold_both _ _ _ (L.n_add h) z y

end Layout
end OAI.ArithmeticGeometry.Langlands.LAND.Local
