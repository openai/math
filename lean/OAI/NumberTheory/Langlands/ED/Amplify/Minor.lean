module

public import OAI.NumberTheory.Langlands.ED.Amplify.Arena

/-!
# The 2×2 minor identity for anomalies

On four factors A,B,C,D (only D possibly horizontal), evaluate a
fourth derivative which splits into two anomalies on AB, CD.
By the exterior relation it can also be read on CB, AD.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Amplify

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f g : Type}

/-- Swap left endpoints of first two derivatives with last two. -/
private theorem dxy_flip {P : MatPoly d} (h : Rect P)
    (a b c d' x y z w : d → ℂ) :
    dxy a x (dxy b y (dxy c z (dxy d' w P))) =
    dxy c x (dxy d' y (dxy a z (dxy b w P))) := by
  rw [dxy_comm b y _ c, dxy_comm d' y _ a,
    ((h.deriv _ _).deriv _ _).dxy_swap_left a, h.dxy_swap_left b,
    dxy_neg, dxy_neg, neg_neg]

variable [Fintype d] [Fintype e] [Fintype f] [Fintype g]

local notation "L" => leftRow
local notation "Rr" => rightRow

private def detEntry (P : MatPoly ((d ⊕ e) ⊕ (f ⊕ g)))
    (a b : d → ℂ) (x y : e → ℂ) (c d' : f → ℂ) (z w : g → ℂ) : ℂ :=
  dxy (L (L a)) (L (Rr x)) (dxy (L (L b)) (L (Rr y))
    (dxy (Rr (L c)) (Rr (Rr z)) (dxy (Rr (L d')) (Rr (Rr w)) P))) 0

private theorem via_flip {P : MatPoly ((d ⊕ e) ⊕ (f ⊕ g))}
    {Q : MatPoly ((f ⊕ e) ⊕ (d ⊕ g))} (hp : Rect P) (h : Relabel flip P Q)
    (a b : d → ℂ) (x y : e → ℂ) (c d' : f → ℂ) (z w : g → ℂ) :
    detEntry P a b x y c d' z w = detEntry Q c d' x y a b z w := by
  unfold detEntry
  rw [dxy_flip hp, ((((h.deriv _ _).deriv _ _).deriv _ _).deriv _ _).zero]
  simp only [flip_ll, flip_lr, flip_rl, flip_rr]

private theorem split_entry {P : MatPoly ((d ⊕ e) ⊕ (f ⊕ g))}
    {U : MatPoly (d ⊕ e)} {V : MatPoly (f ⊕ g)} (h : PolySplit U V P)
    (a b : d → ℂ) (x y : e → ℂ) (c d' : f → ℂ) (z w : g → ℂ) :
    detEntry P a b x y c d' z w = anomaly U a b x y * anomaly V c d' z w := by
  rw [anomaly, anomaly, neg_mul_neg]
  exact ((((h.right _ _).right _ _).left _ _).left _ _).zero

variable [Division] [Division.Laws] [PencilExtension.{0}] {R : Arith} [R.Coherent]
  {s : Scalar R}

theorem Ready.minor (A : Arena s d) (B : Arena s e) (C : Arena s f) {D : Arena s g}
    {p : g → Bool} {flag : Bool} (h : Ready D flag p)
    (a b : d → ℂ) (x y : e → ℂ) (c d' : f → ℂ) (z w : g → ℂ) :
    anomaly (rk (A ⍟ B)) a b x y *
        anomaly (selected (C ⍟ D) flag (adjoinTag p)) c d' z w =
    anomaly (rk (C ⍟ B)) c d' x y *
        anomaly (selected (A ⍟ D) flag (adjoinTag p)) a b z w := by
  rw [← split_entry ((h.adjoin C).split (A ⍟ B)), ← split_entry ((h.adjoin A).split (C ⍟ B))]
  apply via_flip ((h.adjoin C).adjoin (A ⍟ B)).state.toRect
  exact (move_flip ..).relabel (by rintro ((_|_)|(_|_)) <;> rfl)

omit [Fintype d] [Division] [Division.Laws] [PencilExtension] in
theorem conj_dd {P : MatPoly d} (h : RealPoly P) (x y u v : d → ℂ) :
    conj (dxy x y (dxy u v P) 0) = dxy y x (dxy v u P) 0 := by
  rw [← dxy_conj (dxy_conj h v u), star_zero]

omit [R.Coherent] in
theorem anomaly_conj (A : Arena s d) (B : Arena s e)
    (x y : d → ℂ) (u v : e → ℂ) :
    conj (anomaly (rk (A ⍟ B)) x y u v) = anomaly (rk (B ⍟ A)) u v x y := by
  have h : Relabel Sum.swap (rk (A ⍟ B)) (rk (B ⍟ A)) :=
    (A ⍟ B).ok.compare_rank (B ⍟ A).ok (Move.swap A B)
  unfold anomaly
  rw [map_neg, conj_dd (rk_state _).real,
    ((h.deriv _ _).deriv _ _).zero]
  simp only [rowAct_mark_left, rowAct_mark_right,
    show (@Sum.swap d e) ∘ Sum.inl = Sum.inr from rfl,
    show (@Sum.swap d e) ∘ Sum.inr = Sum.inl from rfl,
    rowAct_inl, rowAct_inr]

/-! For the positivity test we also need states that have been
differentiated. `Live A P Q` records a state P and its extension Q
by one copy of A, after possible square differentiations. It can be
extended with a fresh copy. -/

/-- Live pair. -/
inductive Live (A : Arena s d) {e : Type} [Fintype e] :
    MatPoly e → MatPoly (d ⊕ e) → Prop
| initial {B : Arena s e} {flag : Bool} {p : e → Bool} (h : Ready B flag p) :
    Live A (selected B flag p) (selected (A ⍟ B) flag (adjoinTag p))
| derive {P : MatPoly e} {Q : MatPoly (d ⊕ e)}
    (h : Live A P Q) (x : e → ℂ) :
    Live A (dxy x x P) (dxy (Rr x) (Rr x) Q)

namespace Live

variable {A : Arena s d} {P : MatPoly e} {Q : MatPoly (d ⊕ e)}

theorem base (h : Live A P Q) : ConeState P := by
  induction h with
  | initial h => exact h.state
  | derive _ _ ih => exact ih.deriv _

omit [R.Coherent] in
theorem split (h : Live A P Q) : PolySplit (rk A) P Q := by
  induction h with
  | initial h => exact h.split A
  | derive _ _ ih => exact ih.right _ _

/-- Further live pair by adding a fresh copy on the left.
Also records exchange and splitting from A ⍟ A. -/
structure Fresh (A : Arena s d) (P : MatPoly e) (Q : MatPoly (d ⊕ e))
    (U : MatPoly (d ⊕ d ⊕ e)) : Prop where
  live : Live A Q U
  exch : Relabel exchange U U
  assoc : ∃ V, Relabel (Equiv.sumAssoc d d e) V U ∧ PolySplit (rk (A ⍟ A)) P V

theorem fresh (h : Live A P Q) : ∃ U, Fresh A P Q U := by
  induction h with
  | @initial B _ _ h =>
      exact ⟨_, .initial (h.adjoin A),
        (move_exchange ..).relabel (by rintro (_|(_|_)) <;> rfl),
        ⟨_, (Move.assoc A A B).relabel (by rintro ((_|_)|_) <;> rfl), h.split _⟩⟩
  | derive _ x ih =>
      obtain ⟨U,h,ex,V,rv,sv⟩ := ih
      exact ⟨_, h.derive (Rr x),
        by simpa only [exchange_rr] using ex.deriv (Rr (Rr x)) (Rr (Rr x)),
        ⟨_, by simpa only [assoc_r] using rv.deriv (Rr x) (Rr x), sv.right x x⟩⟩

theorem next (h : Live A P Q) : ConeState Q :=
  h.fresh.choose_spec.live.base

variable {U : MatPoly (d ⊕ d ⊕ e)}

omit [R.Coherent]

theorem Fresh.split_second (h : Fresh A P Q U) (u v : d → ℂ) (x y : e → ℂ) :
    -dxy (L u) (Rr (Rr x)) (dxy (L v) (Rr (Rr y)) (dxy (Rr (L u)) (Rr (L u)) U)) 0 =
      dxy u u (rk A) 0 * anomaly Q u v x y := by
  rw [(((h.exch.deriv _ _).deriv _ _).deriv _ _).zero]
  simp only [exchange_l, exchange_rr, exchange_rl]
  rw [(((h.live.split.left _ _).right _ _).right _ _).zero, anomaly, mul_neg]

theorem Fresh.split_double (h : Fresh A P Q U) (u v : d → ℂ) (x : e → ℂ) :
    -dxy (L u) (Rr (L u)) (dxy (L v) (Rr (L v)) (dxy (Rr (Rr x)) (Rr (Rr x)) U)) 0 =
      anomaly (rk (A ⍟ A)) u v u v * dxy x x P 0 := by
  obtain ⟨V,r,t⟩ := h.assoc
  have eq := (((r.deriv (Rr x) (Rr x)).deriv (L (L v)) (L (Rr v))).deriv (L (L u)) (L (Rr u))).zero
  simp only [assoc_ll, assoc_lr, assoc_r] at eq
  rw [← eq, (((t.right _ _).left _ _).left _ _).zero, anomaly, neg_mul]

end Live
end OAI.NumberTheory.Langlands.ED.Amplify
