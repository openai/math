module

public import OAI.NumberTheory.Langlands.ED.Anomaly

/-!
# Tensor calculus for cone states coming from box products

We always adjoin a new factor on the left. The rightmost arena
is either ordinary (rank), or horizontal / horizontally scalable
(then degree weight-two). In either case the resulting state
polynomial is functorial under permutation and reassociation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Amplify

open ArithmeticIntersections

variable [Division] {R : Arith}

/-- Family with zero in the domain. -/
structure Arena (s : Scalar R) (d : Type) [Fintype d] where
  D : Set (Width d)
  A : Diagram d R.B
  ok : s.Family D A
  zero : 0 ∈ D

variable {s : Scalar R} {d e f g : Type} [Fintype d] [Fintype e] [Fintype f] [Fintype g]
  (A : Arena s d) (B : Arena s e) (C : Arena s f) (D : Arena s g)

def Move (σ : d → e) : Prop :=
  Compares A.D A.A B.D B.A (markMatrix σ)

variable [Division.Laws] [PencilExtension.{0}]

/-- Product of arenas. -/
def prod : Arena s (d ⊕ e) :=
  ⟨_, _, A.ok.prod B.ok, zero_mem_joint A.zero B.zero⟩

scoped infixr:70 " ⍟ " => prod

namespace Move

omit [PencilExtension] in
theorem refl : Move A A id := Compares.id

omit [PencilExtension] in
theorem trans {A B C} {σ : d → e} {τ : e → f}
    (h : Move (s := s) A B σ) (k : Move B C τ) :
    Move A C (τ ∘ σ) := Compares.comp h k

theorem tensor {A B C D} {σ : d → e} {τ : f → g}
    (h : Move (s := s) A B σ) (k : Move (s := s) C D τ) :
    Move (A ⍟ C) (B ⍟ D) (Sum.map σ τ) := by
  rw [Move, markMatrix_sum]
  exact Compares.box h k (A.ok.isBox C.ok) (B.ok.isBox D.ok) A.ok.effective
    A.ok.upper.domain C.ok.upper.domain B.ok.upper D.ok.upper

theorem swap : Move (A ⍟ B) (B ⍟ A) Sum.swap :=
  (A.ok.isBox B.ok).swap (B.ok.isBox A.ok) A.ok.effective A.ok.upper B.ok.upper

theorem assoc : Move ((A ⍟ B) ⍟ C) (A ⍟ B ⍟ C) (Equiv.sumAssoc d e f) :=
  ((A ⍟ B).ok.isBox C.ok).assoc (A.ok.isBox (B ⍟ C).ok)
    (A.ok.isBox B.ok) (B.ok.isBox C.ok) A.ok.effective A.ok.upper B.ok.upper C.ok.upper

theorem unassoc : Move (A ⍟ B ⍟ C) ((A ⍟ B) ⍟ C) (Equiv.sumAssoc d e f).symm := by
  convert
    (((((refl A).tensor (swap B C)).trans (swap ..)).trans (assoc C B A)).trans
      ((refl C).tensor (swap B A))).trans (swap ..) using 1
  funext i
  rcases i with _|(_|_) <;> rfl

end Move

/-- Swap first two factors. -/
def exchange : d ⊕ e ⊕ f → e ⊕ d ⊕ f :=
  Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))

theorem move_exchange : Move (A ⍟ B ⍟ C) (B ⍟ A ⍟ C) exchange := by
  convert ((Move.unassoc A B C).trans ((Move.swap A B).tensor (.refl C))).trans (.assoc ..) using 1
  funext i
  rcases i with _|(_|_) <;> rfl

/-- Swap first and third. -/
def flip : (d ⊕ e) ⊕ (f ⊕ g) → (f ⊕ e) ⊕ (d ⊕ g) :=
  Sum.elim
    (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
    (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))

theorem move_flip : Move ((A ⍟ B) ⍟ C ⍟ D) ((C ⍟ B) ⍟ A ⍟ D) flip := by
  convert (((((Move.swap A B).tensor (.refl (C ⍟ D))).trans (.assoc ..)).trans
    ((Move.refl B).tensor (move_exchange A C D))).trans
      (.unassoc ..)).trans ((Move.swap B C).tensor (.refl (A ⍟ D))) using 1
  funext i
  rcases i with (_|_)|(_|_) <;> rfl

/-- Polynomial type shorthand. -/
abbrev MatPoly (d : Type) := Matrix d d ℂ → ℂ

def rk : MatPoly d := euler brank A.D A.A

omit [Division.Laws] in
theorem rk_state : ConeState (rk A) := A.ok.rank_state A.zero

theorem rk_split : PolySplit (rk A) (rk B) (rk (A ⍟ B)) :=
  A.ok.split_rank B.ok (A.ok.isBox B.ok)

/-- Weight polynomial selector (true = degree weight, false = rank). -/
def selected (flag : Bool) (p : d → Bool) : MatPoly d :=
  if flag then weight p (euler bdeg A.D A.A) else rk A

def Ready (flag : Bool) (p : d → Bool) : Prop :=
  flag = true → s.Scales p A.D A.A

/-- Tag after adjoining. -/
def adjoinTag (p : e → Bool) : d ⊕ e → Bool := Sum.elim (fun _ => false) p

variable {B} {flag : Bool} {p : e → Bool}

theorem Ready.split (h : Ready B flag p) :
    PolySplit (rk A) (selected B flag p) (selected (A ⍟ B) flag (adjoinTag p)) := by
  cases flag
  · exact rk_split A B
  · exact (h rfl).split_weight A.ok (A.ok.isBox B.ok)

section

variable [R.Coherent]

omit [Division.Laws] in
theorem Ready.state (h : Ready B flag p) : ConeState (selected B flag p) := by
  cases flag
  · exact rk_state B
  · exact (h rfl).state

theorem Ready.adjoin (h : Ready B flag p) : Ready (A ⍟ B) flag (adjoinTag p) :=
  fun hf => (h hf).adjoin A.ok A.zero (A.ok.isBox B.ok)

end

/-- Reindexing relation. -/
def Relabel (σ : d → e) (P : MatPoly d) (Q : MatPoly e) : Prop :=
  ∀ W, P W = Q (matAct (markMatrix σ) W)

omit [Division] [Division.Laws] [PencilExtension] [Fintype e] in
theorem Relabel.zero {σ : d → e} {P : MatPoly d} {Q : MatPoly e}
    (h : Relabel σ P Q) : P 0 = Q 0 := by rw [h, map_zero]

omit [Division] [Division.Laws] [PencilExtension] [Fintype e] in
theorem Relabel.deriv {σ : d → e} {P : MatPoly d} {Q : MatPoly e}
    (h : Relabel σ P Q) (x y : d → ℂ) :
    Relabel σ (dxy x y P)
      (dxy (rowAct (markMatrix σ) x) (rowAct (markMatrix σ) y) Q) :=
  dxy_matAct _ h x y

omit [Division.Laws] in
theorem Move.relabel {A} {q : d → Bool} {σ : d → e}
    (h : Move A B σ) (hp : ∀ i, q i = p (σ i)) :
    Relabel σ (selected A flag q) (selected B flag p) := by
  cases flag
  · exact A.ok.compare_rank B.ok h
  · intro W
    change weight q _ _ = weight p _ _
    simp only [weight, stretch_matAct_mark hp, A.ok.compare_degree B.ok h]

omit [Division] [Division.Laws] [PencilExtension]

omit [Fintype f] in
theorem rowAct_ll (x : d → ℂ) :
    rowAct (markMatrix (Sum.inl ∘ Sum.inl : d → (d ⊕ e) ⊕ f)) x =
      leftRow (leftRow x) := by
  rw [← rowAct_mark_left, rowAct_inl]

omit [Fintype f] in
theorem rowAct_lr (x : e → ℂ) :
    rowAct (markMatrix (Sum.inl ∘ Sum.inr : e → (d ⊕ e) ⊕ f)) x =
      leftRow (rightRow x) := by
  rw [← rowAct_mark_right, rowAct_inl]

omit [Fintype d] in
theorem rowAct_rl (x : e → ℂ) :
    rowAct (markMatrix (Sum.inr ∘ Sum.inl : e → d ⊕ e ⊕ f)) x =
      rightRow (leftRow x) := by
  rw [← rowAct_mark_left, rowAct_inr]

omit [Fintype d] in
theorem rowAct_rr (x : f → ℂ) :
    rowAct (markMatrix (Sum.inr ∘ Sum.inr : f → d ⊕ e ⊕ f)) x =
      rightRow (rightRow x) := by
  rw [← rowAct_mark_right, rowAct_inr]

theorem exchange_l (x : d → ℂ) :
    rowAct (markMatrix (@exchange d e f)) (leftRow x) =
      rightRow (leftRow x) := by
  rw [rowAct_mark_left]
  exact rowAct_rl x

theorem exchange_rl (x : e → ℂ) :
    rowAct (markMatrix (@exchange d e f)) (rightRow (leftRow x)) =
      leftRow x := by
  rw [rowAct_mark_right, rowAct_mark_left]
  exact rowAct_inl x

theorem exchange_rr (x : f → ℂ) :
    rowAct (markMatrix (@exchange d e f)) (rightRow (rightRow x)) =
      rightRow (rightRow x) := by
  rw [rowAct_mark_right, rowAct_mark_right]
  exact rowAct_rr x

theorem assoc_ll (x : d → ℂ) :
    rowAct (markMatrix (Equiv.sumAssoc d e f)) (leftRow (leftRow x)) =
      leftRow x := by
  rw [rowAct_mark_left, rowAct_mark_left]
  exact rowAct_inl x

theorem assoc_lr (x : e → ℂ) :
    rowAct (markMatrix (Equiv.sumAssoc d e f)) (leftRow (rightRow x)) =
      rightRow (leftRow x) := by
  rw [rowAct_mark_left, rowAct_mark_right]
  exact rowAct_rl x

theorem assoc_r (x : f → ℂ) :
    rowAct (markMatrix (Equiv.sumAssoc d e f)) (rightRow x) =
      rightRow (rightRow x) := by
  rw [rowAct_mark_right]
  exact rowAct_rr x

theorem flip_ll (x : d → ℂ) :
    rowAct (markMatrix (@flip d e f g)) (leftRow (leftRow x)) =
      rightRow (leftRow x) := by
  rw [rowAct_mark_left, rowAct_mark_left]
  exact rowAct_rl x

theorem flip_lr (x : e → ℂ) :
    rowAct (markMatrix (@flip d e f g)) (leftRow (rightRow x)) =
      leftRow (rightRow x) := by
  rw [rowAct_mark_left, rowAct_mark_right]
  exact rowAct_lr x

theorem flip_rl (x : f → ℂ) :
    rowAct (markMatrix (@flip d e f g)) (rightRow (leftRow x)) =
      leftRow (leftRow x) := by
  rw [rowAct_mark_right, rowAct_mark_left]
  exact rowAct_ll x

theorem flip_rr (x : g → ℂ) :
    rowAct (markMatrix (@flip d e f g)) (rightRow (rightRow x)) =
      rightRow (rightRow x) := by
  rw [rowAct_mark_right, rowAct_mark_right]
  exact rowAct_rr x

end OAI.NumberTheory.Langlands.ED.Amplify
