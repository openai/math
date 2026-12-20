module

public import OAI.NumberTheory.BSD.C08.KernelDefs
public import OAI.NumberTheory.BSD.C08.Diag.Profile
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09

variable {A : AC} {G : PhaseGroup}

/-- Arm (slot) constraints in an ambient bundle, for comparison on a star. -/
structure Spokes (T : Kernel A G) (B : A.Bundle) (ι : Type) where
  arm : ι → Profile G → B.Cut

namespace Spokes

variable [A.Tensor] {T : Kernel A G} {B : A.Bundle} {ι κ : Type} (s : Spokes T B ι)

/-- Each arm is realized by a leaf tape and a good target on its complement. -/
def Good : Prop :=
  ∀ i, ∃ (v : ℝ) (Q : A.Bundle) (e : (T.tape v ⊗ᵦ Q) ≅ᵦ B) (X : Q.Cut),
    Q.Good X ∧ ∀ P, s.arm i P = e.fiber.hom.map ((T.K v P).cross X)

/-- Each arm is realized by a leaf tape and a clear target on its complement. -/
def Clear : Prop :=
  ∀ i, ∃ (v : ℝ) (Q : A.Bundle) (e : (T.tape v ⊗ᵦ Q) ≅ᵦ B) (X : Q.Cut),
    Q.Clear X ∧ ∀ P, s.arm i P = e.fiber.hom.map ((T.K v P).cross X)

/-- Diagonal constraint, center width w. -/
def diag (w : ℝ) (i : ι) (P : Profile G) : (B ⊗ᵦ T.tape w).Cut :=
  ⨅ F, ⨅ H, ⨅ (_ : P.Rect F H), (s.arm i H).cross (T.K w F)

/-- Section of M times center by all diagonals. -/
def sec (w : ℝ) (p : ι → Profile G) (M : B.Cut) : (B ⊗ᵦ T.tape w).Cut :=
  (M ⊗ₛ (⊤ : (T.tape w).Cut)) ⊓ ⨅ i, s.diag w i (p i)

/-- Opposite side (capacity side) of the comparison. -/
def opp (z : Z G) (p : ι → Profile G) (M : B.Cut) : B.Cut :=
  M ⊓ ⨅ i, s.arm i ((p i).tr z)

/-- Tensor with a spectator D. -/
def whisker (D : A.Bundle) : Spokes T (B ⊗ᵦ D) ι where
  arm i P := s.arm i P ⊗ₛ (⊤ : D.Cut)

/-- Combine arm constraints. -/
def append (t : Spokes T B κ) : Spokes T B (ι ⊕ κ) where
  arm := Sum.elim s.arm t.arm

/-- Single arm using the last factor as leaf. -/
def last (T : Kernel A G) (B : A.Bundle) (v : ℝ) (X : B.Cut) :
    Spokes T (B ⊗ᵦ T.tape v) Unit where
  arm _ P := X.cross (T.K v P)

@[simp] lemma whisker_arm (D : A.Bundle) (i : ι) (P : Profile G) :
    (s.whisker D).arm i P = s.arm i P ⊗ₛ (⊤ : D.Cut) := rfl

@[simp] lemma last_arm (v : ℝ) (X : B.Cut) (i : Unit) (P : Profile G) :
    (last T B v X).arm i P = X.cross (T.K v P) := rfl

lemma Clear.good {s : Spokes T B ι} (h : s.Clear) : s.Good := by
  intro i
  obtain ⟨v, Q, e, X, ⟨_, hx⟩, h⟩ := h i
  refine ⟨v, Q, e, X, (Q.deg_ne_bot _).mp ?_, h⟩
  rw [hx]
  exact WithBot.coe_ne_bot

section Append

variable (t : Spokes T B κ)

omit [A.Tensor] in
@[simp] lemma append_arm_inl (i : ι) :
    (s.append t).arm (.inl i) = s.arm i := rfl

omit [A.Tensor] in
@[simp] lemma append_arm_inr (i : κ) :
    (s.append t).arm (.inr i) = t.arm i := rfl

@[simp] lemma append_diag_inl (w : ℝ) (i : ι) :
    (s.append t).diag w (.inl i) = s.diag w i := rfl

@[simp] lemma append_diag_inr (w : ℝ) (i : κ) :
    (s.append t).diag w (.inr i) = t.diag w i := rfl

variable (p : ι → Profile G) (q : κ → Profile G)

lemma sec_append (w : ℝ) (M : B.Cut) :
    (s.append t).sec w (Sum.elim p q) M = s.sec w p M ⊓ t.sec w q M := by
  unfold sec
  rw [iInf_sum]
  simp only [append_diag_inl, append_diag_inr, Sum.elim_inl, Sum.elim_inr]
  rw [inf_inf_inf_comm _ (⨅ i, s.diag w i (p i)), inf_idem]

omit [A.Tensor] in
lemma opp_append (z : Z G) (M : B.Cut) :
    (s.append t).opp z (Sum.elim p q) M = s.opp z p M ⊓ t.opp z q M := by
  unfold opp
  rw [iInf_sum]
  simp only [append_arm_inl, append_arm_inr, Sum.elim_inl, Sum.elim_inr]
  rw [inf_inf_inf_comm M _ M, inf_idem]

variable {s t}

lemma Good.append (h : s.Good) (h' : t.Good) : (s.append t).Good := by
  rintro (i|i)
  · exact h i
  · exact h' i

lemma Clear.append (h : s.Clear) (h' : t.Clear) : (s.append t).Clear := by
  rintro (i|i)
  · exact h i
  · exact h' i

end Append
end Spokes

end OAI.NumberTheory.BSD.C09
