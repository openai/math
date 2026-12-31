module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.UBasic
import Mathlib.Tactic.DeriveFintype

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

/-- Dyadic real number. -/
def IsDyad (x : ℝ) : Prop := ∃ k : ℕ, ∃ z : ℤ, x * 2 ^ k = z

/-- Elementary generator. See `Gen.H` for the corresponding Hamiltonian.
We include the redundant case `mix i i`. -/
inductive Gen (d : ℕ)
  | ct
  | q (i : Fin d)
  | p (i : Fin d)
  | qs (i : Fin d)
  | ps (i : Fin d)
  | qc (i : Fin d)
  | pc (i : Fin d)
  | mix (i j : Fin d)
deriving DecidableEq, Fintype

/-- Kicks (generator with time), in chronological order. -/
abbrev Word (d : ℕ) := List (Gen d × ℝ)

variable {d : ℕ}

/-- Axis unit vectors. -/
def eQ (i : Fin d) : PC d := (Pi.single i 1, 0)
def eP (i : Fin d) : PC d := (0, Pi.single i 1)

namespace Gen

def H : Gen d → PC d → ℝ
  | ct => fun _ => 1
  | q i => fun z => z.1 i
  | p i => fun z => z.2 i
  | qs i => fun z => z.1 i ^ 2 / 2
  | ps i => fun z => z.2 i ^ 2 / 2
  | qc i => fun z => z.1 i ^ 3 / 3
  | pc i => fun z => z.2 i ^ 3 / 3
  | mix i j => fun z => z.1 i * z.1 j

def X : Gen d → PC d → PC d
  | ct => fun _ => 0
  | q i => fun _ => -eP i
  | p i => fun _ => eQ i
  | qs i => fun z => -(z.1 i • eP i)
  | ps i => fun z => z.2 i • eQ i
  | qc i => fun z => -(z.1 i ^ 2 • eP i)
  | pc i => fun z => z.2 i ^ 2 • eQ i
  | mix i j => fun z => -(z.1 i • eP j + z.1 j • eP i)

def step (g : Gen d) (t : ℝ) (z : PC d) : PC d :=
  z + t • g.X z

/-- Classical action (using the primitive `p dq`, not the symmetric primitive). -/
def K (g : Gen d) (t : ℝ) (z : PC d) : ℝ :=
  t * (z.2 ⬝ᵥ (g.X z).1 - g.H z)

end Gen

namespace Word

/-- Action on phase space. -/
def act (w : Word d) (z : PC d) : PC d :=
  w.foldl (fun y a => a.1.step a.2 y) z

/-- Action integral; `dK = act* (p dq) - p dq`. -/
def K (w : Word d) : PC d → ℝ :=
  w.foldr (fun a k z => a.1.K a.2 z + k (a.1.step a.2 z)) (fun _ => 0)

/-- Reverse word, with signs changed. -/
def rev (w : Word d) : Word d :=
  w.reverse.map (fun a => (a.1, -a.2))

def Dyadic (w : Word d) : Prop := ∀ a ∈ w, IsDyad a.2

end Word


/-! ## Elementary identities -/

namespace Gen

variable (g : Gen d)

/-- Every generator depends only on one block of variables and moves *only*
the complementary block of variables. -/
theorem shear :
    ((∀ z, (g.X z).1 = 0) ∧
      (∀ z y : PC d, z.1 = y.1 → g.X z = g.X y ∧ g.H z = g.H y)) ∨
    ((∀ z, (g.X z).2 = 0) ∧
      (∀ z y : PC d, z.2 = y.2 → g.X z = g.X y ∧ g.H z = g.H y)) := by
  cases g
  case' p | ps | pc => right
  case' ct | q | qs | qc | mix => left
  all_goals
    constructor
    · intro z
      simp only [X, Prod.fst_zero, eQ, eP, Prod.neg_mk, neg_zero, Prod.smul_mk,
        smul_zero, Prod.mk_add_mk, add_zero]
    · intro z y h
      simp only [X, H, h, and_self]

private theorem X_H_step (t : ℝ) (z : PC d) :
    g.X (g.step t z) = g.X z ∧ g.H (g.step t z) = g.H z := by
  rcases g.shear with h | h <;> apply h.2
  · simp only [step, Prod.fst_add, Prod.smul_fst, h.1, smul_zero, add_zero]
  · simp only [step, Prod.snd_add, Prod.smul_snd, h.1, smul_zero, add_zero]

@[simp] theorem X_step (t : ℝ) (z : PC d) : g.X (g.step t z) = g.X z :=
  (g.X_H_step t z).1

@[simp] theorem H_step (t : ℝ) (z : PC d) : g.H (g.step t z) = g.H z :=
  (g.X_H_step t z).2

@[simp] theorem step_zero (z : PC d) : g.step 0 z = z := by
  rw [step, zero_smul, add_zero]

theorem step_add (s t : ℝ) (z : PC d) : g.step (s + t) z = g.step t (g.step s z) := by
  rw [step, step, X_step, step, add_smul, add_assoc]

@[simp] theorem step_neg_step (t : ℝ) (z : PC d) : g.step (-t) (g.step t z) = z := by
  rw [← step_add, add_neg_cancel, step_zero]

@[simp] theorem step_step_neg (t : ℝ) (z : PC d) : g.step t (g.step (-t) z) = z := by
  rw [← step_add, neg_add_cancel, step_zero]

@[simp] theorem K_step (t s : ℝ) (z : PC d) : g.K t (g.step s z) = g.K t z := by
  rw [K, K, X_step, H_step]
  rcases g.shear with h | h
  · rw [h.1, dotProduct_zero, dotProduct_zero]
  · rw [step, Prod.snd_add, Prod.smul_snd, h.1, smul_zero, add_zero]

@[simp] theorem K_zero (z : PC d) : g.K 0 z = 0 := zero_mul _

theorem K_add (s t : ℝ) (z : PC d) : g.K (s + t) z = g.K s z + g.K t z :=
  add_mul ..

@[simp] theorem K_neg (t : ℝ) (z : PC d) : g.K (-t) z = -g.K t z :=
  neg_mul ..

end Gen

namespace Word

@[simp] theorem act_nil (z : PC d) : act [] z = z := rfl

@[simp] theorem act_cons (a : Gen d × ℝ) (w : Word d) (z : PC d) :
    act (a :: w) z = w.act (a.1.step a.2 z) := rfl

@[simp] theorem act_append (v w : Word d) (z : PC d) :
    act (v ++ w) z = w.act (v.act z) :=
  List.foldl_append

@[simp] theorem K_nil (z : PC d) : K [] z = 0 := rfl

@[simp] theorem K_cons (a : Gen d × ℝ) (w : Word d) (z : PC d) :
    K (a :: w) z = a.1.K a.2 z + w.K (a.1.step a.2 z) := rfl

@[simp] theorem K_append (v w : Word d) (z : PC d) :
    K (v ++ w) z = v.K z + w.K (v.act z) := by
  induction v generalizing z with
  | nil => rw [List.nil_append, act_nil, K_nil, zero_add]
  | cons a v ih => rw [List.cons_append, act_cons, K_cons, K_cons, ih, add_assoc]

@[simp] theorem rev_nil : rev ([] : Word d) = [] := rfl

@[simp] theorem rev_cons (a : Gen d × ℝ) (w : Word d) :
    rev (a :: w) = w.rev ++ [(a.1, -a.2)] := by
  simp only [rev, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]

@[simp] theorem rev_append (v w : Word d) : rev (v ++ w) = w.rev ++ v.rev := by
  simp only [rev, List.reverse_append, List.map_append]

@[simp] theorem rev_rev (w : Word d) : w.rev.rev = w := by
  induction w with
  | nil => rfl
  | cons _ w ih =>
    simp only [rev_cons, rev_append, rev_nil, neg_neg, Prod.mk.eta, ih,
      List.nil_append, List.cons_append]

@[simp] theorem length_rev (w : Word d) : w.rev.length = w.length := by
  simp only [rev, List.length_map, List.length_reverse]

@[simp] theorem rev_act_act (w : Word d) (z : PC d) : w.rev.act (w.act z) = z := by
  induction w generalizing z with
  | nil => rfl
  | cons _ w ih =>
    simp only [act_cons, rev_cons, act_append, act_nil, ih, Gen.step_neg_step]

@[simp] theorem act_rev_act (w : Word d) (z : PC d) : w.act (w.rev.act z) = z := by
  simpa only [rev_rev] using rev_act_act w.rev z

@[simp] theorem rev_K_act (w : Word d) (z : PC d) : w.rev.K (w.act z) = -w.K z := by
  induction w generalizing z with
  | nil => exact (neg_zero).symm
  | cons _ w ih =>
    simp only [act_cons, rev_cons, K_append, K_cons, K_nil, ih, rev_act_act,
      Gen.K_step, Gen.K_neg, add_zero, neg_add_rev]

theorem K_rev (w : Word d) (z : PC d) : w.rev.K z = -w.K (w.rev.act z) := by
  simpa only [act_rev_act] using rev_K_act w (w.rev.act z)

/-- Phase-space action as an equivalence. -/
def equiv (w : Word d) : PC d ≃ PC d :=
  ⟨w.act, w.rev.act, rev_act_act w, act_rev_act w⟩

@[simp] theorem coe_equiv (w : Word d) : (w.equiv : PC d → PC d) = w.act := rfl

@[simp] theorem coe_equiv_symm (w : Word d) :
    (w.equiv.symm : PC d → PC d) = w.rev.act := rfl

theorem equiv_nil : equiv [] = Equiv.refl (PC d) := rfl

theorem equiv_append (v w : Word d) : equiv (v ++ w) = v.equiv.trans w.equiv :=
  Equiv.ext (v.act_append w)

theorem equiv_rev (w : Word d) : w.rev.equiv = w.equiv.symm :=
  Equiv.ext (fun _ => rfl)

theorem act_injective (w : Word d) : Function.Injective w.act :=
  w.equiv.injective

theorem act_surjective (w : Word d) : Function.Surjective w.act :=
  w.equiv.surjective

end Word

end OAI.MathematicalPhysics.NewtonianGravity.Two
