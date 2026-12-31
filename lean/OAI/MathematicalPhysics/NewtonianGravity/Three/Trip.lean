module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.NormBaseDefs

/-!
# Keeping track of physical passages during processing

A two-test-point predicate for §§CF–CJ. A bench specifies, on the working
coordinate space, how to read off the invariant data, which test points are
physical, and which pairs of points are related by a symmetry.

With a pair of maps into physical states (ports), `Trip` says the transition
from the two input tests to the two outputs preserves this structure and is
realized by an actual trajectory between the ports, of specified cost bound.
These conditions are tested only if both inputs are physical. The trajectory
clause need only be stated on the *first* test point.

Typically one works on the normalized phase space `D.NB × D.Z`; here
physical can mean the coupling has the prescribed value. During model
calculations (gauge changes), a trip can be idle, relating identical
physical states even if coordinates and port functions change.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

namespace Mech

structure Bench (D : Dim) (E : Type) where
  idx : D.Idx
  inputs : E → D.Inputs
  phys : E → Prop
  rel : D.Symmetry → E → E → Prop

variable {D : Dim} {E : Type}

structure Preserves (B : Bench D E) (x y : E × E) : Prop where
  fst : B.phys y.1
  snd : B.phys y.2
  fst_eq : B.inputs y.1 = B.inputs x.1
  snd_eq : B.inputs y.2 = B.inputs x.2
  symm : ∀ g : D.Symmetry, g.Diag → B.rel g x.1 x.2 → B.rel g y.1 y.2

def Keeps (B : Bench D E) (x y : E × E) : Prop :=
  B.phys x.1 → B.phys x.2 → Preserves B x y

structure Trip (B : Bench D E) (strict : Bool) (cost : ℝ) (p q : E → D.State)
    (x y : E × E) : Prop where
  keeps : Keeps B x y
  /-- Realization by actual trajectories. Parametrized by the composition
  rule (true by `Pass.composable`) so we can compose trips while keeping
  heavy regularization proofs separate. -/
  journey : Dim.Pass.Composable → B.phys x.1 → B.phys x.2 →
    D.Pass B.idx ((B.inputs x.1).w.mass B.idx) (B.inputs x.1).lam cost true (p x.1) (q y.1) ∨
      strict = false ∧ 0 ≤ cost ∧ p x.1 = q y.1

variable {B : Bench D E} {p q r : E → D.State} {x y z : E × E} {a b : Bool} {c d : ℝ}

theorem Preserves.trans (h : Preserves B x y) (g : Preserves B y z) : Preserves B x z :=
  ⟨g.fst, g.snd, g.fst_eq.trans h.fst_eq, g.snd_eq.trans h.snd_eq,
    fun k hk hrel => g.symm k hk (h.symm k hk hrel)⟩

theorem Keeps.trans (h : Keeps B x y) (g : Keeps B y z) : Keeps B x z := by
  intro hx hx'
  have h' := h hx hx'
  exact h'.trans (g h'.fst h'.snd)

theorem Keeps.refl (B : Bench D E) (x : E × E) : Keeps B x x :=
  fun hx hx' => ⟨hx, hx', rfl, rfl, fun _ _ => id⟩

theorem Keeps.idle (h : Keeps B x y) (hp : p x.1 = q y.1) :
    Trip B false 0 p q x y :=
  ⟨h, fun _ _ _ => .inr ⟨rfl, le_rfl, hp⟩⟩

namespace Trip

theorem refl (B : Bench D E) (p : E → D.State) (x : E × E) :
    Trip B false 0 p p x x :=
  (Keeps.refl _ _).idle rfl

theorem trans (h : Trip B a c p q x y) (g : Trip B b d q r y z) :
    Trip B (a || b) (c + d) p r x z := by
  refine ⟨h.keeps.trans g.keeps, ?_⟩
  intro compose hx hx'
  have h' := h.keeps hx hx'
  have step := g.journey compose h'.fst h'.snd
  rw [h'.fst_eq] at step
  rcases h.journey compose hx hx' with hp | ⟨ha, hc, hp⟩ <;> rcases step with gq | ⟨gb, gd, gq⟩
  · exact .inl (compose hp gq)
  · rw [← gq]
    exact .inl (hp.mono (le_add_of_nonneg_right gd))
  · rw [hp]
    exact .inl (gq.mono (le_add_of_nonneg_left hc))
  · rw [ha, gb]
    exact .inr ⟨rfl, add_nonneg hc gd, hp.trans gq⟩

theorem mono (h : Trip B a c p q x y) (ha : b ≤ a) (hc : c ≤ d) : Trip B b d p q x y :=
  ⟨h.keeps, fun compose hx hx' => (h.journey compose hx hx').imp (·.mono hc) fun ⟨e, r, o⟩ =>
    ⟨le_antisymm (e ▸ ha) (Bool.false_le _), r.trans hc, o⟩⟩

theorem pass (h : Trip B true c p q x y) (compose : Dim.Pass.Composable)
    (hx : B.phys x.1) (hx' : B.phys x.2) :
    D.Pass B.idx ((B.inputs x.1).w.mass B.idx) (B.inputs x.1).lam c true (p x.1) (q y.1) :=
  (h.journey compose hx hx').resolve_right fun g => Bool.noConfusion g.1

theorem ports {p' q'} (h : Trip B a c p q x y)
    (hp : p x.1 = p' x.1) (hq : q y.1 = q' y.1) :
    Trip B a c p' q' x y :=
  ⟨h.keeps, by rw [← hp, ← hq]; exact h.journey⟩

/-- Iterate in reverse index order, with a common cost bound and strictness flag. -/
theorem iterate_rev {n : ℕ} (p : Fin (n + 1) → E → D.State) (x : Fin (n + 1) → E × E)
    (h : ∀ j : Fin n, Trip B a c (p j.succ) (p j.castSucc) (x j.succ) (x j.castSucc)) :
    Trip B (a && decide (0 < n)) (n * c)
      (p (Fin.last n)) (p 0) (x (Fin.last n)) (x 0) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, show decide (0 < (0 : ℕ)) = false from rfl, Bool.and_false]
    exact refl ..
  | succ n ih =>
    have g := ih (fun j => p j.succ) (fun j => x j.succ) (fun j => h j.succ)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (g.trans (h 0)).mono (by cases a <;> simp) le_rfl

end Trip
end Mech

variable {D : Dim}

def Dim.Symmetry.nPhase (g : D.Symmetry) : D.NPhase →L[ℝ] D.NPhase :=
  .prodMap g.nb 1

theorem Dim.Symmetry.nPhase_apply (g : D.Symmetry) (x : D.NPhase) :
    g.nPhase x = (g.nb x.1, x.2) := rfl

/-- Bench in normalized phase coordinates. The second argument is the
prescribed physical value of the **scaled** coupling parameter. -/
def NBScale.bench (s : NBScale D) (qPhys : ℝ) : Mech.Bench D D.NPhase where
  idx := s.idx
  inputs x := s.inputs x.1
  phys x := x.1.q = qPhys
  rel g x y := y = g.nPhase x

end OAI.MathematicalPhysics.NewtonianGravity.Three
