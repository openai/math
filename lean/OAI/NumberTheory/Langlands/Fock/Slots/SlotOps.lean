module

public import OAI.NumberTheory.Langlands.SlotAnchor
public import OAI.NumberTheory.Langlands.DG.Shade
import OAI.NumberTheory.Langlands.DG.Anchor.AnchorStackCells

/-! Binary extensions and projections over slots. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Slots

open DG DG.Shape Probe

set_option backward.isDefEq.lazyProjDelta false

variable (R : DG.Shape) {A B C D : DGCat.{0}}
    {s t u v w : Finset ℕ} {i j : ℕ}

section
variable (f : Bia A B C)

-- Use choice here to reduce normalization overhead in packaged identities.
theorem spin_exists (p : Cut s t u) :
    ∃ g, Anchor.Binary (root R A s) (root R B t) (root R C u) (split R p) f g :=
  ⟨_, Anchor.is_binary ..⟩

/-- Exterior product. -/
def spin (p : Cut s t u) :
    Bia (room R A s) (room R B t) (room R C u) :=
  (spin_exists R f p).choose

theorem spins (p : Cut s t u) :
    Anchor.Binary (root ..) (root ..) (root ..) (split R p) f (spin R f p) :=
  (spin_exists R f p).choose_spec

theorem spin_base : spin R f (.lunit ∅) = f := by
  apply (spins R f _).unique
  rw [split_zero]
  exact Anchor.binary_one f

theorem spins_marked (p : Cut s t u) (q : Cut s v w) (a : Step t i v) (b : Step u i w) :
    Anchor.Binary (root ..) (marked R B a) (marked R C b)
      (split R p) (f.shade R) (spin R f q) :=
  (spins R f q).lift_stack (f.shade_lifts R)
    (Anchor.stack_one_base _) (stack_marked ..) (stack_marked ..)
    (splines_mark R p q a b)

theorem tap_left (p : Cut s t u) (q : Cut v t w)
    (a : Step s i v) (b : Step u i w) (x : R.Obj) (Y Z) :
    (tap R C b x).obj ((spin R f q).obj Y Z) =
      (spin R f p).obj ((tap R A a x).obj Y) Z := by
  have h := (spins R f p).res_obj (spins R f q) (splines_left p q a b x) Y Z
  rw [Anchor.id_res] at h
  exact h

theorem tap_right (p : Cut s t u) (q : Cut s v w)
    (a : Step t i v) (b : Step u i w) (x : R.Obj) (Y Z) :
    (tap R C b x).obj ((spin R f q).obj Y Z) =
      (spin R f p).obj Y ((tap R B a x).obj Z) := by
  have h := (spins R f p).res_obj (spins R f q) (splines_right p q a b x) Y Z
  rw [Anchor.id_res] at h
  exact h

end

theorem assoc_marked {s' t'} {a : Cell3 A B C D}
    {b : Cell3 (room R A s) (room R B t) (room R C v) (room R D w)}
    {p : Cut s t u} {q : Cut u v w}
    (h : Anchor.LiftThree (root ..) (root ..) (root ..) (root ..)
      (split R p) (split R q) a b)
    (r : Cut u s' t') (e : Step s' i v) (f : Step t' i w) :
    Anchor.LiftThree (root ..) (root ..) (marked R C e) (marked R D f)
      (split R p) (split R r) (a.shade R) b :=
  h.lift_stack (a.shade_lifts R)
    (Anchor.stack_one_base _) (Anchor.stack_one_base _) (stack_marked ..) (stack_marked ..)
    (splines_plain _) (splines_mark R r q e f)

variable {R} (π : Enh B (R ⤇ A))

theorem cast_exists (a : Step s i t) :
    ∃ g, Anchor.Unary (root R B s) (marked R A a) π g :=
  ⟨_, Anchor.is_unary ..⟩

/-- Projection filling a marked slot. -/
def castAt (a : Step s i t) : Enh (room R B s) (room R A t) :=
  (cast_exists π a).choose

theorem casts (a : Step s i t) :
    Anchor.Unary (root ..) (marked R A a) π (castAt π a) :=
  (cast_exists π a).choose_spec

theorem cast_fresh (i) : castAt π (fresh i) = π := by
  apply (casts π _).unique
  rw [marked_fresh]
  exact Anchor.unary_one π

theorem tap_cast (a : Step s i t) (b : Step t j v)
    (c : Step u i v) (d : Step s j u) (x : R.Obj) (Y) :
    (tap R A b x).obj ((castAt π c).ob Y) =
      (castAt π a).ob ((tap R B d x).obj Y) := by
  rewrite [tap_marked R A a b c d, tap]
  exact (casts π a).res_obj (casts π c) (insertK d x) Y

end OAI.NumberTheory.Langlands.Fock.Slots
