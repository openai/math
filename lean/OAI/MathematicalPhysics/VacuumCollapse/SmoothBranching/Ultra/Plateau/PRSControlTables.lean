module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Scale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau

/-!
# Laser tests as plateaux

A subpower bound and a strict poly-scale bound are both countable
intersections of internal tests, as are the centered jet bounds.

Recipe when proving a compound test (example: `Optic.Prism.Assess`):

* If a goal involves a structure, `simp only [test_iff]`, where
  `test_iff` is an unbundling lemma generated e.g. by
  `mk_iff_of_inductive_prop Full.Name.Test Full.Name.test_iff`.
  (Use a unique name even inside private sections!)
  For a bare `Plateau (Test args)` try
  `apply Plateau.via (test_iff args)`.
* Peel with `apply Plateau.and`, `apply Plateau.countable` (works
  also for implication from a fixed Prop), `apply Plateau.all`.
  No argument needed, even with the `Hy` binders.
* For `Ev`, `Ev ... → ...`, and for applying a previously proved
  Plateau test, give the internal maps explicitly:
  `exact Plateau.ev (fun z : Tiny => ...)`,
  `refine Plateau.ev_imp (fun z : Tiny => ...) ?_`,
  `exact (small x y).pull fun z : Tiny => ...`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau

set_option autoImplicit false

public section

open Stab.Laser
open scoped ContDiff

variable {α : Type*}

theorem sub_bound (s : Scale) (x y : Hy (α → ℝ)) :
    Plateau (fun a : Hy α => x a ≲[s.sub] y a) := by
  refine ⟨fun n a => |x a| ≤ s.K ^ (1 / ((n : ℝ) + 1)) * |y a|, fun z => ?_⟩
  dsimp only
  rw [s.sub_iff]
  refine ⟨fun h n => h _ (by positivity), fun h ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [h n, s.huge.one_lt] with _ hz hk
  exact hz.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hk.le hn.le) (abs_nonneg _))

theorem poly_strict (s : Scale) (x y : Hy (α → ℝ)) :
    Plateau (fun a : Hy α => x a ≺[s.poly] y a) :=
  ⟨fun n a => s.K ^ n * |x a| < |y a|, fun _ => s.negl_iff⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem allJet (s : Scale) (A : Hy (α → ℝ)) (f : Hy (α → E → F)) (x : Hy (α → E)) :
    Plateau (fun a : Hy α => AllJetAt s.sub (A a) (f a) (x a)) := by
  apply Plateau.countable
  intro k
  exact ((Plateau.ev fun a => ContDiffAt ℝ k (f a) (x a)).and
    (sub_bound s (fun a => jnorm k (f a) (x a)) A)).congr fun _ =>
      ⟨fun ⟨hc, hb⟩ => ⟨hc, hb⟩, fun ⟨hc, hb⟩ => ⟨hc, hb⟩⟩

theorem jet (s : Scale) (A : Hy (α → ℝ)) (f : Hy (α → E → F)) (x : Hy (α → E)) :
    Plateau (fun a : Hy α => SmoothJetAt s.sub (A a) (f a) (x a)) :=
  ((allJet s A f x).and (Plateau.ev fun a => ContDiffAt ℝ ∞ (f a) (x a))).congr fun _ =>
    ⟨fun ⟨hj, hs⟩ => ⟨hj, fun _ => hs⟩, fun h => ⟨h.jet, h.sm⟩⟩

theorem ev_imp (p : Hy (α → Prop)) {Q : Hy α → Prop} (h : Plateau Q) :
    Plateau (fun x : Hy α => Ev (p x) → Q @x) := by
  refine Plateau.imp ?_ h
  exact (Plateau.ev (fun x => ¬p x)).congr fun _ => ev_not

theorem via {P Q : Hy α → Prop} (e : ∀ x : Hy α, P @x ↔ Q @x)
    (h : Plateau Q) : Plateau P :=
  h.congr fun x => (e x).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau
