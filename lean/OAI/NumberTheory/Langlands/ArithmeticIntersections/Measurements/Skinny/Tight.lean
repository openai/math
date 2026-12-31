module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny.Same
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic

/-!
# Tight runs: all objects, even those used internally, in a full subcategory
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

variable {C : Ac.{0}} [Tensor C] (P : FullSub C) [P.MulClosed] [P.UnitClosed]

/-- A permissible port entry in the smaller category. -/
structure Tight (A B : Ports C) (f : Mor A.obj B.obj) : Prop where
  source : A.Good P.mem
  target : B.Good P.mem
  small : Runs (ports P A source) (ports P B target) (liftArrow P source target f)

namespace Tight
variable {P} {A B : Ports C} {f : Mor A.obj B.obj}

theorem big (h : Tight P A B f) : Runs A B f :=
  runs P (project_ports P A _) (project_ports P B _) (liftArrow_same P _ _ f) h.small

theorem seq {D : Ports C} {g : Mor B.obj D.obj} (h : Tight P A B f) (k : Tight P B D g) :
    Tight P A D (f ≫ₐ g) := by
  refine ⟨h.source, k.target, ?_⟩
  have e : liftArrow P h.source k.target (f ≫ₐ g) =
      liftArrow P h.source h.target f ≫ₐ liftArrow P k.source k.target g :=
    ((liftArrow_same P _ _ _).trans
      ((liftArrow_same P h.source h.target f).seq (liftArrow_same P k.source k.target g)).symm).eq
  rw [e]
  exact h.small.seq k.small

theorem tensor {X Y : Ports C} {g : Mor X.obj Y.obj} (h : Tight P A B f) (k : Tight P X Y g) :
    Tight P (A ⊗ₚ X) (B ⊗ₚ Y) (f ⊗ₐ g) := by
  refine ⟨h.source.pair k.source, h.target.pair k.target, ?_⟩
  have e : liftArrow P (h.source.pair k.source) (h.target.pair k.target) (f ⊗ₐ g) =
      liftArrow P h.source h.target f ⊗ₐ liftArrow P k.source k.target g :=
    ((liftArrow_same P _ _ _).trans
      ((liftArrow_same P h.source h.target f).tensor (liftArrow_same P k.source k.target g)).symm).eq
  rw [e]
  exact h.small.tensor k.small

theorem retime (h : Tight P A B f) {r : ℝ → ℝ} (hr : Monotone r) :
    Tight P (A.retime (r ∘ A.time)) (B.retime (r ∘ B.time)) f := by
  have tmp : Tight P (A.mapTime r) (B.mapTime r) f :=
    ⟨h.source, h.target, h.small.mapTime hr⟩
  simp only [Ports.mapTime] at tmp
  rw [Ports.vectors_eq, Ports.vectors_eq] at tmp
  exact tmp

-- As in Runs.shape.
open scoped NNReal in
theorem shape {s : Shape} {X Y : s.pos → C} (f : ∀ i, Mor (X i) (Y i))
    {t : s.pos → ℝ} {c d : s.pos → ℝ≥0}
    (hx : ∀ i, P.mem (X i)) (hy : ∀ i, P.mem (Y i)) :
    Tight P ⟨s, X, t, c⟩ ⟨s, Y, t, d⟩ (s.map f) := by
  induction s with
  | one => exact ⟨hx, hy, .forward fun i => nomatch i⟩
  | leaf => exact ⟨hx, hy, .forward fun _ _ => le_rfl⟩
  | pair s r hs hr =>
    induction X using Runs.sumFun
    induction Y using Runs.sumFun
    induction t using Runs.sumFun
    induction c using Runs.sumFun
    induction d using Runs.sumFun
    rename_i X X' Y Y' t t' c c' d d'
    exact (hs (X := X) (Y := Y) (fun i => f (.inl i)) (c := c) (d := d) (t := t)
      (fun i => hx (.inl i)) (fun i => hy (.inl i))).tensor
      (hr (X := X') (Y := Y') (fun i => f (.inr i)) (c := c') (d := d') (t := t')
        (fun i => hx (.inr i)) (fun i => hy (.inr i)))

set_option backward.isDefEq.respectTransparency.types false in
private theorem ports_unique {X : Ports P.cat} (h : project P X = A) (ha : A.Good P.mem) :
    ports P A ha = X := by
  subst A
  simp only [project, ports, Ports.send, Ports.vectors_eq, one_mul]
  rfl

theorem of_small {X Y : Ports P.cat} (hx : project P X = A) (hy : project P Y = B)
    (ha : A.Good P.mem) (hb : B.Good P.mem)
    {g : Mor X.obj Y.obj} (hg : Runs X Y g) (he : Same (P.incl.map g) f) :
    Tight P A B f := by
  have a := ports_unique hx ha
  have b := ports_unique hy hb
  subst X Y
  have e : g = liftArrow P ha hb f := (he.trans (liftArrow_same P ha hb f).symm).eq
  exact ⟨ha, hb, e ▸ hg⟩

end Tight

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
