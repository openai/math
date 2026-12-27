module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Criterion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log

attribute [local instance 2000] Preorder.smallCategory


open SharedCat

variable {C : Type*} [Category* C]

/-- Two-axis window, indexed by Bool. -/
def pairBox (D : Pole × Pole) : Bool → Pole := fun i => cond i D.2 D.1

@[simp] theorem pairBox_false (D : Pole × Pole) : pairBox D false = D.1 := rfl

@[simp] theorem pairBox_true (D : Pole × Pole) : pairBox D true = D.2 := rfl

@[simp] theorem pairBox_bool (B : Bool → Pole) :
    pairBox (B false,B true) = B := by funext i; cases i <;> rfl

theorem pairBox_mono : Monotone pairBox := by
  intro D E h i
  cases i
  · exact h.1
  · exact h.2

@[instance_reducible] def pairNet (V : Net (Bool → Pole) C) : Net (Pole × Pole) C :=
  pairBox_mono.functor ⋙ V

variable [Abelian C] [Length C] [SubobjectComplete C]

structure Sharp (c : ℝ) (V : Net (Bool → Pole) C) : Prop where
  pairK : PairK 0 c V false true
  edges {s t : Cut Seam} {g : Cut Pole} :
    edge s.val → edge t.val → apart s.val t.val → costEdges s.val t.val g.val →
    ∃ θ, Propagates 0 V false true (.edge s.val) (.edge t.val) g.2 θ
  pin {s : Cut Seam} {p g : Cut Pole} :
    edge s.val → costPin s.val p.val g.val →
    ∃ θ, Propagates 0 V false true (.edge s.val) (.unary p.val p.2) g.2 θ

variable {A R : Type*} [Ring R] {r : Pole}
  {L : Plot R} {M : Support A R}
  (W : Scalar (RectLayout A Seam r) L M)
  (T : Raw R ⥤ C)

def SharpInputs : Prop :=
  ∀ k : Bool ↪ A, Sharp (factor Bool (mass r)) (rectTest W T k)

variable {W T} in
theorem SharpInputs.pair (h : SharpInputs W T) : PairInputs W T :=
  fun k => (h k).pairK

@[simp] theorem factor_bool (b : ℝ) : factor Bool b = b⁻¹ * b⁻¹ := by
  simp [factor,finprod_eq_prod_of_fintype,pow_two]

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
