module
public import OAI.NumberTheory.BSD.C05.Sep.Request
public import OAI.NumberTheory.BSD.Cat.Mat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open C02 (Slot)
open ShaFiniteness HeckeWeil.AR ShaFiniteness.Stage ShaFiniteness.Stage.Obj

namespace Gate

variable {D : Slot} {C : Stage} [C.Rational]

/-- Gate matrix action on repeated rows. Matrix of blocks where
each block acts by its scalar matrix. -/
def act (g : Gate D) (X : C.Obj) :
    (C.copies g.k (C.copies D X)).End :=
  Hom.matrix fun i j => X.matrix (C.rat.map X)
    (Matrix.of fun d e => g.mat (i, d) (j, e))

lemma act_apply (g : Gate D) (X : C.Obj) (x : C.copies g.k (C.copies D X))
    (i : g.k) (d : D) :
    g.act X x i d =
    ∑ j, ∑ e, C.rat.map X (g.mat (i, d) (j, e)) (x j e) := by
  rw [act, Hom.matrix_apply]
  change ShaFiniteness.Stage.Obj.eval _ d (∑ _, _) = _
  rw [map_sum]
  simp only [eval_apply, matrix_apply, Matrix.of_apply]

def disp (g : Gate D) (s : Schedule) {X : C.Obj} {n : ℕ}
    (U : Fin n → (C.copies D X).Cut) : ℝ :=
  let V : Fin n → (C.copies g.k (C.copies D X)).Cut := fun i => Cut.pi fun _ => U i
  2 * s.K / n * Real.sqrt
    (2 * (∑ i, ∑ j, (len (V i ⊓ V j) - len (V i ⊓ (g.act X).map (V j)))) /
      (Fintype.card D * Fintype.card g.k))

end Gate

def Good (C : Stage) [C.Rational] (s : Schedule) : Prop :=
  ∀ r : Request, s.Allows r → ∀ n : ℕ, 0 < n →
    ∃ (X : C.Obj) (U : Fin n → (C.copies r.D X).Cut),
      X.vol = 1 ∧ Antitone U ∧
      1 / s.K ≤ (Gate.swap r.D).disp s U + 4 * s.K / n ∧
      ∀ i, (r.gate i).disp s U ≤ s.K * (r.ε + (r.gate i).err) + 4 * s.K / n

def Admissible (C : Stage) [C.Rational] : Prop :=
  ∃ s : Schedule, Good C s

theorem Good.admissible {C : Stage} [C.Rational] {s : Schedule} (h : Good C s) :
    Admissible C := ⟨s, h⟩

end OAI.NumberTheory.BSD.Sep
