module

public import OAI.NumberTheory.Langlands.AG.GD.Discrete
public import OAI.NumberTheory.Langlands.AG.Arrows

/-! # Groupoid as a system of arrows -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD

open CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y} {f : X ⟶ Y}
  {A B C : CommAlgCat.{0} k} {x : X A} {y : X B} {z : X C} {φ : A ⟶ B} {ψ : B ⟶ C}

/-- A step from x to y across a ring map φ. -/
@[ext] structure Step (G : GD X) (φ : A ⟶ B) (x : X A) (y : X B) where
  val : G.arr B
  edge : G.Edge val (X.map φ x) y

def step (G : GD X) (e : X.map φ x = y) : G.Step φ x y :=
  ⟨G.id.app y,by rw [e]; exact edge_id ..⟩

def Edge.step {y : X A} {a} (h : G.Edge a x y) : G.Step (𝟙 A) x y :=
  ⟨a,by rwa [X.map_id]⟩

def Step.trans (a : G.Step φ x y) (b : G.Step ψ y z) : G.Step (φ ≫ ψ) x z :=
  ⟨G.comp _ _ ((a.edge.map ψ).link b.edge),by rw [X.map_comp]; exact (a.edge.map ψ).comp b.edge⟩

def Step.push (a : G.Step φ x y) (u : G.Map H f) :
    H.Step φ (f.app x) (f.app y) :=
  ⟨u.arr.app a.val, by rw [← f.naturality]; exact a.edge.push u⟩

def steps (G : GD X) : Arrows X where
  arr := G.Step
  comp := Step.trans

def Map.steps (u : G.Map H f) : Arrows.Map f G.steps H.steps where
  arr a := Step.push a u
  arr_comp a b := by
    apply Step.ext
    simp [GD.steps,Step.trans,Step.push]

def plainSteps (G : GD X) : Arrows.Map (𝟙 X) (Arrows.plain X) G.steps where
  arr a := G.step a.down
  arr_comp a b := by
    apply Step.ext
    simp only [steps,step,Step.trans,← G.id.naturality,id_comp]

def backSteps (X : Space k) : Arrows.Map (𝟙 X) (discrete X).steps (Arrows.plain X) where
  arr a := ⟨(Step.edge a).src.symm.trans (Step.edge a).tgt⟩
  arr_comp _ _ := rfl

instance : Subsingleton ((discrete X).steps.arr φ x y) :=
  ⟨fun a b => Step.ext ((Step.edge a).tgt.trans (Step.edge b).tgt.symm)⟩

end OAI.NumberTheory.Langlands.AG.GD
