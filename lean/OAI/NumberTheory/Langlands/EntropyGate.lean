module

public import OAI.NumberTheory.Langlands.EntropyLabels

/-!
# Fiberwise gates

Gates controlled by a register, and regrouping gates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Lab

variable {K : LabelKit}
variable {A B C D : Lab K}

namespace EN

/-- A gate from `A × B` to `A × C`, controlled by the first register.
We record the family of equivalences from `B` to `C`. -/
structure FiberGate (A B C : Lab K) where
  fiber : A → B ≃ C
  allowed : IsMap (A.prod B) C (fun x => fiber x.1 x.2)

namespace FiberGate

/-- The corresponding ordinary gate. -/
def gate (e : FiberGate A B C) : Gate (A.prod B) (A.prod C) where
  toEquiv := {
    toFun := fun x => (x.1, e.fiber x.1 x.2)
    invFun := fun y => (y.1, (e.fiber y.1).symm y.2)
    left_inv := fun _ => Prod.ext rfl (Equiv.symm_apply_apply _ _)
    right_inv := fun _ => Prod.ext rfl (Equiv.apply_symm_apply _ _)
  }
  isMap' := (IsMap.fst A B).pair e.allowed

/-- Substitute for the control. -/
def pull (e : FiberGate A B C) (f : Map D A) : FiberGate D B C where
  fiber d := e.fiber (f d)
  allowed := e.allowed.comp (f.isMap.prod (.id B))

/-- Specialization at a point. -/
def atVal (e : FiberGate A B C) (a : A) : Gate B C where
  toEquiv := e.fiber a
  isMap' := e.allowed.comp ((IsMap.const B A a).pair (.id B))

/-- Constant family, independent of the control. -/
def const (A : Lab K) (g : Gate B C) : FiberGate A B C where
  fiber _ := g.toEquiv
  allowed := g.isMap.comp (.snd A B)

/-- Inverse. -/
def symm (e : FiberGate A B C) : FiberGate A C B where
  fiber a := (e.fiber a).symm
  allowed := e.gate.symm.isMap.snd_comp

/-- Composition in diagrammatic order. -/
def trans (e : FiberGate A B C) (f : FiberGate A C D) : FiberGate A B D where
  fiber a := (e.fiber a).trans (f.fiber a)
  allowed := f.allowed.comp e.gate.isMap

lemma fst_symm (g : Gate (A.prod B) (A.prod C)) (h : ∀ x, (g x).1 = x.1)
    (y : A.prod C) : (g.symm y).1 = y.1 := by rw [← h, g.apply_symm_apply]

/-- Construct from an ordinary gate fixing the first coordinate. -/
def ofGate (g : Gate (A.prod B) (A.prod C)) (h : ∀ x, (g x).1 = x.1) : FiberGate A B C where
  fiber a := {
    toFun := fun b => (g (a,b)).2
    invFun := fun c => (g.symm (a,c)).2
    left_inv := fun b => by
      have hg : (a, (g (a,b)).2) = g (a,b) := Prod.ext (h (a,b)).symm rfl
      dsimp only
      rw [hg, g.symm_apply_apply]
    right_inv := fun c => by
      have hg : (a, (g.symm (a,c)).2) = g.symm (a,c) := Prod.ext (fst_symm g h (a,c)).symm rfl
      dsimp only
      rw [hg, g.apply_symm_apply]
  }
  allowed := g.isMap.snd_comp

variable (e : FiberGate A B C)

@[ext]
lemma ext {e f : FiberGate A B C} (h : ∀ a b, e.fiber a b = f.fiber a b) : e = f := by
  cases e; cases f
  congr
  exact funext fun a => Equiv.ext (h a)

@[simp] lemma gate_apply (x : A.prod B) : e.gate x = (x.1, e.fiber x.1 x.2) := rfl

@[simp]
lemma gate_symm_apply (y : A.prod C) :
    e.gate.symm y = (y.1, (e.fiber y.1).symm y.2) := rfl

@[simp] lemma atVal_apply (a : A) (b : B) : e.atVal a b = e.fiber a b := rfl

@[simp] lemma pull_fiber (f : Map D A) (d : D) :
    (e.pull f).fiber d = e.fiber (f d) := rfl

@[simp] lemma const_fiber (g : Gate B C) (a : A) : (const A g).fiber a = g.toEquiv := rfl

@[simp] lemma symm_fiber (a : A) : e.symm.fiber a = (e.fiber a).symm := rfl

@[simp] lemma trans_fiber (f : FiberGate A C D) (a : A) :
    (e.trans f).fiber a = (e.fiber a).trans (f.fiber a) := rfl

@[simp] lemma ofGate_apply (g : Gate (A.prod B) (A.prod C)) (h : ∀ x, (g x).1 = x.1)
    (a : A) (b : B) : (ofGate g h).fiber a b = (g (a,b)).2 := rfl

lemma ofGate_gate (g : Gate (A.prod B) (A.prod C)) (h : ∀ x, (g x).1 = x.1) :
    (ofGate g h).gate = g := Gate.ext fun _ => Prod.ext (h _).symm rfl

end FiberGate
end EN

namespace Lab.Gate

/-- Swap first two of three registers. -/
def swap12 (A B C : Lab K) : Gate (A.prod (B.prod C)) (B.prod (A.prod C)) :=
  (assoc ..).symm.trans (((swap ..).prod (refl _)).trans (assoc ..))

@[simp] lemma swap12_apply (A B C : Lab K) (x : A.prod (B.prod C)) :
    swap12 A B C x = (x.2.1, x.1, x.2.2) := rfl

@[simp] lemma swap12_symm (A B C : Lab K) : (swap12 A B C).symm = swap12 B A C := rfl

/-- Exchange the middle pair (tensor two pairs, then regard as a different pair of pairs). -/
def shuffle (A B C D : Lab K) :
    Gate ((A.prod B).prod (C.prod D)) ((A.prod C).prod (B.prod D)) :=
  (assoc ..).trans (((refl _).prod (swap12 ..)).trans (assoc ..).symm)

@[simp] lemma shuffle_apply (A B C D : Lab K) (x : (A.prod B).prod (C.prod D)) :
    shuffle A B C D x = ((x.1.1, x.2.1), x.1.2, x.2.2) := rfl

@[simp] lemma shuffle_symm (A B C D : Lab K) :
    (shuffle A B C D).symm = shuffle A C B D := rfl

end Lab.Gate
end OAI.NumberTheory.Langlands
