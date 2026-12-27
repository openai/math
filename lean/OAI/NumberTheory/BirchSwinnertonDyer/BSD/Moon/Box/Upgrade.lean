module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedCore

/-! API type for natural comparisons (on objects satisfying a predicate). -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Box

open CategoryTheory

variable {X : Land} {I : Type*} [Quiver I]

/-- Natural isomorphism between diagrams on the full subquiver determined by `P`. -/
structure Upgrade (P : I → Prop) (L R : I → Box X)
    (l : ∀ {i j}, (i ⟶ j) → (L i ⟶ L j)) (r : ∀ {i j}, (i ⟶ j) → (R i ⟶ R j)) where
  go {i} (hi : P i) : L i ⟶ R i
  deg {i} (hi : P i) : Deg 0 (go hi)
  iso {i} (hi : P i) : IsIso (go hi)
  natural {i j} (hi : P i) (hj : P j) (t : i ⟶ j) :
    l t ≫ go hj = go hi ≫ r t

attribute [instance] Upgrade.iso
attribute [reassoc] Upgrade.natural

variable {P : I → Prop} {L R : I → Box X}
  {l : ∀ {i j}, (i ⟶ j) → (L i ⟶ L j)} {r : ∀ {i j}, (i ⟶ j) → (R i ⟶ R j)}
  (e : Upgrade P L R l r)

@[reassoc]
lemma Upgrade.inv_natural {i j} (hi : P i) (hj : P j) (t : i ⟶ j) :
    r t ≫ inv (e.go hj) = inv (e.go hi) ≫ l t := by
  rw [← cancel_mono (e.go hj)]
  simp [e.natural hi]

end BSD.Moon.Box

namespace BSD.Moon.Box

open CategoryTheory

/-- A diagram on a quiver (no functoriality condition). We use this to
prove naturality statements compositionally. -/
structure Show (I : Type*) [Quiver I] (X : Land) where
  obj : I → Box X
  map : ∀ {i j}, (i ⟶ j) → (obj i ⟶ obj j)

namespace Show

variable {X Y : Land} {I : Type*} [Quiver I]

/-- Natural, degree-zero isomorphism between diagrams. -/
def Sim (A B : Show I X) : Prop :=
  ∃ e : ∀ i, A.obj i ⟶ B.obj i,
    (∀ i, Deg 0 (e i)) ∧ (∀ i, IsIso (e i)) ∧
    ∀ {i j} (t : i ⟶ j), A.map t ≫ e j = e i ≫ B.map t

scoped infix:50 " ≈₀ " => Sim

variable {A B C : Show I X}

@[refl] lemma Sim.refl (A : Show I X) : A ≈₀ A :=
  ⟨fun _ => 𝟙 _, fun _ => deg_id _, fun _ => inferInstance, by simp⟩

@[symm] lemma Sim.symm (h : A ≈₀ B) : B ≈₀ A := by
  obtain ⟨e, d, _, w⟩ := h
  refine ⟨fun i => inv (e i), fun i => (d i).inv₀, fun i => inferInstance, ?_⟩
  intro i j t
  rw [← cancel_mono (e j)]
  simp [w]

lemma Sim.trans (h : A ≈₀ B) (k : B ≈₀ C) : A ≈₀ C := by
  obtain ⟨e, d, _, w⟩ := h
  obtain ⟨f, d', _, w'⟩ := k
  refine ⟨fun i => e i ≫ f i, fun i => (d i).compL (d' i), fun i => inferInstance, ?_⟩
  intro i j t
  rw [← Category.assoc, w, Category.assoc, w', Category.assoc]

instance : Trans (@Sim X I _) Sim Sim := ⟨Sim.trans⟩

lemma Sim.of_same {F : I → Box X} {f g : ∀ {i j}, (i ⟶ j) → (F i ⟶ F j)}
    (e : ∀ {i j} (t : i ⟶ j), f t = g t) : mk F f ≈₀ mk F g := by
  obtain rfl : @f = @g := by funext i j t; apply e
  rfl

def thenDo (A : Show I X) (F : Box X → Box Y)
    (f : ∀ {a b}, (a ⟶ b) → (F a ⟶ F b)) : Show I Y where
  obj i := F (A.obj i)
  map t := f (A.map t)

lemma Sim.thenDo (h : A ≈₀ B) (F : Box X → Box Y)
    (f : ∀ {a b}, (a ⟶ b) → (F a ⟶ F b))
    (deg : ∀ {a b} (u : a ⟶ b), Deg 0 u → Deg 0 (f u))
    (iso : ∀ {a b} (u : a ⟶ b) [IsIso u], IsIso (f u))
    (comp : ∀ {a b c} (u : a ⟶ b) (v : b ⟶ c), f (u ≫ v) = f u ≫ f v) :
    A.thenDo F f ≈₀ B.thenDo F f := by
  obtain ⟨e, d, _, w⟩ := h
  refine ⟨fun i => f (e i), fun i => deg _ (d i), fun i => iso _, ?_⟩
  intro i j t
  exact (comp _ _).symm.trans ((congrArg f (w t)).trans (comp _ _))

/-- The full subquiver of elements satisfying `P`. -/
structure Cast (P : I → Prop) where
  i : I
  good : P i

instance (P : I → Prop) : Quiver (Cast P) := ⟨fun a b => a.i ⟶ b.i⟩

def castShow (P : I → Prop) (F : I → Box X)
    (f : ∀ {i j}, (i ⟶ j) → (F i ⟶ F j)) : Show (Cast P) X where
  obj a := F a.i
  map t := f t

noncomputable def selfShow (P : Box X → Prop) : Show (Cast P) X :=
  castShow P id (fun t => t)

lemma upgrade {P : I → Prop} {L R : I → Box X}
    {l : ∀ {i j}, (i ⟶ j) → (L i ⟶ L j)} {r : ∀ {i j}, (i ⟶ j) → (R i ⟶ R j)}
    (h : castShow P L l ≈₀ castShow P R r) :
    Nonempty (Upgrade P L R l r) := by
  obtain ⟨e, d, iso, w⟩ := h
  exact ⟨{
    go hi := e ⟨_, hi⟩
    deg hi := d _
    iso hi := iso _
    natural hi hj t := w (i := ⟨_, hi⟩) (j := ⟨_, hj⟩) t }⟩

end Show

end BSD.Moon.Box

namespace BSD.Moon.Box

open CategoryTheory

variable {X : Land} {I J : Type*} [Quiver I] [Quiver J]

/-- Curried two-input version of `Upgrade`. -/
structure Upgrade₂ (P : I → Prop) (Q : J → Prop)
    (L R : I → J → Box X)
    (l : ∀ {i i' j j'}, (i ⟶ i') → (j ⟶ j') → (L i j ⟶ L i' j'))
    (r : ∀ {i i' j j'}, (i ⟶ i') → (j ⟶ j') → (R i j ⟶ R i' j')) where
  go {i j} (hi : P i) (hj : Q j) : L i j ⟶ R i j
  deg {i j} (hi : P i) (hj : Q j) : Deg 0 (go hi hj)
  iso {i j} (hi : P i) (hj : Q j) : IsIso (go hi hj)
  natural {i i' j j'} (hi : P i) (hj : Q j) (hi' : P i') (hj' : Q j')
    (s : i ⟶ i') (t : j ⟶ j') :
    l s t ≫ go hi' hj' = go hi hj ≫ r s t

attribute [instance] Upgrade₂.iso
attribute [reassoc] Upgrade₂.natural

variable {P : I → Prop} {Q : J → Prop} {L R : I → J → Box X}
  {l : ∀ {i i' j j'}, (i ⟶ i') → (j ⟶ j') → (L i j ⟶ L i' j')}
  {r : ∀ {i i' j j'}, (i ⟶ i') → (j ⟶ j') → (R i j ⟶ R i' j')}

@[reassoc]
lemma Upgrade₂.inv_natural (e : Upgrade₂ P Q L R l r)
    {i i' j j'} (hi : P i) (hj : Q j) (hi' : P i') (hj' : Q j')
    (s : i ⟶ i') (t : j ⟶ j') :
    r s t ≫ inv (e.go hi' hj') = inv (e.go hi hj) ≫ l s t := by
  rw [← cancel_mono (e.go hi' hj')]
  simp [e.natural hi hj]

namespace Show

structure Duet (P : I → Prop) (Q : J → Prop) where
  i : I
  j : J
  good₁ : P i
  good₂ : Q j

instance (P : I → Prop) (Q : J → Prop) : Quiver (Duet P Q) :=
  ⟨fun a b => PProd (a.i ⟶ b.i) (a.j ⟶ b.j)⟩

def duetShow (P : I → Prop) (Q : J → Prop) (F : I → J → Box X)
    (f : ∀ {i i' j j'}, (i ⟶ i') → (j ⟶ j') → (F i j ⟶ F i' j')) :
    Show (Duet P Q) X where
  obj a := F a.i a.j
  map t := f t.1 t.2

lemma upgrade₂ (h : duetShow P Q L l ≈₀ duetShow P Q R r) :
    Nonempty (Upgrade₂ P Q L R l r) := by
  obtain ⟨e, d, iso, w⟩ := h
  exact ⟨{
    go hi hj := e ⟨_, _, hi, hj⟩
    deg hi hj := d _
    iso hi hj := iso _
    natural hi hj hi' hj' s t := w (i := ⟨_, _, hi, hj⟩) (j := ⟨_, _, hi', hj'⟩) ⟨s,t⟩ }⟩

end Show

end BSD.Moon.Box

end OAI.NumberTheory.BirchSwinnertonDyer
