module

public import OAI.NumberTheory.BSD.C05.Env.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Defs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action
open ShaFiniteness Stage

/-- A shift, represented as an equivalence so that the composite
has the obvious function definitionally. -/
structure Motion (G : Type) [AddCommGroup G] extends Equiv G G where
  law : ∃ d, ∀ g, toFun g = g + d

namespace Motion
variable {G : Type} [AddCommGroup G]

instance : CoeFun (Motion G) (fun _ => G → G) := ⟨fun σ => σ.toFun⟩

@[ext]
lemma ext {σ τ : Motion G} (h : ∀ g, σ g = τ g) : σ = τ := by
  have e : σ.toEquiv = τ.toEquiv := Equiv.ext h
  cases σ; cases τ; cases e; rfl

@[implicit_reducible]
def id (G : Type) [AddCommGroup G] : Motion G where
  toEquiv := .refl _
  law := ⟨0, fun g => (add_zero g).symm⟩

@[implicit_reducible]
def comp (τ σ : Motion G) : Motion G where
  toEquiv := σ.toEquiv.trans τ.toEquiv
  law := by
    obtain ⟨d, hd⟩ := σ.law
    obtain ⟨e, he⟩ := τ.law
    refine ⟨d + e, fun g => ?_⟩
    change τ.toFun (σ.toFun g) = _
    rw [he, hd, add_assoc]

@[implicit_reducible]
def byAdd (d : G) : Motion G where
  toEquiv := Equiv.addRight d
  law := ⟨d, fun _ => rfl⟩

@[simp] lemma id_apply (g : G) : id G g = g := rfl
@[simp] lemma comp_apply (τ σ : Motion G) (g : G) : τ.comp σ g = τ (σ g) := rfl
@[simp] lemma byAdd_apply (d g : G) : byAdd d g = g + d := rfl

end Motion

/--
Translation-invariant exact transport, admitting uniformly volume-bounded
families. The right action by links for a monoidal functor `F` (in our
construction, a diagonal) plays the role of "tensoring by constants".
-/
structure Average (G : Type) [AddCommGroup G] (A B : Env)
    (F : AddFun A.C B.C) [F.Monoidal] where
  P : Transport (fun _ : G => A.C) B.C
  [exact : P.Exact]
  adm {X : G → A.C.Obj} (h : ∃ c, ∀ g, (X g).vol ≤ c) : P.adm X
  vol {X x} (l : P.Link X x) {c : ℝ} (h : ∀ g, (X g).vol = c) : x.vol = c
  rel_scalar {X x} (l : P.Link X x) (r : Kalg) :
    l.relHom l (fun g => A.scalars.map (X g) r) (B.scalars.map x r)

  roll (σ : Motion G) {X x} (l : P.Link X x) : P.Link (fun g => X (σ g)) x
  roll_id {X x} (l : P.Link X x) : roll (.id G) l = l
  roll_comp (τ σ : Motion G) {X x} (l : P.Link X x) :
    roll (τ.comp σ) l = roll σ (roll τ l)
  rel_roll (σ : Motion G) {X Y x y} {l : P.Link X x} {m : P.Link Y y}
      {f a} (h : l.relHom m f a) :
    (roll σ l).relHom (roll σ m) (fun g => f (σ g)) a

  right {X Y x y} (l : P.Link X x) (m : F.Link Y y) :
    P.Link (fun g => X g ⊗ₒ Y) (x ⊗ₒ y)
  rel_tens {X X' Y Y' x x' y y'}
      {l : P.Link X x} {l' : P.Link X' x'}
      {m : F.Link Y y} {m' : F.Link Y' y'}
      {f a e b} (h : l.relHom l' f a) (k : m.relHom m' e b) :
    (right l m).relHom (right l' m') (fun g => f g ⊗ₕ e) (a ⊗ₕ b)
  rel_assoc {X Y Z x y z}
      (l : P.Link X x) (m : F.Link Y y) (n : F.Link Z z) :
    (right (right l m) n).relIso (right l (m.tens n))
      (fun g => (X g).assoc Y Z) (x.assoc y z)
  roll_right (σ : Motion G) {X Y x y} (l : P.Link X x) (m : F.Link Y y) :
    roll σ (right l m) = right (roll σ l) m

attribute [instance] Average.exact

end OAI.NumberTheory.BSD.C05.Action
