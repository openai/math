module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneExposure

/-! Adjoining a family of leaves to a quiver representation,
including strip representations. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
open CategoryTheory DG LatticeModifications

variable (G : Graph) {M : Type} (atSeed : M → G.Obj)

inductive LeafEdge : Sum G.Obj M → Sum G.Obj M → Type
  | base {i j} (e : G.edge i j) : LeafEdge (.inl i) (.inl j)
  | bud (a) : LeafEdge (.inl (atSeed a)) (.inr a)

abbrev Leaf : Graph where
  Obj := Sum G.Obj M
  edge := LeafEdge G atSeed

abbrev OneLeaf (v : G.Obj) := Leaf G (fun _ : Unit => v)

variable {G} {A B : Type*} [Category* A] [Category* B]

def plant (x : G.Rep A) {Y : M → A} (u : ∀ a, x.obj (atSeed a) ⟶ Y a) :
    (Leaf G atSeed).Rep A where
  obj := Sum.elim x.obj Y
  map
    | .base e => x.map e
    | .bud a => u a

abbrev plantOne (x : G.Rep A) (v : G.Obj) {Y} (u : x.obj v ⟶ Y) :
    (OneLeaf G v).Rep A :=
  plant _ x (fun _ => u)

noncomputable def plantPost (x : G.Rep A) {Y : M → A} (u : ∀ a, x.obj (atSeed a) ⟶ Y a) (F : A ⥤ B) :
    (plant atSeed x u).post F ≅ plant atSeed (x.post F) (fun a => F.map (u a)) :=
  Graph.Rep.isoMk
    (fun | .inl _ => .refl _ | .inr _ => .refl _)
    (by
      intro i j e
      cases e <;> exact (Category.comp_id _).trans (Category.id_comp _).symm)

section strip
variable {T : Type} [Category.{0} T]
  (p : G.Obj → T → Prop) (v : G.Obj) (ok : T → Prop)

def Bud (p : G.Obj → T → Prop) (v : G.Obj) (ok : T → Prop) : Type :=
  {t // p v t ∧ ok t}

def water : Bud p v ok → (StripQuiver G p).Obj :=
  fun t => ⟨v,t.1,t.2.1⟩

abbrev Garden := Leaf _ (water p v ok)

def plantStrip :
    (Garden p v ok).Map (StripQuiver (OneLeaf G v) (fun _ (_ : T) => True)) where
  obj
    | .inl c => ⟨.inl c.seed,c.pos,trivial⟩
    | .inr t => ⟨.inr (),t.1,trivial⟩
  map
    | .base (.map f) => .map f
    | .base (.stroke e) => .stroke (.base e)
    | .bud _ => .stroke (.bud ())

end strip

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
