module

public import OAI.NumberTheory.EllipticRank.Gems.Catalog

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems.Catalog

variable {g : Grid} {C : Catalog.{0,0} g}

/-- Typed-tree implementation index. -/
inductive Tag (C : Catalog.{0,0} g)
  | seed (x : C.Key)
  | code (k : Shape.Code g)

@[reducible] def Tag.shape : C.Tag → Shape g
  | .seed x => C.shape x
  | .code k => k.shape

structure Tip (C : Catalog.{0,0} g) where
  n : ℕ
  src : Fin n → C.Tag
  k : Shape.Code g
  i : Shape.Code g
  e : (Shape.pi (fun j => (src j).shape)).Iso (k.shape.prod i.shape)

@[reducible] def Tip.out (t : C.Tip) : Bool → C.Tag
  | false => .code t.k
  | true => .code t.i

inductive Tree (C : Catalog.{0,0} g) : C.Tag → Type
  | leaf (x : C.Key) : Tree C (.seed x)
  | node (t : C.Tip) (arg : ∀ j, Tree C (t.src j)) (b : Bool) : Tree C (t.out b)

/-- A token. Its catalog shape is `Tok.shape`. -/
structure Tok (C : Catalog.{0,0} g) where
  tag : C.Tag
  tree : Tree C tag

abbrev Tok.shape (x : C.Tok) := x.tag.shape

/-- Tokenized catalog. -/
abbrev tokens (C : Catalog.{0,0} g) : Catalog.{0,0} g where
  Key := C.Tok
  shape := Tok.shape
  Aux := C.Aux
  auxSym := C.auxSym

/-- Primitive token. -/
abbrev Tok.seed (x : C.Key) : C.Tok := ⟨.seed x, .leaf x⟩

@[simp] theorem Tok.shape_seed (x : C.Key) : (seed x).shape = C.shape x := rfl

/-- Token inclusion. -/
def offer (C : Catalog.{0,0} g) : Rename C.Sym C.tokens.Sym where
  slot
    | .key x => .key (.seed x)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

/-- Split data. -/
structure Fork (C : Catalog.{0,0} g) where
  n : ℕ
  arg : Fin n → C.Tok
  K : Shape.Code g
  I : Shape.Code g
  e : ((SlotList.ofFamily arg).bundle C.tokens).Iso (K.shape.prod I.shape)

namespace Fork

abbrev src (f : C.Fork) : SlotList C.Tok := .ofFamily f.arg

abbrev shape (f : C.Fork) := f.src.bundle C.tokens

abbrev ctx (f : C.Fork) := f.src.lot C.tokens

abbrev tip (f : C.Fork) : C.Tip :=
  ⟨f.n, fun j => (f.arg j).tag, f.K, f.I, f.e⟩

/-- Both results. `false`: kernel. `true`: image. -/
@[implicit_reducible] def child (f : C.Fork) (b : Bool) : C.Tok :=
  ⟨_, .node f.tip (fun j => (f.arg j).tree) b⟩

abbrev k (f : C.Fork) := f.child false
abbrev i (f : C.Fork) := f.child true

@[simp] theorem shape_k (f : C.Fork) : f.k.shape = f.K.shape := rfl
@[simp] theorem shape_i (f : C.Fork) : f.i.shape = f.I.shape := rfl

theorem vol (f : C.Fork) : f.shape.vol = f.k.shape.vol + f.i.shape.vol := by
  rw [Shape.vol_eq_of_iso f.e, Shape.vol_prod]; rfl

theorem vol_child_le (f : C.Fork) (b) : (f.child b).shape.vol ≤ f.shape.vol := by
  rw [vol]
  cases b with
  | false => exact le_add_of_nonneg_right (Shape.vol_nonneg _)
  | true => exact le_add_of_nonneg_left (Shape.vol_nonneg _)

/-- Projection to image shape. -/
def proj (f : C.Fork) : f.shape.Hom f.i.shape :=
  (LinearMap.snd _ _ _).comp f.e.toLinearMap

/-- Inclusion from kernel shape. -/
def inc (f : C.Fork) : f.k.shape.Hom f.shape :=
  f.e.symm.toLinearMap.comp (LinearMap.inl _ _ _)

end Fork

namespace Tok

def view : C.Tok → C.Key ⊕ (C.Fork × Bool)
  | ⟨_, .leaf x⟩ => .inl x
  | ⟨_, .node t arg b⟩ =>
    .inr (⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩, b)

@[simp] theorem view_seed (x : C.Key) : (seed x).view = Sum.inl x := rfl
@[simp] theorem view_child (f : C.Fork) (b) : (f.child b).view = Sum.inr (f, b) := rfl

def unroll : C.Tok ≃ C.Key ⊕ (C.Fork × Bool) where
  toFun := view
  invFun := Sum.elim seed (fun p => p.1.child p.2)
  left_inv
    | ⟨_, .leaf _⟩ | ⟨_, .node ..⟩ => rfl
  right_inv
    | .inl _ | .inr _ => rfl

@[elab_as_elim]
theorem induction {motive : C.Tok → Prop}
    (seed : ∀ x : C.Key, motive (.seed x))
    (child : ∀ (f : C.Fork) (b : Bool), (∀ j, motive (f.arg j)) → motive (f.child b))
    (x : C.Tok) : motive x := by
  obtain ⟨_, t⟩ := x
  induction t with
  | leaf x => exact seed x
  | node t arg b ih =>
    exact child ⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩ b ih
end Tok

namespace Tok

/-- Evaluate tokens recursively. Reduction on both forms by rfl. -/
def fold {β : Sort*} (x₀ : C.Key → β)
    (child : (f : C.Fork) → Bool → (Fin f.n → β) → β) (x : C.Tok) : β :=
  Tree.rec (motive := fun _ _ => β) x₀
    (fun t arg => child ⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩) x.tree

def depth : C.Tok → ℕ := fold (fun _ => 0) (fun _ _ d => Finset.univ.sup d + 1)

/-- Size bound (arity, volume) at every node, no depth bound here. -/
def Fits (m : ℕ) : C.Tok → Prop :=
  fold (fun x => (C.shape x).vol ≤ m)
    (fun f _ r => f.n ≤ m ∧ f.shape.vol ≤ m ∧ ∀ j, r j)

@[simp] theorem depth_seed (x : C.Key) : (seed x).depth = 0 := rfl
@[simp] theorem fits_seed (m : ℕ) (x : C.Key) :
    (seed x).Fits m ↔ (C.shape x).vol ≤ m := .rfl

end Tok

namespace Fork

def depth (f : C.Fork) := Finset.univ.sup (fun j => (f.arg j).depth) + 1

def Fits (m : ℕ) (f : C.Fork) : Prop :=
  f.n ≤ m ∧ f.shape.vol ≤ m ∧ ∀ j, (f.arg j).Fits m

@[simp] theorem depth_child (f : C.Fork) (b) : (f.child b).depth = f.depth := rfl

@[simp] theorem fits_child (m) (f : C.Fork) (b) : (f.child b).Fits m ↔ f.Fits m := .rfl

theorem arg_lt (f : C.Fork) (j) : (f.arg j).depth < f.depth :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (f.arg j).depth) (Finset.mem_univ j))

end Fork

theorem Tok.Fits.vol {m} {x : C.Tok} (h : x.Fits m) : x.shape.vol ≤ m := by
  induction x using Tok.induction with
  | seed => exact h
  | child f b =>
    rw [Fork.fits_child] at h
    exact (f.vol_child_le b).trans h.2.1

end OAI.NumberTheory.EllipticRank.Gems.Catalog
