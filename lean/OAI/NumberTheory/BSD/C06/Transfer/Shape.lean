module
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.C06.Transfer.Biprod
public import OAI.NumberTheory.BSD.C06.Transfer.Tile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Transfer
open ShaFiniteness
open scoped ShaFiniteness.AddSeed

/-- The shape of a raw transfer diagram.

Tensor on tiles is `Tile.block`. The coherence fields express that
the functor from pairs (tile, coefficient) is symmetric monoidal.
-/
structure Shape (N : Stage) [N.Tensor] where
  S : AddSeed.{2,1}
  [tensor : S.Tensor]
  atom : Tile ℚ → N.Obj → S.Obj
  map {a b : Tile ℚ} {X Y : N.Obj} : a.Edge b → (X ⟶ₒ Y) → (atom a X ⟶ₚ atom b Y)
  map_id (a : Tile ℚ) (X : N.Obj) :
    map a.id X.id = S.id _
  map_comp {a b c : Tile ℚ} {X Y Z : N.Obj}
      (g : b.Edge c) (f : a.Edge b) (ψ : Y ⟶ₒ Z) (φ : X ⟶ₒ Y) :
    map (g.comp f) (ψ ∘ₒ φ) = map g ψ ∘ₚ map f φ
  map_add {a b : Tile ℚ} {X Y : N.Obj} (f : a.Edge b) (φ ψ : X ⟶ₒ Y) :
    map f (φ + ψ) = map f φ + map f ψ

  tens (a b : Tile ℚ) (X Y : N.Obj) : atom (a.block b) (X ⊗ₒ Y) ≅ₚ atom a X ⊗ₚ atom b Y
  unit : atom (Tile.unit ℚ) N.unit ≅ₚ S.unit
  tens_nat {a a' b b' : Tile ℚ} {X X' Y Y' : N.Obj}
      (f : a.Edge a') (g : b.Edge b') (φ : X ⟶ₒ X') (ψ : Y ⟶ₒ Y') :
    (tens a' b' X' Y').hom ∘ₚ map (f.block g) (φ ⊗ₕ ψ) =
      map f φ ⊗ₘₚ map g ψ ∘ₚ (tens a b X Y).hom
  assoc (a b c : Tile ℚ) (X Y Z : N.Obj) :
    S.id (atom a X) ⊗ₘₚ (tens b c Y Z).hom ∘ₚ (tens a _ X _).hom ∘ₚ
        map (Tile.assoc a b c) (X.assoc Y Z).hom =
    (S.associator _ _ _).hom ∘ₚ (tens a b X Y).hom ⊗ₘₚ S.id (atom c Z) ∘ₚ
        (tens _ c _ Z).hom
  braid (a b : Tile ℚ) (X Y : N.Obj) :
    (tens b a Y X).hom ∘ₚ map (Tile.braid a b) (X.braid Y).hom =
      (S.braid _ _).hom ∘ₚ (tens a b X Y).hom
  unitLeft (a : Tile ℚ) (X : N.Obj) :
    map (Tile.unitLeft a) X.unitLeft.hom =
      (S.unitLeft _).hom ∘ₚ unit.hom ⊗ₘₚ S.id _ ∘ₚ (tens _ a _ X).hom
  unitRight (a : Tile ℚ) (X : N.Obj) :
    map (Tile.unitRight a) X.unitRight.hom =
      (S.unitRight _).hom ∘ₚ S.id _ ⊗ₘₚ unit.hom ∘ₚ (tens a _ X _).hom

attribute [instance] Shape.tensor

/-- A raw diagram on (tile, coefficient). Additive in coefficient. -/
structure Diagram (N : Stage) (C : Stage) where
  obj : Tile ℚ → N.Obj → C.Obj
  map {a b : Tile ℚ} {X Y : N.Obj} : a.Edge b → (X ⟶ₒ Y) → (obj a X ⟶ₒ obj b Y)
  map_id (a : Tile ℚ) (X : N.Obj) :
    map a.id X.id = (obj a X).id
  map_comp {a b c : Tile ℚ} {X Y Z : N.Obj}
      (g : b.Edge c) (f : a.Edge b) (ψ : Y ⟶ₒ Z) (φ : X ⟶ₒ Y) :
    map (g.comp f) (ψ ∘ₒ φ) = map g ψ ∘ₒ map f φ
  map_add {a b : Tile ℚ} {X Y : N.Obj} (f : a.Edge b) (φ ψ : X ⟶ₒ Y) :
    map f (φ + ψ) = map f φ + map f ψ

variable {N : Stage} [N.Tensor] {C : Stage}

namespace Shape

variable (P : Shape N)

attribute [simp] map_id map_comp map_add

/-- A presentation as a finite sum of atoms. -/
structure Sheet (d : P.S.Obj) where
  I : Type
  [fintype : Fintype I]
  a : I → Tile ℚ
  X : I → N.Obj
  bip : P.S.Biproduct d (fun i => P.atom (a i) (X i))

attribute [instance] Sheet.fintype

/-- Positivity here is on widths; coefficients can still be zero. -/
def Diagonal (d : P.S.Obj) : Prop :=
  ∃ s : P.Sheet d, ∀ i : s.I, ∃ r, (∀ j, 0 < r j) ∧ (s.a i).A = Herm.diag r

/-- All the required properties of a free additive completion. -/
structure Free : Prop where
  small : P.S.EssSmall
  sheet (d : P.S.Obj) : Nonempty (P.Sheet d)
  hasSum {I : Type} [Fintype I] (a : I → Tile ℚ) (X : I → N.Obj) :
    ∃ d, Nonempty (P.S.Biproduct d (fun i => P.atom (a i) (X i)))
  lift {C : Stage} (D : Diagram N C) :
    ∃ (M : P.S.Model C) (t : ∀ a X, M.obj (P.atom a X) ≅ₒ D.obj a X),
      ∀ {a b X Y} (f : a.Edge b) (φ : X ⟶ₒ Y),
        (t b Y).hom ∘ₒ M.map (P.map f φ) = D.map f φ ∘ₒ (t a X).hom
  liftTrans {C : Stage} (M L : P.S.Model C)
      (t : ∀ a X, M.obj (P.atom a X) ⟶ₒ L.obj (P.atom a X))
      (h : ∀ {a b X Y} (f : a.Edge b) (φ : X ⟶ₒ Y),
        t b Y ∘ₒ M.map (P.map f φ) = L.map (P.map f φ) ∘ₒ t a X) :
    ∃ u : M.NatTrans L, ∀ a X, u.app (P.atom a X) = t a X
  liftIso {C : Stage} (M L : P.S.Model C)
      (t : ∀ a X, M.obj (P.atom a X) ≅ₒ L.obj (P.atom a X))
      (h : ∀ {a b X Y} (f : a.Edge b) (φ : X ⟶ₒ Y),
        (t b Y).hom ∘ₒ M.map (P.map f φ) = L.map (P.map f φ) ∘ₒ (t a X).hom) :
    ∃ u : M.NatIso L, ∀ a X, u.app (P.atom a X) = t a X

end Shape

class HasShape : Prop where
  make (N : Stage) [N.Tensor] [N.Bounded] : ∃ P : Shape N, P.Free

namespace Shape
variable (P : Shape N) {a b : Tile ℚ} {X Y : N.Obj}

/-- Include the coefficient category at fixed tile. -/
@[implicit_reducible] def coeff (a : Tile ℚ) : N.toAddSeed.AddFun P.S where
  obj X := P.atom a X
  map φ := P.map a.id φ
  map_id := P.map_id a
  map_comp g f := by rw [← P.map_comp, Tile.id_comp]; rfl
  map_add := P.map_add _

@[implicit_reducible] def realizeCoeff (M : P.S.Model C) (a : Tile ℚ) :
    Stage.AddFun N C := (M.pre (P.coeff a)).toStage

/-- Pure wall object (trivial coefficient). -/
@[implicit_reducible] def gen (a : Tile ℚ) : P.S.Obj :=
  P.atom a N.unit

def genMap (f : a.Edge b) : P.gen a ⟶ₚ P.gen b :=
  P.map f N.unit.id

@[simp] theorem gen_id (a : Tile ℚ) : P.genMap a.id = P.S.id _ := P.map_id _ _

@[simp] theorem gen_comp {c : Tile ℚ} (g : b.Edge c) (f : a.Edge b) :
    P.genMap (g.comp f) = P.genMap g ∘ₚ P.genMap f :=
  P.map_comp g f N.unit.id N.unit.id

/-- Adjoin a pure wall block on the right. -/
def split (a b : Tile ℚ) (X : N.Obj) :
    P.atom (a.block b) X ≅ₚ P.atom a X ⊗ₚ P.gen b :=
  (((P.coeff _).mapIso X.unitRight.toSeed).symm).trans (P.tens a b X _)

def genSplit (a b : Tile ℚ) :
    P.gen (a.block b) ≅ₚ P.gen a ⊗ₚ P.gen b :=
  P.split a b N.unit

theorem split_hom (a b : Tile ℚ) (X : N.Obj) :
    (P.split a b X).hom =
      (P.tens a b X N.unit).hom ∘ₚ P.map (a.block b).id X.unitRight.symm.hom := rfl

theorem split_inv (a b : Tile ℚ) (X : N.Obj) :
    (P.split a b X).inv =
      P.map (a.block b).id X.unitRight.hom ∘ₚ (P.tens a b X N.unit).inv := rfl

theorem split_nat {a' b' : Tile ℚ} (f : a.Edge a') (g : b.Edge b') (φ : X ⟶ₒ Y) :
    (P.split a' b' Y).hom ∘ₚ P.map (f.block g) φ =
      P.map f φ ⊗ₘₚ P.genMap g ∘ₚ (P.split a b X).hom := by
  rw [P.split_hom, P.split_hom, P.S.assoc, ← P.map_comp, Tile.id_comp]
  symm
  rw [genMap, ← P.S.assoc, ← P.tens_nat, P.S.assoc, ← P.map_comp, Tile.Edge.comp_id]
  refine congrArg (fun z => _ ∘ₚ P.map (f.block g) z) ?_
  apply Stage.Obj.Hom.ext
  intro x
  apply Y.unitRight.injective
  change Y.unitRight ((φ ⊗ₕ N.unit.id) (X.unitRight.symm x)) =
    Y.unitRight (Y.unitRight.symm _)
  have h := DFunLike.congr_fun (Stage.Obj.unitRight_nat φ) (X.unitRight.symm x)
  rw [Stage.Obj.Iso.apply_symm_apply]
  exact h.trans (congrArg φ (X.unitRight.apply_symm_apply x))

theorem genSplit_nat {a' b' : Tile ℚ} (f : a.Edge a') (g : b.Edge b') :
    (P.genSplit a' b').hom ∘ₚ P.genMap (f.block g) =
      P.genMap f ⊗ₘₚ P.genMap g ∘ₚ (P.genSplit a b).hom :=
  P.split_nat f g N.unit.id

/-- Reindex a tile, keeping the coefficient. -/
def perm (a b : Tile ℚ) (e : a.ι ≃ b.ι) (h : a.A.reindex e = b.A) (X : N.Obj) :
    P.atom a X ≅ₚ P.atom b X where
  hom := P.map (Tile.perm a b e h) X.id
  inv := P.map (Tile.perm b a e.symm (Tile.reindex_symm h)) X.id
  hom_inv := by
    rw [← P.map_comp, Tile.perm_perm_symm]
    exact P.map_id _ _
  inv_hom := by
    rw [← P.map_comp, Tile.perm_symm_perm]
    exact P.map_id _ _

def genPerm (a b : Tile ℚ) (e : a.ι ≃ b.ι) (h : a.A.reindex e = b.A) :
    P.gen a ≅ₚ P.gen b := P.perm a b e h N.unit

theorem perm_hom (a b : Tile ℚ) (e h) (X : N.Obj) :
    (P.perm a b e h X).hom = P.map (Tile.perm a b e h) X.id := rfl

theorem genPerm_hom (a b : Tile ℚ) (e h) :
    (P.genPerm a b e h).hom = P.genMap (Tile.perm a b e h) := rfl

end Shape
end OAI.NumberTheory.BSD.Transfer
