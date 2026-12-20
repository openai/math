module
public import OAI.NumberTheory.BSD.C06.Transfer.TileSMC
public import OAI.NumberTheory.BSD.C05.TensorWall.Defs

/-!
# Wall systems as representations of the tile category

A symmetric wall system amounts to a valid tile representation.
A tensor wall system corresponds to a valid (at scale one) strong
symmetric monoidal one. To use SMC APIs (coherence, etc.), pass
through `TensorWall.functor`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Cat

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] {C : Stage}
  {ι κ : Type} [Finite ι] [Finite κ] {a b a' b' : Tile R} {c : ℝ}

namespace SymWall
variable (W : SymWall R C c)

def map (f : a.Edge b) : W.obj a.A ⟶ₒ W.obj b.A :=
  (W.D f.w).run _ _ ∘ₒ (W.reindex f.e rfl).hom

theorem map_reindex (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    W.map (Tile.reindex e h) = (W.reindex e h).hom := by
  subst B
  change (W.D 0).run (A.reindex e) (A.reindex e) ∘ₒ (W.reindex e (A := A) rfl).hom = _
  rw [WallAct.zero, GOp.run_one]; rfl

theorem map_perm (a b : Tile R) (e : a.ι ≃ b.ι) (h : a.A.reindex e = b.A) :
    W.map (Tile.perm a b e h) = (W.reindex e h).hom :=
  W.map_reindex e h

set_option backward.isDefEq.respectTransparency false in
theorem map_wall (p : WallPos ι R) {A B} (h : A + WallPos.weight p = B) :
    W.map (Tile.wall p h) = (W.D p).run A B := by
  change (W.D p).run A B ∘ₒ (W.reindex (Equiv.refl ι) (A := A) (B := A) rfl).hom = _
  rw [W.reindex_id]; rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem map_id (a : Tile R) : W.map a.id = (W.obj a.A).id := by
  rw [Tile.id, W.map_perm, W.reindex_id]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem map_comp (g : b.Edge a') (f : a.Edge b) :
    W.map (g.comp f) = W.map g ∘ₒ W.map f := by
  have hg : b.A.reindex g.e + (W.D g.w).deg = a'.A := by
    rw [WallAct.deg]; exact g.eqn
  change (W.D (WallPos.pad g.e.toEmbedding f.w + g.w)).run
      ((a.A.reindex f.e).reindex g.e) _ ∘ₒ
      (W.reindex (f.e.trans g.e) (B := (a.A.reindex f.e).reindex g.e) rfl).hom = _
  rw [WallAct.add', GOp.run_mul_left _ _ _ hg,
      W.reindex_trans f.e g.e rfl rfl, Hom.assoc, ← Hom.assoc _ _ (W.reindex f.e _).hom,
      ← W.reindex_nat g.e f.w rfl rfl f.eqn]
  rfl

@[implicit_reducible] def rep : TileRep R C where
  obj a := W.obj a.A
  map := W.map
  map_id := W.map_id
  map_comp := W.map_comp

theorem rep_obj (a : Tile R) : W.rep.obj a = W.obj a.A := rfl
theorem rep_map (f : a.Edge b) : W.rep.map f = W.map f := rfl

theorem rep_wall (ι : Type) [Finite ι] : W.rep.wall ι = W.D (ι := ι) := by
  apply WallAct.ext
  funext p
  apply GOp.ext_on (by simp)
  intro A B h
  rw [WallAct.deg] at h
  exact (W.rep.wall_run p h).trans (W.map_wall p h)

theorem rep_reindex (e : ι ≃ κ) {A : Herm ι R} {B : Herm κ R} (h : A.reindex e = B) :
    W.rep.reindex e h = W.reindex e h := by
  ext x
  exact DFunLike.congr_fun (W.map_reindex e h) x

theorem rep_valid : W.rep.Valid c where
  vol a := (W.sys _).vol a.A
  cover ι _ := by rw [rep_wall]; exact (W.sys ι).cover

end SymWall

namespace TileRep

variable {F : TileRep R C}

@[implicit_reducible] def Valid.symWall (h : F.Valid c) : SymWall R C c where
  sys := h.sys
  reindex := F.reindex
  reindex_id A _ := F.map_id A.tile
  reindex_trans e f A B D he hf hef :=
    ((F.map_comp (Tile.reindex f hf) (Tile.reindex e he)).symm.trans
      (congrArg F.map (Tile.perm_trans (a := A.tile)
        (b := B.tile) (c := D.tile) e f he hf hef))).symm
  reindex_nat e p _ _ _ _ h h' _ := F.reindex_wall e h h' p

theorem Valid.symWall_map (h : F.Valid c) (f : a.Edge b) :
    h.symWall.map f = F.map f := by
  change (F.wall _ f.w).run (a.A.reindex f.e) b.A ∘ₒ F.map (Tile.perm a _ f.e rfl) = F.map f
  rw [F.wall_run f.w f.eqn, ← F.map_comp]
  exact congrArg F.map f.factor.symm

end TileRep

theorem SymWall.map_eq (W : SymWall R C c) (f : a.Edge b) {B}
    (h : a.A.reindex f.e = B) :
    W.map f = (W.D f.w).run B b.A ∘ₒ (W.reindex f.e h).hom := by
  subst B; rfl

variable [C.Tensor]

namespace TensorWall
variable (W : TensorWall R C)

def tileSplit (a b : Tile R) :
    W.obj (a.block b).A ≅ₒ W.obj a.A ⊗ₒ W.obj b.A :=
  W.split (A := a.A) (B := b.A) rfl

omit [C.Tensor] in
private theorem sq_comp {A B D A' B' D' : C.Obj}
    {f : A ⟶ₒ B} {g : B ⟶ₒ D} {f' : A' ⟶ₒ B'} {g' : B' ⟶ₒ D'}
    {p : A ⟶ₒ A'} {q : B ⟶ₒ B'} {r : D ⟶ₒ D'}
    (hf : q ∘ₒ f = f' ∘ₒ p) (hg : r ∘ₒ g = g' ∘ₒ q) :
    r ∘ₒ g ∘ₒ f = (g' ∘ₒ f') ∘ₒ p := by
  rw [← Hom.assoc, hg, Hom.assoc, hf, ← Hom.assoc]

theorem tileSplit_nat (f : a.Edge a') (g : b.Edge b') :
    (W.tileSplit a' b').hom ∘ₒ W.map (f.block g) =
    W.map f ⊗ₕ W.map g ∘ₒ (W.tileSplit a b).hom := by
  have hb : (a.block b).A.reindex (f.block g).e =
      (a.A.reindex f.e).block (b.A.reindex g.e) :=
    Tile.block_reindex _ _ _ _
  rw [W.map_eq _ hb]
  rw [W.map_eq f rfl, W.map_eq g rfl, Hom.tens_comp]
  exact sq_comp
    (W.split_reindex f.e g.e (A := a.A) (B := b.A) rfl rfl rfl rfl hb)
    (W.split_nat f.w g.w rfl rfl f.eqn g.eqn)

/-- Use to transport tensor coherence to the wall system. -/
def functor : (Tile.smc R).Fun C.smc := W.rep.toSMC

instance : W.functor.Monoidal where
  unit := W.unit.toSMC
  tens a b := (W.tileSplit a b).toSMC
  naturality := W.tileSplit_nat
  assoc a b d := by
    have h := W.assoc (A := (Tile.A a)) (B := (Tile.A b)) (E := (Tile.A d))
      rfl rfl rfl rfl (Tile.assoc_width ..)
    rw [← W.map_reindex] at h
    exact h
  braid a b := by
    have h := W.braid (A := (Tile.A a)) (B := (Tile.A b)) rfl rfl (Tile.braid_width ..)
    rw [← W.map_reindex] at h
    exact h
  unitLeft a := by
    have h := W.unitLeft (A := Tile.A a) rfl (Tile.unitLeft_width _)
    rw [← W.map_reindex] at h
    exact h
  unitRight a := by
    have h := W.unitRight (A := Tile.A a) rfl (Tile.unitRight_width _)
    rw [← W.map_reindex] at h
    exact h

theorem functor_obj (a : Tile R) : W.functor.obj a.sObj = (W.obj a.A).sObj := rfl
theorem functor_map (f : a.Edge b) : W.functor.map f = W.map f := rfl
theorem functor_unitIso : W.functor.unitIso = W.unit.toSMC := rfl
theorem functor_tensIso (a b : Tile R) :
    W.functor.tensIso a.sObj b.sObj = (W.tileSplit a b).toSMC := rfl

end TensorWall

namespace TileRep
variable (F : TileRep R C) [F.toSMC.Monoidal]

def tileSplit (a b : Tile R) :
    F.obj (a.block b) ≅ₒ F.obj a ⊗ₒ F.obj b :=
  Iso.ofSMC (F.toSMC.tensIso a.sObj b.sObj)

omit [Algebra R ℝ] in
theorem tileSplit_nat (f : a.Edge a') (g : b.Edge b') :
    (F.tileSplit a' b').hom ∘ₒ F.map (f.block g) =
      F.map f ⊗ₕ F.map g ∘ₒ (F.tileSplit a b).hom :=
  F.toSMC.tensIso_nat f g

def widthSplit {A : Herm ι R} {B : Herm κ R} {S}
    (h : A.block B = S) : F.atWidth S ≅ₒ F.atWidth A ⊗ₒ F.atWidth B := by
  subst S; exact F.tileSplit A.tile B.tile

variable {F}

@[implicit_reducible] def Valid.tensorWall (v : F.Valid 1) : TensorWall R C where
  toSymWall := v.symWall
  unit := Iso.ofSMC F.toSMC.unitIso
  split := F.widthSplit
  split_nat p q A A' B B' S S' h h' ha hb := by
    subst S
    subst S'
    change _ ∘ₒ (F.wall _ _).run _ _ =
      (F.wall _ p).run A A' ⊗ₕ (F.wall _ q).run B B' ∘ₒ _
    rw [F.wall_run _ (Tile.pad_wall_block ha hb), F.wall_run _ ha, F.wall_run _ hb]
    have t := F.tileSplit_nat (Tile.wall p ha) (Tile.wall q hb)
    rw [Tile.wall_block] at t
    exact t
  split_reindex e g A B S A' B' S' h h' ha hb _ := by
    subst S
    subst S'
    have t := F.tileSplit_nat (Tile.perm A.tile A'.tile e ha) (Tile.perm B.tile B'.tile g hb)
    rw [Tile.perm_block] at t
    exact t
  assoc {ι κ μ} _ _ _ {A B E AB BE L T} h₁ h₂ hl ht _ := by
    subst AB BE L T
    exact SMC.Fun.Monoidal.assoc (F := F.toSMC) A.tile B.tile E.tile
  braid {ι κ} _ _ {A B S T} h h' _ := by
    subst S T
    exact SMC.Fun.Monoidal.braid (F := F.toSMC) A.tile B.tile
  unitLeft {ι} _ {A S} h _ := by
    subst S
    exact SMC.Fun.Monoidal.unitLeft (F := F.toSMC) A.tile
  unitRight {ι} _ {A S} h _ := by
    subst S
    exact SMC.Fun.Monoidal.unitRight (F := F.toSMC) A.tile

theorem Valid.tensorWall_map (v : F.Valid 1) (f : a.Edge b) :
    v.tensorWall.map f = F.map f := v.symWall_map f

theorem Valid.tensorWall_tileSplit (v : F.Valid 1) (a b : Tile R) :
    v.tensorWall.tileSplit a b = F.tileSplit a b := rfl

end TileRep

/-- A monoidal representation (with validity) gives a tensor wall system. -/
@[implicit_reducible] def TensorWall.ofFunctor (F : (Tile.smc R).Fun C.smc) [F.Monoidal]
    (v : (TileRep.ofSMC F).Valid 1) : TensorWall R C :=
  letI : (TileRep.ofSMC F).toSMC.Monoidal := inferInstanceAs F.Monoidal
  v.tensorWall

end OAI.NumberTheory.BSD
