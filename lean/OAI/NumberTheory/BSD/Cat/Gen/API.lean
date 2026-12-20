module
public import OAI.NumberTheory.BSD.Cat.Gen.Tensor
public import OAI.NumberTheory.BSD.Cat.Gen.BiDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace AddSeed.Model

variable {S : AddSeed} {C D : Stage}
variable (M : S.Model C)

/-- Preservation of right-exact sequences on generators. -/
def PreservesRExact (N : S.Model D) : Prop :=
  ∀ {X Y Z : S.Obj} (f : X ⟶ₚ Y) (g : Y ⟶ₚ Z),
    (M.map f).RExact (M.map g) → (N.map f).RExact (N.map g)

/-- For each wire g, a wire presenting its kernel as image in both models. -/
def CommonKernels (N : S.Model D) : Prop :=
  ∀ {Y Z : S.Obj} (g : Y ⟶ₚ Z), ∃ (X : S.Obj) (f : X ⟶ₚ Y),
    (M.map f).Exact (M.map g) ∧ (N.map f).Exact (N.map g)

variable [S.Tensor]

/-- A biadditive lift of tensor multiplication to the model stage. -/
structure BiExt (p : Stage.BiAddFun C C C) where
  tens (X Y : S.Obj) : M.obj (X ⊗ₚ Y) ≅ₒ p.obj (M.obj X) (M.obj Y)
  naturality {X X' Y Y' : S.Obj} (f : X ⟶ₚ X') (g : Y ⟶ₚ Y') :
    (tens X' Y').hom ∘ₒ M.map (f ⊗ₘₚ g) =
    p.map (M.map f) (M.map g) ∘ₒ (tens X Y).hom

namespace BiExt

variable {M} {p : Stage.BiAddFun C C C} (b : M.BiExt p)

def rightCut (Y : S.Obj) {X : S.Obj} (U : (M.obj X).Cut) :
    (M.obj (X ⊗ₚ Y)).Cut :=
  (b.tens X Y).symm.hom.map ((p.right (M.obj Y)).cut U)

def leftCut (X : S.Obj) {Y : S.Obj} (V : (M.obj Y).Cut) :
    (M.obj (X ⊗ₚ Y)).Cut :=
  (b.tens X Y).symm.hom.map ((p.left (M.obj X)).cut V)

/-- Cut-level coherence conditions. Associativity need only be
checked with the cut on the first argument. -/
structure Compatible : Prop where
  braid {X} (Y : S.Obj) (U : (M.obj X).Cut) :
    (M.map (S.braid X Y).hom).map (b.rightCut Y U) = b.leftCut Y U
  assoc {X} (Y Z : S.Obj) (U : (M.obj X).Cut) :
    (M.map (S.associator X Y Z).hom).map (b.rightCut Z (b.rightCut Y U)) =
      b.rightCut (Y ⊗ₚ Z) U
  unit {X} (U : (M.obj X).Cut) :
    (M.map (S.unitRight X).hom).map (b.rightCut S.unit U) = U

structure Constraints where
  assoc (X Y Z : C.Obj) : p.obj (p.obj X Y) Z ≅ₒ p.obj X (p.obj Y Z)
  braid (X Y : C.Obj) : p.obj X Y ≅ₒ p.obj Y X
  unitLeft (X : C.Obj) : p.obj (M.obj S.unit) X ≅ₒ X
  unitRight (X : C.Obj) : p.obj X (M.obj S.unit) ≅ₒ X

  assoc_nat {X X' Y Y' Z Z' : C.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (h : Z ⟶ₒ Z') :
    (assoc X' Y' Z').hom ∘ₒ p.map (p.map f g) h = p.map f (p.map g h) ∘ₒ (assoc X Y Z).hom
  braid_nat {X X' Y Y' : C.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (braid X' Y').hom ∘ₒ p.map f g = p.map g f ∘ₒ (braid X Y).hom
  unitLeft_nat {X X' : C.Obj} (f : X ⟶ₒ X') :
    (unitLeft X').hom ∘ₒ p.map (M.obj S.unit).id f = f ∘ₒ (unitLeft X).hom
  unitRight_nat {X X' : C.Obj} (f : X ⟶ₒ X') :
    (unitRight X').hom ∘ₒ p.map f (M.obj S.unit).id = f ∘ₒ (unitRight X).hom

  assoc_compat (X Y Z : S.Obj) :
    p.map (M.obj X).id (b.tens Y Z).hom ∘ₒ (b.tens X (Y ⊗ₚ Z)).hom ∘ₒ
      M.map (S.associator X Y Z).hom =
    (assoc (M.obj X) (M.obj Y) (M.obj Z)).hom ∘ₒ p.map (b.tens X Y).hom (M.obj Z).id ∘ₒ
      (b.tens (X ⊗ₚ Y) Z).hom
  braid_compat (X Y : S.Obj) :
    (b.tens Y X).hom ∘ₒ M.map (S.braid X Y).hom =
    (braid (M.obj X) (M.obj Y)).hom ∘ₒ (b.tens X Y).hom
  unitLeft_compat (X : S.Obj) :
    M.map (S.unitLeft X).hom = (unitLeft (M.obj X)).hom ∘ₒ (b.tens S.unit X).hom
  unitRight_compat (X : S.Obj) :
    M.map (S.unitRight X).hom = (unitRight (M.obj X)).hom ∘ₒ (b.tens X S.unit).hom

/-- Package yielding `C.Tensor` and `M.Monoidal` with unit `M.obj S.unit`,
multiplication `p`, unit comparison identity and tensor comparison `b.tens`. -/
structure Complete extends Constraints b where
  pentagon (W X Y Z : C.Obj) :
    p.map W.id (assoc X Y Z).hom ∘ₒ (assoc W (p.obj X Y) Z).hom ∘ₒ p.map (assoc W X Y).hom Z.id =
    (assoc W X (p.obj Y Z)).hom ∘ₒ (assoc (p.obj W X) Y Z).hom
  triangle (X Y : C.Obj) :
    p.map X.id (unitLeft Y).hom ∘ₒ (assoc X (M.obj S.unit) Y).hom = p.map (unitRight X).hom Y.id
  symmetry (X Y : C.Obj) :
    (braid Y X).hom ∘ₒ (braid X Y).hom = (p.obj X Y).id
  hexagon (X Y Z : C.Obj) :
    (assoc Y Z X).hom ∘ₒ (braid X (p.obj Y Z)).hom ∘ₒ (assoc X Y Z).hom =
    p.map Y.id (braid X Z).hom ∘ₒ (assoc Y X Z).hom ∘ₒ p.map (braid X Y).hom Z.id

  rexact (X : C.Obj) {Y Y' Y'' : C.Obj} {g : Y ⟶ₒ Y'} {h : Y' ⟶ₒ Y''} :
    g.RExact h → (p.map X.id g).RExact (p.map X.id h)

namespace Complete

variable {b} (k : b.Complete)

@[implicit_reducible] def tensor : C.Tensor where
  obj := p.obj
  unit := M.obj S.unit
  map := p.map
  map_id := p.map_id
  map_comp := p.map_comp
  add_map := p.add_map
  map_add := p.map_add
  assoc := k.assoc
  braid := k.braid
  unitLeft := k.unitLeft
  unitRight := k.unitRight
  assoc_nat := k.assoc_nat
  braid_nat := k.braid_nat
  unitLeft_nat := k.unitLeft_nat
  unitRight_nat := k.unitRight_nat
  pentagon := k.pentagon
  triangle := k.triangle
  symmetry := k.symmetry
  hexagon := k.hexagon
  rexact := k.rexact

@[implicit_reducible] def monoidal : letI := k.tensor; M.Monoidal :=
  letI := k.tensor
  { tens := b.tens
    unit := .refl _
    naturality := b.naturality
    assoc := k.assoc_compat
    braid := k.braid_compat
    unitLeft := fun X => by
      change _ = _ ∘ₒ C.unit.id ⊗ₕ (M.obj X).id ∘ₒ _
      rw [Stage.Obj.id_tens_id]
      exact k.unitLeft_compat X
    unitRight := fun X => by
      change _ = _ ∘ₒ (M.obj X).id ⊗ₕ C.unit.id ∘ₒ _
      rw [Stage.Obj.id_tens_id]
      exact k.unitRight_compat X }

end Complete
end BiExt

variable [C.Tensor] [M.Monoidal]

def biExt : M.BiExt C.biTensor where
  tens := M.tensIso
  naturality := M.tensIso_nat

end AddSeed.Model

open scoped AddSeed
universe u v

class GenAPI : Prop where
  /-- Two natural transformations that agree on generators are equal. -/
  natTrans_ext {S : AddSeed.{u,v}} {C D : Stage}
      (M : S.Model C) {F G : Stage.AddFun C D} [F.RExact]
      (h : M.Covers ∨ (M.Generates ∧ G.LExact))
      (a b : F.NatTrans G)
      (hab : ∀ X, a.app (M.obj X) = b.app (M.obj X)) :
    a = b
  /-- Extend a transformation given on generators, respecting cuts.
  The cut condition is automatic with full covering generators. -/
  extend_natTrans {S : AddSeed.{u,v}} {C D : Stage}
      (M : S.Model C) (F G : Stage.AddFun C D) [F.RExact]
      (h : M.Covers ∨ (M.Generates ∧ G.LExact))
      (t : (M.post F).NatTrans (M.post G))
      (hc : (M.Full ∧ M.Covers) ∨
        (∀ X (U : (M.obj X).Cut), (t.app X).map (F.cut U) ≤ G.cut U)) :
    ∃ a : F.NatTrans G, ∀ X, a.app (M.obj X) = t.app X
  extend_natIso {S : AddSeed.{u,v}} {C D : Stage}
      (M : S.Model C) (F G : Stage.AddFun C D) [F.RExact] [G.RExact]
      (h : M.Covers ∨ (M.Generates ∧ F.Exact ∧ G.Exact))
      (t : (M.post F).NatIso (M.post G))
      (hc : (M.Full ∧ M.Covers) ∨
        (∀ X (U : (M.obj X).Cut), (t.app X).hom.map (F.cut U) = G.cut U)) :
    ∃ a : F.NatIso G, ∀ X, a.app (M.obj X) = t.app X

  /-- Test for PreservesRExact. Assume M full covering, and hz (e.g. M faithful).
  Suffices that for each wire g epic in M, it is epic in N too and some wire
  presents its kernel as image in both. -/
  preservesRExact_of {S : AddSeed.{u,v}} {C D : Stage}
      (M : S.Model C) (N : S.Model D) (hf : M.Full) (hc : M.Covers)
      (hz : ∀ {X Y : S.Obj} (f : X ⟶ₚ Y), M.map f = 0 → N.map f = 0)
      (hk : ∀ {Y Z : S.Obj} (g : Y ⟶ₚ Z), Function.Surjective (M.map g) →
        ∃ (X : S.Obj) (f : X ⟶ₚ Y),
          (M.map f).RExact (M.map g) ∧ (N.map f).RExact (N.map g)) :
    M.PreservesRExact N
  /-- Extend to a right-exact additive functor. -/
  extend_rexact {S : AddSeed.{u,v}} {C D : Stage}
      (M : S.Model C) (N : S.Model D) (hf : M.Full) (hc : M.Covers)
      (h : M.PreservesRExact N) :
    ∃ E : M.Extension N, E.F.RExact
  exact_of {S : AddSeed.{u,v}} {C D : Stage}
      {M : S.Model C} {N : S.Model D}
      (E : M.Extension N) [E.F.RExact] (hf : M.Full) (hc : M.Covers)
      (h : M.CommonKernels N) :
    E.F.Exact

  /-- Finish coherent tensor structure (`p`, `b.tens` preserved definitionally). -/
  complete {S : AddSeed.{u,v}} [S.Tensor] {C : Stage}
      {M : S.Model C} {p : Stage.BiAddFun C C C} [p.RExact]
      (b : M.BiExt p)
      (h : M.Covers ∨ (M.Generates ∧ p.Exact))
      (hc : (M.Full ∧ M.Covers) ∨ b.Compatible) :
    Nonempty b.Complete
  /-- Build a right-exact tensor structure. -/
  tensor_exists {S : AddSeed.{u,v}} [S.Tensor] {C : Stage}
      (M : S.Model C) (hf : M.Full) (hc : M.Covers)
      (h : ∀ Y, M.PreservesRExact (M.pre (S.tensRight Y))) :
    ∃ _ : C.Tensor, Nonempty M.Monoidal
  /-- Finish monoidal structure on an extension. -/
  monoidal_exists {S : AddSeed.{u,v}} [S.Tensor] {C D : Stage} [C.Tensor] [D.Tensor]
      {M : S.Model C} {N : S.Model D} [M.Monoidal] [N.Monoidal]
      (E : M.Extension N) [E.F.RExact]
      (h : M.Covers ∨ (M.Generates ∧ C.TensorFlat ∧ D.TensorFlat ∧ E.F.Exact))
      (hc : (M.Full ∧ M.Covers) ∨ E.Cyl) :
    ∃ _ : E.F.Monoidal, E.Monoidal

namespace AddSeed.Model

export GenAPI (natTrans_ext extend_natTrans extend_natIso preservesRExact_of extend_rexact
  tensor_exists)

namespace BiExt

export GenAPI (complete)

end BiExt
namespace Extension

export GenAPI (exact_of monoidal_exists)

end Extension

theorem extend_rexact_monoidal [GenAPI.{u,v}]
    {S : AddSeed.{u,v}} [S.Tensor] {C D : Stage} [C.Tensor] [D.Tensor]
    (M : S.Model C) (N : S.Model D) [M.Monoidal] [N.Monoidal]
    (hf : M.Full) (hc : M.Covers) (h : M.PreservesRExact N) :
    ∃ (E : M.Extension N) (_ : E.F.Monoidal), E.F.RExact ∧ E.Monoidal := by
  obtain ⟨E, hE⟩ := M.extend_rexact N hf hc h
  obtain ⟨t, ht⟩ := E.monoidal_exists (.inl hc) (.inl ⟨hf, hc⟩)
  exact ⟨E, t, hE, ht⟩

end AddSeed.Model
end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

class Generators : Prop where
  g00 : ShaFiniteness.GenAPI.{0,0}
  g01 : ShaFiniteness.GenAPI.{0,1}
  g02 : ShaFiniteness.GenAPI.{0,2}
  g03 : ShaFiniteness.GenAPI.{0,3}
  g10 : ShaFiniteness.GenAPI.{1,0}
  g11 : ShaFiniteness.GenAPI.{1,1}
  g12 : ShaFiniteness.GenAPI.{1,2}
  g13 : ShaFiniteness.GenAPI.{1,3}
  g20 : ShaFiniteness.GenAPI.{2,0}
  g21 : ShaFiniteness.GenAPI.{2,1}
  g22 : ShaFiniteness.GenAPI.{2,2}
  g23 : ShaFiniteness.GenAPI.{2,3}
  g30 : ShaFiniteness.GenAPI.{3,0}
  g31 : ShaFiniteness.GenAPI.{3,1}
  g32 : ShaFiniteness.GenAPI.{3,2}
  g33 : ShaFiniteness.GenAPI.{3,3}

namespace Generators

attribute [instance] g00 g01 g02 g03 g10 g11 g12 g13 g20 g21 g22 g23 g30 g31 g32 g33

end Generators
end OAI.NumberTheory.BSD
