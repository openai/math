module

public import OAI.NumberTheory.BSD.C06.Lex.Defs
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.AG.Nary.Defs
public import OAI.NumberTheory.BSD.AG.VB.TensorDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod

open AG

variable {ι : Type} [Finite ι] {S : ι → LexChart} {T : LexChart}
variable {C : Stage} [C.Tensor]

/-- An external product structure (natural isomorphism on split bundles). -/
structure XP (p : ∀ i, AG.Hom T.X (S i).X) (F : ∀ i, LexMod (S i) C) (G : LexMod T C) where
  iso (U : ∀ i, (S i).Obj) :
    G.on (VB.prodTensor fun i => (U i).vb.pull (p i)) ≅ₒ
      Obj.tensor fun i => (F i).obj (U i)
  naturality (U V : ∀ i, (S i).Obj) (f : ∀ i, (U i).vb ⟶ᵥ (V i).vb) :
    (iso V).hom.comp (G.hom (VB.Hom.prodTensor fun i => (f i).pull (p i))) =
      (Obj.Hom.tensor fun i => (F i).map (U i) (V i) (f i)).comp (iso U).hom

namespace XP

variable {p : ∀ i, AG.Hom T.X (S i).X} {F F' : ∀ i, LexMod (S i) C} {G G' : LexMod T C}

@[ext] theorem ext {x y : XP p F G} (h : ∀ U, x.iso U = y.iso U) : x = y := by
  cases x; cases y; cases funext h; rfl

variable (x : XP p F G)
theorem naturality_apply (U V : ∀ i, (S i).Obj) (f : ∀ i, (U i).vb ⟶ᵥ (V i).vb) (a) :
    x.iso V (G.hom (VB.Hom.prodTensor fun i => (f i).pull (p i)) a) =
      (Obj.Hom.tensor fun i => (F i).map (U i) (V i) (f i)) (x.iso U a) :=
  DFunLike.congr_fun (x.naturality U V f) a

variable (y : XP p F' G') (f : ∀ i, (F i).Hom (F' i))

/-- Exhibits `g` as the map induced by the tuple of maps `f`. -/
def IsMap (g : G.Hom G') : Prop :=
  ∀ (U : ∀ i, (S i).Obj), (y.iso U).hom.comp (g.on _) =
    (Obj.Hom.tensor fun i => (f i).app (U i)).comp (x.iso U).hom

/-- External product of maps, with the intended meaning when the geometry
is dense for `G` and `G'`. -/
def map : G.Hom G' := by
  letI : Nonempty (G.Hom G') := ⟨0⟩
  exact Classical.epsilon (x.IsMap y f)

theorem isMap_map_of_exists (h : ∃ g, x.IsMap y f g) : x.IsMap y f (x.map y f) :=
  Classical.epsilon_spec h

end XP

section Choice

variable (T) {K : Type} [CommRing K] [Over K T.X]

/-- Availability of an external product linear for prescribed scalars `k`. -/
def CanXP (k : C.KLin K) (p : ∀ i, AG.Hom T.X (S i).X)
    (F : ∀ i, LexMod (S i) C) : Prop :=
  ∃ G : LexMod T C, Nonempty (XP p F G) ∧ G.IsLinear k.toScalars

/-- A fixed external product. -/
def externals (k : C.KLin K) (p : ∀ i, AG.Hom T.X (S i).X)
    (F : ∀ i, LexMod (S i) C) : LexMod T C :=
  Classical.epsilon fun G => Nonempty (XP p F G) ∧ G.IsLinear k.toScalars

namespace CanXP

variable {T} {k : C.KLin K} {p : ∀ i, AG.Hom T.X (S i).X} {F : ∀ i, LexMod (S i) C}

theorem spec (h : CanXP T k p F) :
    Nonempty (XP p F (externals T k p F)) ∧ (externals T k p F).IsLinear k.toScalars :=
  Classical.epsilon_spec h

/-- A fixed external product structure. -/
def xp (h : CanXP T k p F) : XP p F (externals T k p F) :=
  h.spec.1.some

theorem isLinear (h : CanXP T k p F) : (externals T k p F).IsLinear k.toScalars :=
  h.spec.2

end CanXP
end Choice

/-! ## Binary -/

variable {S₁ S₂ : LexChart}

/-- Binary external product structure. -/
structure XP₂ (p : AG.Hom T.X S₁.X) (q : AG.Hom T.X S₂.X)
    (F : LexMod S₁ C) (G : LexMod S₂ C) (H : LexMod T C) where
  iso (U : S₁.Obj) (V : S₂.Obj) :
    H.on ((U.vb.pull p).tensor (V.vb.pull q)) ≅ₒ F.obj U ⊗ₒ G.obj V
  naturality (U U' : S₁.Obj) (V V' : S₂.Obj) (f : U.vb ⟶ᵥ U'.vb) (g : V.vb ⟶ᵥ V'.vb) :
    (iso U' V').hom.comp (H.hom ((f.pull p).tensor (g.pull q))) =
      (F.map U U' f ⊗ₕ G.map V V' g).comp (iso U V).hom

namespace XP₂

variable {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
  {F F' : LexMod S₁ C} {G G' : LexMod S₂ C} {H H' : LexMod T C}

@[ext] theorem ext {x y : XP₂ p q F G H} (h : ∀ U V, x.iso U V = y.iso U V) : x = y := by
  cases x; cases y; cases funext fun U => funext (h U); rfl

variable (x : XP₂ p q F G H)
theorem naturality_apply (U U' : S₁.Obj) (V V' : S₂.Obj)
    (f : U.vb ⟶ᵥ U'.vb) (g : V.vb ⟶ᵥ V'.vb) (a) :
    x.iso U' V' (H.hom ((f.pull p).tensor (g.pull q)) a) =
      (F.map U U' f ⊗ₕ G.map V V' g) (x.iso U V a) :=
  DFunLike.congr_fun (x.naturality U U' V V' f g) a

variable (y : XP₂ p q F' G' H') (f : F.Hom F') (g : G.Hom G')

/-- Exhibits `h` as the map induced by `f` and `g`. -/
def IsMap (h : H.Hom H') : Prop :=
  ∀ (U : S₁.Obj) (V : S₂.Obj),
    (y.iso U V).hom.comp (h.on _) = (f.app U ⊗ₕ g.app V).comp (x.iso U V).hom

/-- External product of maps, with the intended meaning in dense geometry. -/
def map : H.Hom H' := by
  letI : Nonempty (H.Hom H') := ⟨0⟩
  exact Classical.epsilon (x.IsMap y f g)

theorem isMap_map_of_exists (h : ∃ z, x.IsMap y f g z) : x.IsMap y f g (x.map y f g) :=
  Classical.epsilon_spec h

end XP₂

section Choice₂

variable (T)

/-- Availability of a binary external product. -/
def CanXP₂ (p : AG.Hom T.X S₁.X) (q : AG.Hom T.X S₂.X) (F : LexMod S₁ C) (G : LexMod S₂ C) :
    Prop :=
  ∃ H : LexMod T C, Nonempty (XP₂ p q F G H)

/-- A fixed binary external product. -/
def external (p : AG.Hom T.X S₁.X) (q : AG.Hom T.X S₂.X) (F : LexMod S₁ C) (G : LexMod S₂ C) :
    LexMod T C :=
  Classical.epsilon fun H => Nonempty (XP₂ p q F G H)

variable {T} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
  {F : LexMod S₁ C} {G : LexMod S₂ C}

/-- A fixed binary external product structure. -/
def CanXP₂.xp (h : CanXP₂ T p q F G) : XP₂ p q F G (F.external T p q G) :=
  (Classical.epsilon_spec h).some

end Choice₂

/-- Compatibility with a field of scalars, as needed to extend from pure maps.
Given the other standard hypotheses (geometry, flatness of values), this is
necessary and sufficient for existence of a binary external product. -/
def Balanced (K : Type) [CommRing K] [Over K S₁.X] [Over K S₂.X]
    (F : LexMod S₁ C) (G : LexMod S₂ C) : Prop :=
  ∀ (U : S₁.Obj) (V : S₂.Obj) (r : K),
    F.map U U (r • U.vb.id) ⊗ₕ (G.obj V).id = (F.obj U).id ⊗ₕ G.map V V (r • V.vb.id)

end OAI.NumberTheory.BSD.LexMod
