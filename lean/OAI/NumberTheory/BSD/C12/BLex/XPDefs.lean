module

public import OAI.NumberTheory.BSD.C06.XP.RelDefs
public import OAI.NumberTheory.BSD.C12.BLex.Linear
public import OAI.NumberTheory.BSD.C12.BLex.Integral

/-!
# Bundle-valued external products

* `XP`, `XP₂` are witnesses, analogous to their LexMod counterparts,
  with `over` and `gen` projections. `x.iso` is the resulting bundle
  isomorphism on split arguments.
* Induced maps `x.map y f`: strict projection `over`. Correct behavior
  under geometric hypotheses, later. `x.IsMap` abbreviates the
  corresponding condition on `over`.
* Chosen objects `externals`, `external` as for LexMod. For valid
  parameters, both projections are equal to the LexMod choices
  (and both projections of the XP structures are the LexMod ones,
  up to those equalities).
* When **definitional equality** is wanted, use explicit
  `h : CanXP ...` or `h : CanXP₂ ...` and use `h.strict`, `h.strictXP`.
  `h.eq` relates the versions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AG

variable {T : LexChart} {A : AC} [A.Tensor]

section Nary

variable {ι : Type} [Finite ι] {S : ι → LexChart}

/-- External product structure. -/
structure XP (p : ∀ i, AG.Hom T.X (S i).X)
    (F : ∀ i, BLex (S i) A) (G : BLex T A) where
  over : LexMod.XP p (fun i => (F i).over) G.over
  gen : LexMod.XP p (fun i => (F i).gen) G.gen
  comm : LexMod.XP.Rel (fun i => (F i).link) G.link over gen

namespace XP

variable {p : ∀ i, AG.Hom T.X (S i).X} {F F' : ∀ i, BLex (S i) A} {G G' : BLex T A}

def iso (x : XP p F G) (U : ∀ i, (S i).Obj) :
    G.on (VB.prodTensor fun i => (U i).vb.pull (p i)) ≅ᵦ
      AC.Bundle.tensor fun i => (F i).obj (U i) :=
  ⟨x.over.iso U, x.gen.iso U, x.comm U⟩

@[simp] theorem iso_obj (x : XP p F G) (U) : (x.iso U).obj = x.over.iso U := rfl
@[simp] theorem iso_fiber (x : XP p F G) (U) : (x.iso U).fiber = x.gen.iso U := rfl

@[ext] theorem ext {x y : XP p F G} (h : x.over = y.over) : x = y := by
  have : x.gen = y.gen := x.comm.unique (h.symm ▸ y.comm)
  cases x; cases y; cases h; cases this; rfl

theorem ext_iso {x y : XP p F G} (h : ∀ U, x.iso U = y.iso U) : x = y :=
  ext (LexMod.XP.ext fun U => congrArg AC.Bundle.Iso.obj (h U))

theorem ext_gen {x y : XP p F G} (h : x.gen = y.gen) : x = y :=
  ext_iso fun U => AC.Bundle.Iso.ext_fiber (congrArg (·.iso U) h)

/-- Lift an external product structure on the `over` side. -/
def ofOver (F : ∀ i, BLex (S i) A) (G : BLex T A)
    (x : LexMod.XP p (fun i => (F i).over) G.over) : XP p F G :=
  ⟨x, x.pushAlong _ _, x.rel_pushAlong _ _⟩

@[simp] theorem ofOver_over (x : LexMod.XP p (fun i => (F i).over) G.over) :
    (ofOver F G x).over = x := rfl

variable (x : XP p F G) (y : XP p F' G') (f : ∀ i, (F i).Hom (F' i))

abbrev IsMap (g : G.Hom G') : Prop :=
  x.over.IsMap y.over (fun i => (f i).over) g.over

/-- Induced map, intended behavior in suitable geometry. -/
def map : G.Hom G' :=
  G.ofHom G' (x.over.map y.over fun i => (f i).over)

@[simp] theorem map_over :
    (x.map y f).over = x.over.map y.over fun i => (f i).over := rfl

theorem isMap_map_of_exists (h : ∃ g, x.IsMap y f g) :
    x.IsMap y f (x.map y f) :=
  x.over.isMap_map_of_exists _ _ (h.imp' Hom.over fun _ h => h)

variable {x y f}

theorem IsMap.over {g : G.Hom G'} (h : x.IsMap y f g) :
    x.over.IsMap y.over (fun i => (f i).over) g.over := h

end XP

variable (T) {K : Type} [CommRing K] [Over K T.X]

/-- Availability of linear external products with compatible
canonical choices. -/
structure CanXP (k : A.KLin K) (p : ∀ i, AG.Hom T.X (S i).X)
    (F : ∀ i, BLex (S i) A) : Prop where
  over : LexMod.CanXP T k.C p (fun i => (F i).over)
  gen : LexMod.CanXP T k.G p (fun i => (F i).gen)
  free : ∀ U, TF ((LexMod.externals T k.C p (fun i => (F i).over)).obj U)
  link : ∃ m, LexMod.XP.Rel (fun i => (F i).link) m over.xp gen.xp

namespace CanXP

variable {T} {k : A.KLin K} {p : ∀ i, AG.Hom T.X (S i).X} {F : ∀ i, BLex (S i) A}
  (h : CanXP T k p F)

/-- A fixed external product, canonical objects on both projections. -/
@[implicit_reducible] def strict : BLex T A :=
  ⟨_, _, h.link.choose, h.free⟩

@[acproj] theorem strict_over :
    h.strict.over = LexMod.externals T k.C p fun i => (F i).over := rfl
@[acproj] theorem strict_gen :
    h.strict.gen = LexMod.externals T k.G p fun i => (F i).gen := rfl

theorem isLinear_strict : h.strict.IsLinear k := h.over.isLinear

/-- Fixed XP structure, canonical on both projections. -/
def strictXP : XP p F h.strict :=
  ⟨h.over.xp, h.gen.xp, h.link.choose_spec⟩

@[simp] theorem strictXP_over : h.strictXP.over = h.over.xp := rfl
@[simp] theorem strictXP_gen : h.strictXP.gen = h.gen.xp := rfl

end CanXP

open Classical in
/-- A fixed external product. -/
def externals (k : A.KLin K) (p : ∀ i, AG.Hom T.X (S i).X)
    (F : ∀ i, BLex (S i) A) : BLex T A :=
  if h : CanXP T k p F then h.strict else 0

namespace CanXP

variable {T} {k : A.KLin K} {p : ∀ i, AG.Hom T.X (S i).X} {F : ∀ i, BLex (S i) A}
  (h : CanXP T k p F)

theorem eq : externals T k p F = h.strict := dite_eq_left h

include h

theorem over_eq : (externals T k p F).over = LexMod.externals T k.C p fun i => (F i).over :=
  congrArg BLex.over h.eq
theorem gen_eq : (externals T k p F).gen = LexMod.externals T k.G p fun i => (F i).gen :=
  congrArg BLex.gen h.eq

theorem isLinear : (externals T k p F).IsLinear k := h.eq.symm ▸ h.isLinear_strict

def xp : XP p F (externals T k p F) :=
  h.eq.symm ▸ h.strictXP

theorem xp_eq : h.xp = h.eq.symm ▸ h.strictXP := rfl

end CanXP

end Nary

section Binary

variable {S₁ S₂ : LexChart}

/-- Binary external product structure. -/
structure XP₂ (p : AG.Hom T.X S₁.X) (q : AG.Hom T.X S₂.X)
    (F : BLex S₁ A) (G : BLex S₂ A) (H : BLex T A) where
  over : LexMod.XP₂ p q F.over G.over H.over
  gen : LexMod.XP₂ p q F.gen G.gen H.gen
  comm : LexMod.XP₂.Rel F.link G.link H.link over gen

namespace XP₂

variable {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {F F' : BLex S₁ A} {G G' : BLex S₂ A} {H H' : BLex T A}

def iso (x : XP₂ p q F G H) (U : S₁.Obj) (V : S₂.Obj) :
    H.on ((U.vb.pull p).tensor (V.vb.pull q)) ≅ᵦ F.obj U ⊗ᵦ G.obj V :=
  ⟨x.over.iso U V, x.gen.iso U V, x.comm U V⟩

@[simp] theorem iso_obj (x : XP₂ p q F G H) (U V) :
    (x.iso U V).obj = x.over.iso U V := rfl
@[simp] theorem iso_fiber (x : XP₂ p q F G H) (U V) :
    (x.iso U V).fiber = x.gen.iso U V := rfl

@[ext] theorem ext {x y : XP₂ p q F G H} (h : x.over = y.over) : x = y := by
  have : x.gen = y.gen := x.comm.unique (h.symm ▸ y.comm)
  cases x; cases y; cases h; cases this; rfl

theorem ext_iso {x y : XP₂ p q F G H} (h : ∀ U V, x.iso U V = y.iso U V) : x = y :=
  ext (LexMod.XP₂.ext fun U V => congrArg AC.Bundle.Iso.obj (h U V))

theorem ext_gen {x y : XP₂ p q F G H} (h : x.gen = y.gen) : x = y :=
  ext_iso fun U V => AC.Bundle.Iso.ext_fiber (congrArg (·.iso U V) h)

/-- Lift an external product structure on the `over` side. -/
def ofOver (F : BLex S₁ A) (G : BLex S₂ A) (H : BLex T A)
    (x : LexMod.XP₂ p q F.over G.over H.over) : XP₂ p q F G H :=
  ⟨x, x.pushAlong _ _ _, x.rel_pushAlong _ _ _⟩

@[simp] theorem ofOver_over (x : LexMod.XP₂ p q F.over G.over H.over) :
    (ofOver F G H x).over = x := rfl

variable (x : XP₂ p q F G H) (y : XP₂ p q F' G' H') (f : F.Hom F') (g : G.Hom G')

abbrev IsMap (h : H.Hom H') : Prop :=
  x.over.IsMap y.over f.over g.over h.over

def map : H.Hom H' :=
  H.ofHom H' (x.over.map y.over f.over g.over)

@[simp] theorem map_over :
    (x.map y f g).over = x.over.map y.over f.over g.over := rfl

theorem isMap_map_of_exists (h : ∃ z, x.IsMap y f g z) :
    x.IsMap y f g (x.map y f g) :=
  x.over.isMap_map_of_exists _ _ _ (h.imp' Hom.over fun _ h => h)

variable {x y f g}

theorem IsMap.over {z : H.Hom H'} (h : x.IsMap y f g z) :
    x.over.IsMap y.over f.over g.over z.over := h

end XP₂

variable (T)

/-- Availability of external products with compatible canonical choices. -/
structure CanXP₂ (p : AG.Hom T.X S₁.X) (q : AG.Hom T.X S₂.X)
    (F : BLex S₁ A) (G : BLex S₂ A) : Prop where
  over : LexMod.CanXP₂ T p q F.over G.over
  gen : LexMod.CanXP₂ T p q F.gen G.gen
  free : ∀ U, TF ((F.over.external T p q G.over).obj U)
  link : ∃ m, LexMod.XP₂.Rel F.link G.link m over.xp gen.xp

namespace CanXP₂

variable {T} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X} {F : BLex S₁ A} {G : BLex S₂ A}
  (h : CanXP₂ T p q F G)

@[implicit_reducible] def strict : BLex T A :=
  ⟨_, _, h.link.choose, h.free⟩

@[acproj] theorem strict_over : h.strict.over = F.over.external T p q G.over := rfl
@[acproj] theorem strict_gen : h.strict.gen = F.gen.external T p q G.gen := rfl

def strictXP : XP₂ p q F G h.strict :=
  ⟨h.over.xp, h.gen.xp, h.link.choose_spec⟩

@[simp] theorem strictXP_over : h.strictXP.over = h.over.xp := rfl
@[simp] theorem strictXP_gen : h.strictXP.gen = h.gen.xp := rfl

end CanXP₂

open Classical in
/-- A fixed external product. -/
def external (p : AG.Hom T.X S₁.X) (q : AG.Hom T.X S₂.X)
    (F : BLex S₁ A) (G : BLex S₂ A) : BLex T A :=
  if h : CanXP₂ T p q F G then h.strict else 0

namespace CanXP₂

variable {T} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X} {F : BLex S₁ A} {G : BLex S₂ A}
  (h : CanXP₂ T p q F G)

theorem eq : F.external T p q G = h.strict := dite_eq_left h

include h

theorem over_eq : (F.external T p q G).over = F.over.external T p q G.over :=
  congrArg BLex.over h.eq
theorem gen_eq : (F.external T p q G).gen = F.gen.external T p q G.gen :=
  congrArg BLex.gen h.eq

def xp : XP₂ p q F G (F.external T p q G) :=
  h.eq.symm ▸ h.strictXP

theorem xp_eq : h.xp = h.eq.symm ▸ h.strictXP := rfl

end CanXP₂

abbrev Balanced (K : Type) [CommRing K] [Over K S₁.X] [Over K S₂.X]
    (F : BLex S₁ A) (G : BLex S₂ A) : Prop :=
  LexMod.Balanced K F.over G.over

end Binary
end OAI.NumberTheory.BSD.BLex
