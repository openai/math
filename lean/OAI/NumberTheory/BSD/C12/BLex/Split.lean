module

public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.SplitAction

/-!
# Bundle-valued external products on split widths
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open AC AG
open RankCircuits.EC (Geo)

variable {E : Geo} {A : AC}

section Nary

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F F' : ∀ i, BLex (widthChart E (s i)) A}
variable {G G' : BLex (widthChart E t) A}

section

variable (D : ι → Set Width)
variable (f : ∀ (U : ι → Width) (_ : ∀ i, (U i) ∈ (D i)),
  G.eval (∑ i, U i) ⟶ᵦ G'.eval (∑ i, U i))

/-- Naturality on split widths. -/
def SplitNatural : Prop :=
  ∀ (U : ι → Width) (hU : ∀ i, (U i) ∈ (D i))
    (V : ι → Width) (hV : ∀ i, (V i) ∈ (D i))
    (a : ι → MarkVal) (_ : ∀ i, (a i) ∈ marks E ((V i) - (U i))),
    f V hV ∘ᵦ G.act _ _ (∏ i, a i) =
      G'.act _ _ (∏ i, a i) ∘ᵦ f U hU

/-- Total extension operation. -/
def extendSplit : G.Hom G' :=
  G.ofHom G' (LexMod.extendSplit D fun U hU => (f U hU).obj)

@[simp] theorem extendSplit_over :
    (extendSplit D f).over =
      LexMod.extendSplit D fun U hU => (f U hU).obj := rfl

theorem extendSplit_spec
    (h : ∃ g : G.Hom G', ∀ U hU, g.eval (∑ i, U i) = f U hU)
    (U) (hU) :
    (extendSplit D f).eval (∑ i, U i) = f U hU := by
  obtain ⟨g, hg⟩ := h
  exact Bundle.Hom.ext (LexMod.extendSplit_spec D (fun U hU => (f U hU).obj)
    ⟨g.over, fun U hU => congrArg Bundle.Hom.obj (hg U hU)⟩ ..)

variable {D f}

theorem SplitNatural.over (h : SplitNatural D f) :
    LexMod.SplitNatural D fun U hU => (f U hU).obj :=
  fun U hU V hV a ha =>
    congrArg Bundle.Hom.obj (h U hU V hV a ha)

theorem SplitNatural.of_over
    (h : LexMod.SplitNatural D fun U hU => (f U hU).obj) :
    SplitNatural D f :=
  fun U hU V hV a ha =>
    Bundle.Hom.ext (h U hU V hV a ha)

theorem SplitNatural.gen (h : SplitNatural D f) :
    LexMod.SplitNatural D fun U hU => (f U hU).fiber :=
  fun U hU V hV a ha =>
    congrArg Bundle.Hom.fiber (h U hU V hV a ha)

theorem SplitNatural.of_gen
    (h : LexMod.SplitNatural D fun U hU => (f U hU).fiber) :
    SplitNatural D f :=
  fun U hU V hV a ha =>
    Bundle.Hom.ext_fiber (h U hU V hV a ha)

end

variable [A.Tensor]
variable {D : ι → Set Width}

/-- External product data on split widths. -/
structure OnGrid (D : ι → Set Width)
    (F : ∀ i, BLex (widthChart E (s i)) A)
    (G : BLex (widthChart E t) A) where
  iso (U : ι → Width) (hU : ∀ i, (U i) ∈ (D i)) :
    G.eval (∑ i, U i) ≅ᵦ Bundle.tensor fun i => (F i).eval (U i)
  naturality (U : ι → Width) (hU : ∀ i, (U i) ∈ (D i))
      (V : ι → Width) (hV : ∀ i, (V i) ∈ (D i))
      (a : ι → MarkVal) (ha : ∀ i, (a i) ∈ marks E ((V i) - (U i))) :
    (iso V hV).hom ∘ᵦ G.act _ _ (∏ i, a i) =
      (Bundle.Hom.tensor fun i => (F i).act (U i) (V i) (a i)) ∘ᵦ (iso U hU).hom

namespace OnGrid

variable (x : OnGrid D F G)

@[ext] theorem ext {x y : OnGrid D F G}
    (h : ∀ U hU, x.iso U hU = y.iso U hU) : x = y := by
  have e : x.iso = y.iso := by funext U hU; exact h U hU
  cases x; cases y; cases e; rfl

def «over» : LexMod.OnGrid D (fun i => (F i).over) G.over where
  iso U hU := (x.iso U hU).obj
  naturality U hU V hV a ha :=
    congrArg Bundle.Hom.obj (x.naturality U hU V hV a ha)

@[simp] theorem iso_obj (U) (hU) :
    (x.iso U hU).obj = x.over.iso U hU := rfl

theorem ext_over {x y : OnGrid D F G} (h : x.over = y.over) : x = y :=
  ext fun U hU => Bundle.Iso.ext (congrArg (·.iso U hU) h)

def gen : LexMod.OnGrid D (fun i => (F i).gen) G.gen where
  iso U hU := (x.iso U hU).fiber
  naturality U hU V hV a ha :=
    congrArg Bundle.Hom.fiber (x.naturality U hU V hV a ha)

@[simp] theorem iso_fiber (U) (hU) :
    (x.iso U hU).fiber = x.gen.iso U hU := rfl

theorem ext_gen {x y : OnGrid D F G} (h : x.gen = y.gen) : x = y :=
  ext fun U hU => Bundle.Iso.ext_fiber (congrArg (·.iso U hU) h)

end OnGrid

variable [stage.GradeAPI]

namespace XP
variable (x : IsBox F G) (h : FParts s t)

section
variable (W : ι → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)

/-- Comparison on split widths. -/
def splitTo : G.eval V ≅ᵦ Bundle.tensor fun i => (F i).eval (W i) :=
  x.via (fun i => .ofTag (W i)) (.ofTag V) (LexMod.XP.splitFrame E h W V hW hv).iso

@[simp] theorem splitTo_obj : (x.splitTo h W V hW hv).obj = x.over.splitTo h W V hW hv := rfl
@[simp] theorem splitTo_fiber : (x.splitTo h W V hW hv).fiber = x.gen.splitTo h W V hW hv := rfl

/-- Comparison on split widths. -/
def split : G.eval (∑ i, W i) ≅ᵦ Bundle.tensor fun i => (F i).eval (W i) :=
  x.splitTo h W _ hW rfl

@[simp] theorem split_obj : (x.split h W hW).obj = x.over.split h W hW := rfl
@[simp] theorem split_fiber : (x.split h W hW).fiber = x.gen.split h W hW := rfl

theorem splitTo_sum :
    x.splitTo h W _ hW rfl = x.split h W hW := rfl

theorem splitTo_eq_via
    (e : (tagLine E t V).vb ≃ᵥ
      VB.prodTensor fun i => (tagLine E (s i) (W i)).vb.pull (LexMod.boxProj E t (s i)))
    (he : e.IsPerm) :
    x.splitTo h W V hW hv = x.via (fun i => .ofTag (W i)) (.ofTag V) e :=
  Bundle.Iso.ext (x.over.splitTo_eq_via h W V hW hv e he)

variable {x} {y : IsBox F' G'} {f : ∀ i, (F i).Hom (F' i)} {g : G.Hom G'}

theorem IsMap.splitTo (hg : x.IsMap y f g) :
    (y.splitTo h W V hW hv).hom ∘ᵦ g.eval V =
      (Bundle.Hom.tensor fun i => (f i).eval (W i)) ∘ᵦ (x.splitTo h W V hW hv).hom :=
  hg.via ..

theorem IsMap.split (hg : x.IsMap y f g) :
    (y.split h W hW).hom ∘ᵦ g.eval _ =
      (Bundle.Hom.tensor fun i => (f i).eval (W i)) ∘ᵦ (x.split h W hW).hom :=
  hg.splitTo ..

end

section
variable [EncodeAPI]

theorem splitTo_naturality
    (U : ι → Width) (B : Width) (hU : ∀ i, GoodWidthIn (s i) (U i)) (hu : B = ∑ i, U i)
    (V : ι → Width) (B' : Width) (hV : ∀ i, GoodWidthIn (s i) (V i)) (hv : B' = ∑ i, V i)
    (a : ι → MarkVal) (ha : ∀ i, (a i) ∈ marks E ((V i) - (U i))) :
    (x.splitTo h V B' hV hv).hom ∘ᵦ G.act _ _ (∏ i, a i) =
      (Bundle.Hom.tensor fun i => (F i).act (U i) (V i) (a i)) ∘ᵦ (x.splitTo h U B hU hu).hom :=
  Bundle.Hom.ext (x.over.splitTo_naturality h U B hU hu V B' hV hv a ha)

theorem split_naturality
    (U : ι → Width) (hU : ∀ i, GoodWidthIn (s i) (U i))
    (V : ι → Width) (hV : ∀ i, GoodWidthIn (s i) (V i))
    (a : ι → MarkVal) (ha : ∀ i, (a i) ∈ marks E ((V i) - (U i))) :
    (x.split h V hV).hom ∘ᵦ G.act _ _ (∏ i, a i) =
      (Bundle.Hom.tensor fun i => (F i).act (U i) (V i) (a i)) ∘ᵦ (x.split h U hU).hom :=
  x.splitTo_naturality h U _ hU rfl V _ hV rfl a ha

section
variable (hD : ∀ i, ∀ ⦃w⦄, w ∈ (D i) → GoodWidthIn (s i) w)

def onValid : OnGrid D F G :=
  ⟨fun U hU => x.split h U (fun i => (hD i) (hU i)),
    fun U hU V hV => x.split_naturality h U (fun i => (hD i) (hU i)) V (fun i => (hD i) (hV i))⟩

@[simp] theorem onValid_over : (x.onValid h hD).over = x.over.onValid h hD := rfl
@[simp] theorem onValid_gen : (x.onValid h hD).gen = x.gen.onValid h hD := rfl

theorem onValid_iso (U) (hU) :
    (x.onValid h hD).iso U hU = x.split h U (fun i => (hD i) (hU i)) := rfl

end

variable (hD : ∀ i, IsGrid (s i) (D i))

def onGrid : OnGrid D F G :=
  x.onValid h (fun i => (hD i).valid)

@[simp] theorem onGrid_over : (x.onGrid h hD).over = x.over.onGrid h hD := rfl
@[simp] theorem onGrid_gen : (x.onGrid h hD).gen = x.gen.onGrid h hD := rfl

theorem onGrid_iso (U) (hU) :
    (x.onGrid h hD).iso U hU = x.split h U (fun i => (hD i).valid (hU i)) := rfl

end

variable [LexMod.XPUpgradeAPI]
variable {J : ι → Type}
variable (W : ∀ i, (J i) → Width)
  (hW : ∀ i, ∀ j, GoodWidthIn (s i) ((W i) j))
  (cg : ∀ i, LexMod.Cogen (fun j => widthTag E (s i) ((W i) j)))
include cg

theorem ext_of_split {x y : IsBox F G}
    (eq : ∀ (j : ∀ i, (J i)),
      x.split h (fun i => (W i) (j i)) (fun i => (hW i) (j i)) =
      y.split h (fun i => (W i) (j i)) (fun i => (hW i) (j i))) :
    x = y :=
  ext (LexMod.XP.ext_of_split h W hW cg
    fun j => congrArg Bundle.Iso.obj (eq j))

theorem isMap_of_split {x : IsBox F G} {y : IsBox F' G'}
    {f : ∀ i, (F i).Hom (F' i)} {g : G.Hom G'}
    (eq : ∀ (j : ∀ i, (J i)),
      (y.split h (fun i => (W i) (j i)) (fun i => (hW i) (j i))).hom ∘ᵦ g.eval _ =
        (Bundle.Hom.tensor fun i => (f i).eval ((W i) (j i))) ∘ᵦ
          (x.split h (fun i => (W i) (j i)) (fun i => (hW i) (j i))).hom) :
    x.IsMap y f g :=
  LexMod.XP.isMap_of_split h W hW cg
    fun j => congrArg Bundle.Hom.obj (eq j)

theorem splitUpgrade [EncodeAPI]
    (B : ∀ (_ : ∀ i, (J i)), Width)
    (hb : ∀ j, B j = ∑ i, (W i) (j i))
    (e : ∀ (j : ∀ i, (J i)), G.eval (B j) ≅ᵦ Bundle.tensor fun i => (F i).eval ((W i) (j i)))
    (nat : ∀ (j : ∀ i, (J i)) (k : ∀ i, (J i))
      (a : ι → MarkVal) (_ : ∀ i, (a i) ∈ marks E ((W i) (k i) - (W i) (j i))),
      (e k).hom ∘ᵦ G.act _ _ (∏ i, a i) =
        (Bundle.Hom.tensor fun i => (F i).act ((W i) (j i)) ((W i) (k i)) (a i)) ∘ᵦ (e j).hom) :
    ∃ x : IsBox F G, ∀ j,
      x.splitTo h (fun i => (W i) (j i)) (B j) (fun i => (hW i) (j i)) (hb j) = e j := by
  obtain ⟨x, hx⟩ := LexMod.XP.splitUpgrade
    (F := fun i => (F i).over) (G := G.over)
    h W hW cg
    (fun i => fun X => ((F i).obj X).flat) B hb (fun j => (e j).obj)
    (fun j k a ha => congrArg Bundle.Hom.obj (nat j k a ha))
  exact ⟨ofOver F G x, fun j => Bundle.Iso.ext (hx j)⟩

end XP

end Nary

section Binary

variable {s₁ s₂ : Scope} {t : Scope}
variable {F₁ F₁' : BLex (widthChart E s₁) A} {F₂ F₂' : BLex (widthChart E s₂) A}
variable {G G' : BLex (widthChart E t) A}

section

variable (D₁ : Set Width) (D₂ : Set Width)
variable (f : ∀ (U₁ : Width) (U₂ : Width) (_ : U₁ ∈ D₁) (_ : U₂ ∈ D₂),
  G.eval (U₁ + U₂) ⟶ᵦ G'.eval (U₁ + U₂))

/-- Naturality on split widths. -/
def SplitNatural₂ : Prop :=
  ∀ (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂)
    (V₁ : Width) (V₂ : Width) (hV₁ : V₁ ∈ D₁) (hV₂ : V₂ ∈ D₂)
    (a₁ : MarkVal) (a₂ : MarkVal) (_ : a₁ ∈ marks E (V₁ - U₁)) (_ : a₂ ∈ marks E (V₂ - U₂)),
    f V₁ V₂ hV₁ hV₂ ∘ᵦ G.act _ _ (a₁ * a₂) =
      G'.act _ _ (a₁ * a₂) ∘ᵦ f U₁ U₂ hU₁ hU₂

/-- Total extension operation. -/
def extendSplit₂ : G.Hom G' :=
  G.ofHom G' (LexMod.extendSplit₂ D₁ D₂ fun U₁ U₂ hU₁ hU₂ => (f U₁ U₂ hU₁ hU₂).obj)

@[simp] theorem extendSplit₂_over :
    (extendSplit₂ D₁ D₂ f).over =
      LexMod.extendSplit₂ D₁ D₂ fun U₁ U₂ hU₁ hU₂ => (f U₁ U₂ hU₁ hU₂).obj := rfl

theorem extendSplit₂_spec
    (h : ∃ g : G.Hom G', ∀ U₁ U₂ hU₁ hU₂, g.eval (U₁ + U₂) = f U₁ U₂ hU₁ hU₂)
    (U₁) (U₂) (hU₁) (hU₂) :
    (extendSplit₂ D₁ D₂ f).eval (U₁ + U₂) = f U₁ U₂ hU₁ hU₂ := by
  obtain ⟨g, hg⟩ := h
  exact Bundle.Hom.ext (LexMod.extendSplit₂_spec D₁ D₂ (fun U₁ U₂ hU₁ hU₂ => (f U₁ U₂ hU₁ hU₂).obj)
    ⟨g.over, fun U₁ U₂ hU₁ hU₂ => congrArg Bundle.Hom.obj (hg U₁ U₂ hU₁ hU₂)⟩ ..)

variable {D₁ D₂ f}

theorem SplitNatural₂.over (h : SplitNatural₂ D₁ D₂ f) :
    LexMod.SplitNatural₂ D₁ D₂ fun U₁ U₂ hU₁ hU₂ => (f U₁ U₂ hU₁ hU₂).obj :=
  fun U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂ =>
    congrArg Bundle.Hom.obj (h U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂)

theorem SplitNatural₂.of_over
    (h : LexMod.SplitNatural₂ D₁ D₂ fun U₁ U₂ hU₁ hU₂ => (f U₁ U₂ hU₁ hU₂).obj) :
    SplitNatural₂ D₁ D₂ f :=
  fun U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂ =>
    Bundle.Hom.ext (h U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂)

theorem SplitNatural₂.gen (h : SplitNatural₂ D₁ D₂ f) :
    LexMod.SplitNatural₂ D₁ D₂ fun U₁ U₂ hU₁ hU₂ => (f U₁ U₂ hU₁ hU₂).fiber :=
  fun U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂ =>
    congrArg Bundle.Hom.fiber (h U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂)

theorem SplitNatural₂.of_gen
    (h : LexMod.SplitNatural₂ D₁ D₂ fun U₁ U₂ hU₁ hU₂ => (f U₁ U₂ hU₁ hU₂).fiber) :
    SplitNatural₂ D₁ D₂ f :=
  fun U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂ =>
    Bundle.Hom.ext_fiber (h U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂)

end

variable [A.Tensor]
variable {D₁ : Set Width} {D₂ : Set Width}

/-- External product data on split widths. -/
structure OnGrid₂ (D₁ : Set Width) (D₂ : Set Width)
    (F₁ : BLex (widthChart E s₁) A) (F₂ : BLex (widthChart E s₂) A)
    (G : BLex (widthChart E t) A) where
  iso (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂) :
    G.eval (U₁ + U₂) ≅ᵦ F₁.eval U₁ ⊗ᵦ F₂.eval U₂
  naturality (U₁ : Width) (U₂ : Width) (hU₁ : U₁ ∈ D₁) (hU₂ : U₂ ∈ D₂)
      (V₁ : Width) (V₂ : Width) (hV₁ : V₁ ∈ D₁) (hV₂ : V₂ ∈ D₂)
      (a₁ : MarkVal) (a₂ : MarkVal) (ha₁ : a₁ ∈ marks E (V₁ - U₁)) (ha₂ : a₂ ∈ marks E (V₂ - U₂)) :
    (iso V₁ V₂ hV₁ hV₂).hom ∘ᵦ G.act _ _ (a₁ * a₂) =
      (F₁.act U₁ V₁ a₁ ⊗ₕᵦ F₂.act U₂ V₂ a₂) ∘ᵦ (iso U₁ U₂ hU₁ hU₂).hom

namespace OnGrid₂

variable (x : OnGrid₂ D₁ D₂ F₁ F₂ G)

@[ext] theorem ext {x y : OnGrid₂ D₁ D₂ F₁ F₂ G}
    (h : ∀ U₁ U₂ hU₁ hU₂, x.iso U₁ U₂ hU₁ hU₂ = y.iso U₁ U₂ hU₁ hU₂) : x = y := by
  have e : x.iso = y.iso := by funext U₁ U₂ hU₁ hU₂; exact h U₁ U₂ hU₁ hU₂
  cases x; cases y; cases e; rfl

def «over» : LexMod.OnGrid₂ D₁ D₂ F₁.over F₂.over G.over where
  iso U₁ U₂ hU₁ hU₂ := (x.iso U₁ U₂ hU₁ hU₂).obj
  naturality U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂ :=
    congrArg Bundle.Hom.obj (x.naturality U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂)

@[simp] theorem iso_obj (U₁) (U₂) (hU₁) (hU₂) :
    (x.iso U₁ U₂ hU₁ hU₂).obj = x.over.iso U₁ U₂ hU₁ hU₂ := rfl

theorem ext_over {x y : OnGrid₂ D₁ D₂ F₁ F₂ G} (h : x.over = y.over) : x = y :=
  ext fun U₁ U₂ hU₁ hU₂ => Bundle.Iso.ext (congrArg (·.iso U₁ U₂ hU₁ hU₂) h)

def gen : LexMod.OnGrid₂ D₁ D₂ F₁.gen F₂.gen G.gen where
  iso U₁ U₂ hU₁ hU₂ := (x.iso U₁ U₂ hU₁ hU₂).fiber
  naturality U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂ :=
    congrArg Bundle.Hom.fiber (x.naturality U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ a₁ a₂ ha₁ ha₂)

@[simp] theorem iso_fiber (U₁) (U₂) (hU₁) (hU₂) :
    (x.iso U₁ U₂ hU₁ hU₂).fiber = x.gen.iso U₁ U₂ hU₁ hU₂ := rfl

theorem ext_gen {x y : OnGrid₂ D₁ D₂ F₁ F₂ G} (h : x.gen = y.gen) : x = y :=
  ext fun U₁ U₂ hU₁ hU₂ => Bundle.Iso.ext_fiber (congrArg (·.iso U₁ U₂ hU₁ hU₂) h)

end OnGrid₂

variable [stage.GradeAPI]

namespace XP₂
variable (x : IsBox₂ F₁ F₂ G) (h : FParts₂ s₁ s₂ t)

section
variable (W₁ : Width) (W₂ : Width) (V : Width)
  (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂)

/-- Comparison on split widths. -/
def splitTo : G.eval V ≅ᵦ F₁.eval W₁ ⊗ᵦ F₂.eval W₂ :=
  x.via (.ofTag W₁) (.ofTag W₂) (.ofTag V) (LexMod.XP₂.splitFrame E h W₁ W₂ V hW₁ hW₂ hv).iso

@[simp] theorem splitTo_obj :
    (x.splitTo h W₁ W₂ V hW₁ hW₂ hv).obj = x.over.splitTo h W₁ W₂ V hW₁ hW₂ hv := rfl
@[simp] theorem splitTo_fiber :
    (x.splitTo h W₁ W₂ V hW₁ hW₂ hv).fiber = x.gen.splitTo h W₁ W₂ V hW₁ hW₂ hv := rfl

/-- Comparison on split widths. -/
def split : G.eval (W₁ + W₂) ≅ᵦ F₁.eval W₁ ⊗ᵦ F₂.eval W₂ :=
  x.splitTo h W₁ W₂ _ hW₁ hW₂ rfl

@[simp] theorem split_obj : (x.split h W₁ W₂ hW₁ hW₂).obj = x.over.split h W₁ W₂ hW₁ hW₂ := rfl
@[simp] theorem split_fiber : (x.split h W₁ W₂ hW₁ hW₂).fiber = x.gen.split h W₁ W₂ hW₁ hW₂ := rfl

theorem splitTo_add :
    x.splitTo h W₁ W₂ _ hW₁ hW₂ rfl = x.split h W₁ W₂ hW₁ hW₂ := rfl

theorem splitTo_eq_via
    (e : (tagLine E t V).vb ≃ᵥ
      ((tagLine E s₁ W₁).vb.pull (LexMod.boxProj E t s₁)).tensor ((tagLine E s₂ W₂).vb.pull (LexMod.boxProj E t s₂)))
    (he : e.IsPerm) :
    x.splitTo h W₁ W₂ V hW₁ hW₂ hv = x.via (.ofTag W₁) (.ofTag W₂) (.ofTag V) e :=
  Bundle.Iso.ext (x.over.splitTo_eq_via h W₁ W₂ V hW₁ hW₂ hv e he)

variable {x} {y : IsBox₂ F₁' F₂' G'} {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g : G.Hom G'}

theorem IsMap.splitTo (hg : x.IsMap y f₁ f₂ g) :
    (y.splitTo h W₁ W₂ V hW₁ hW₂ hv).hom ∘ᵦ g.eval V =
      (f₁.eval W₁ ⊗ₕᵦ f₂.eval W₂) ∘ᵦ (x.splitTo h W₁ W₂ V hW₁ hW₂ hv).hom :=
  hg.via ..

theorem IsMap.split (hg : x.IsMap y f₁ f₂ g) :
    (y.split h W₁ W₂ hW₁ hW₂).hom ∘ᵦ g.eval _ =
      (f₁.eval W₁ ⊗ₕᵦ f₂.eval W₂) ∘ᵦ (x.split h W₁ W₂ hW₁ hW₂).hom :=
  hg.splitTo ..

end

section
variable [EncodeAPI]

theorem splitTo_naturality
    (U₁ : Width) (U₂ : Width) (B : Width) (hU₁ : GoodWidthIn s₁ U₁) (hU₂ : GoodWidthIn s₂ U₂) (hu : B = U₁ + U₂)
    (V₁ : Width) (V₂ : Width) (B' : Width) (hV₁ : GoodWidthIn s₁ V₁) (hV₂ : GoodWidthIn s₂ V₂) (hv : B' = V₁ + V₂)
    (a₁ : MarkVal) (a₂ : MarkVal) (ha₁ : a₁ ∈ marks E (V₁ - U₁)) (ha₂ : a₂ ∈ marks E (V₂ - U₂)) :
    (x.splitTo h V₁ V₂ B' hV₁ hV₂ hv).hom ∘ᵦ G.act _ _ (a₁ * a₂) =
      (F₁.act U₁ V₁ a₁ ⊗ₕᵦ F₂.act U₂ V₂ a₂) ∘ᵦ (x.splitTo h U₁ U₂ B hU₁ hU₂ hu).hom :=
  Bundle.Hom.ext (x.over.splitTo_naturality h U₁ U₂ B hU₁ hU₂ hu V₁ V₂ B' hV₁ hV₂ hv a₁ a₂ ha₁ ha₂)

theorem split_naturality
    (U₁ : Width) (U₂ : Width) (hU₁ : GoodWidthIn s₁ U₁) (hU₂ : GoodWidthIn s₂ U₂)
    (V₁ : Width) (V₂ : Width) (hV₁ : GoodWidthIn s₁ V₁) (hV₂ : GoodWidthIn s₂ V₂)
    (a₁ : MarkVal) (a₂ : MarkVal) (ha₁ : a₁ ∈ marks E (V₁ - U₁)) (ha₂ : a₂ ∈ marks E (V₂ - U₂)) :
    (x.split h V₁ V₂ hV₁ hV₂).hom ∘ᵦ G.act _ _ (a₁ * a₂) =
      (F₁.act U₁ V₁ a₁ ⊗ₕᵦ F₂.act U₂ V₂ a₂) ∘ᵦ (x.split h U₁ U₂ hU₁ hU₂).hom :=
  x.splitTo_naturality h U₁ U₂ _ hU₁ hU₂ rfl V₁ V₂ _ hV₁ hV₂ rfl a₁ a₂ ha₁ ha₂

section
variable (hD₁ : ∀ ⦃w⦄, w ∈ D₁ → GoodWidthIn s₁ w) (hD₂ : ∀ ⦃w⦄, w ∈ D₂ → GoodWidthIn s₂ w)

def onValid : OnGrid₂ D₁ D₂ F₁ F₂ G :=
  ⟨fun U₁ U₂ hU₁ hU₂ => x.split h U₁ U₂ (hD₁ hU₁) (hD₂ hU₂),
    fun U₁ U₂ hU₁ hU₂ V₁ V₂ hV₁ hV₂ => x.split_naturality h U₁ U₂ (hD₁ hU₁) (hD₂ hU₂) V₁ V₂ (hD₁ hV₁) (hD₂ hV₂)⟩

@[simp] theorem onValid_over : (x.onValid h hD₁ hD₂).over = x.over.onValid h hD₁ hD₂ := rfl
@[simp] theorem onValid_gen : (x.onValid h hD₁ hD₂).gen = x.gen.onValid h hD₁ hD₂ := rfl

theorem onValid_iso (U₁) (U₂) (hU₁) (hU₂) :
    (x.onValid h hD₁ hD₂).iso U₁ U₂ hU₁ hU₂ = x.split h U₁ U₂ (hD₁ hU₁) (hD₂ hU₂) := rfl

end

variable (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂)

def onGrid : OnGrid₂ D₁ D₂ F₁ F₂ G :=
  x.onValid h hD₁.valid hD₂.valid

@[simp] theorem onGrid_over : (x.onGrid h hD₁ hD₂).over = x.over.onGrid h hD₁ hD₂ := rfl
@[simp] theorem onGrid_gen : (x.onGrid h hD₁ hD₂).gen = x.gen.onGrid h hD₁ hD₂ := rfl

theorem onGrid_iso (U₁) (U₂) (hU₁) (hU₂) :
    (x.onGrid h hD₁ hD₂).iso U₁ U₂ hU₁ hU₂ = x.split h U₁ U₂ (hD₁.valid hU₁) (hD₂.valid hU₂) := rfl

end

variable [LexMod.XPUpgradeAPI]
variable {J₁ J₂ : Type}
variable (W₁ : J₁ → Width) (W₂ : J₂ → Width)
  (hW₁ : ∀ j, GoodWidthIn s₁ (W₁ j)) (hW₂ : ∀ j, GoodWidthIn s₂ (W₂ j))
  (cg₁ : LexMod.Cogen (fun j => widthTag E s₁ (W₁ j))) (cg₂ : LexMod.Cogen (fun j => widthTag E s₂ (W₂ j)))
include cg₁ cg₂

theorem ext_of_split {x y : IsBox₂ F₁ F₂ G}
    (eq : ∀ (j₁ : J₁) (j₂ : J₂),
      x.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂) =
      y.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂)) :
    x = y :=
  ext (LexMod.XP₂.ext_of_split h W₁ W₂ hW₁ hW₂ cg₁ cg₂
    fun j₁ j₂ => congrArg Bundle.Iso.obj (eq j₁ j₂))

theorem isMap_of_split {x : IsBox₂ F₁ F₂ G} {y : IsBox₂ F₁' F₂' G'}
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g : G.Hom G'}
    (eq : ∀ (j₁ : J₁) (j₂ : J₂),
      (y.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂)).hom ∘ᵦ g.eval _ =
        (f₁.eval (W₁ j₁) ⊗ₕᵦ f₂.eval (W₂ j₂)) ∘ᵦ
          (x.split h (W₁ j₁) (W₂ j₂) (hW₁ j₁) (hW₂ j₂)).hom) :
    x.IsMap y f₁ f₂ g :=
  LexMod.XP₂.isMap_of_split h W₁ W₂ hW₁ hW₂ cg₁ cg₂
    fun j₁ j₂ => congrArg Bundle.Hom.obj (eq j₁ j₂)

theorem splitUpgrade [EncodeAPI]
    (B : ∀ (_ : J₁) (_ : J₂), Width)
    (hb : ∀ j₁ j₂, B j₁ j₂ = W₁ j₁ + W₂ j₂)
    (e : ∀ (j₁ : J₁) (j₂ : J₂), G.eval (B j₁ j₂) ≅ᵦ F₁.eval (W₁ j₁) ⊗ᵦ F₂.eval (W₂ j₂))
    (nat : ∀ (j₁ : J₁) (j₂ : J₂) (k₁ : J₁) (k₂ : J₂)
      (a₁ : MarkVal) (a₂ : MarkVal) (_ : a₁ ∈ marks E (W₁ k₁ - W₁ j₁)) (_ : a₂ ∈ marks E (W₂ k₂ - W₂ j₂)),
      (e k₁ k₂).hom ∘ᵦ G.act _ _ (a₁ * a₂) =
        (F₁.act (W₁ j₁) (W₁ k₁) a₁ ⊗ₕᵦ F₂.act (W₂ j₂) (W₂ k₂) a₂) ∘ᵦ (e j₁ j₂).hom) :
    ∃ x : IsBox₂ F₁ F₂ G, ∀ j₁ j₂,
      x.splitTo h (W₁ j₁) (W₂ j₂) (B j₁ j₂) (hW₁ j₁) (hW₂ j₂) (hb j₁ j₂) = e j₁ j₂ := by
  obtain ⟨x, hx⟩ := LexMod.XP₂.splitUpgrade
    (F₁ := F₁.over) (F₂ := F₂.over) (G := G.over)
    h W₁ W₂ hW₁ hW₂ cg₁ cg₂
    (fun X => (F₁.obj X).flat) (fun X => (F₂.obj X).flat) B hb (fun j₁ j₂ => (e j₁ j₂).obj)
    (fun j₁ j₂ k₁ k₂ a₁ a₂ ha₁ ha₂ => congrArg Bundle.Hom.obj (nat j₁ j₂ k₁ k₂ a₁ a₂ ha₁ ha₂))
  exact ⟨ofOver F₁ F₂ G x, fun j₁ j₂ => Bundle.Iso.ext (hx j₁ j₂)⟩

end XP₂

theorem CanBox₂.boxSplitHom_eq (hc : CanBox₂ t F₁ F₂)
    (h : FParts₂ s₁ s₂ t)
    (W U V : Width) (hu : GoodWidthIn s₁ U) (hv : GoodWidthIn s₂ V) (hw : W = U + V) :
    F₁.boxSplitHom t F₂ W U V = (hc.isBox.splitTo h U V W hu hv hw).hom :=
  hc.boxSplitHom_eq_via W U V _ (LexMod.XP₂.splitFrame E h U V W hu hv hw).iso_isPerm

end Binary

end OAI.NumberTheory.BSD.BLex
