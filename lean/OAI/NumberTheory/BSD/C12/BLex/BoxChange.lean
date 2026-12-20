module

public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C12.BLex.WidthThrough
public import OAI.NumberTheory.BSD.C12.BLex.XPOps
public import OAI.NumberTheory.BSD.C06.XP.RelChange
public import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C06.XP.ChangeGood

/-! External products and width changes. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD
open AC
open AG
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

namespace BLex
variable [stage.GradeAPI]

namespace XP

variable {ι : Type} [Fintype ι] {s s' : ι → Scope} {t t' : Scope}
variable {c : ∀ i, WidthAffine (s i) (s' i)} {d : WidthAffine t t'}
variable (a : WidthAffine.IsSum c d)
variable {F F' : ∀ i, BLex (widthChart E (s' i)) C}
variable {G G' : BLex (widthChart E t') C}
variable (x : IsBox F G)

def change : IsBox (fun i => (F i).change (c i)) (G.change d) where
  «over» := LexMod.XP.change a x.over
  gen := LexMod.XP.change a x.gen
  comm := x.comm.change a

@[simp] theorem change_over : (change a x).over = LexMod.XP.change a x.over := rfl
@[simp] theorem change_gen : (change a x).gen = LexMod.XP.change a x.gen := rfl

theorem change_eq_pre : x.change a = x.pre (a.preSplit E) := rfl

variable {x} in
theorem IsMap.change {y : IsBox F' G'}
    {f : ∀ i, (F i).Hom (F' i)} {g : G.Hom G'} (hg : x.IsMap y f g) :
    (x.change a).IsMap (y.change a) (fun i => (f i).change (c i)) (g.change d) :=
  hg.pre (a.preSplit E)

variable [EncodeAPI]

theorem change_splitTo
    (W : ι → Width) (V : Width) (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i) :
    (x.change a).splitTo a.src W V hW hv =
      x.splitTo a.tgt (fun i => (c i).wt (W i)) (d.wt V) (fun i => (c i).wt_valid (hW i)) (a.wt_of_eq hW hv) :=
  Bundle.Iso.ext (LexMod.XP.change_splitTo a x.over W V hW hv)

theorem change_split
    (W : ι → Width) (hW : ∀ i, GoodWidthIn (s i) (W i)) :
    (x.change a).split a.src W hW =
      x.splitTo a.tgt (fun i => (c i).wt (W i)) (d.wt (∑ i, W i)) (fun i => (c i).wt_valid (hW i)) (a.wt hW) :=
  x.change_splitTo a W _ hW rfl

end XP

namespace XP₂

variable {s₁ s₁' : Scope} {s₂ s₂' : Scope} {t t' : Scope}
variable {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {d : WidthAffine t t'}
variable (a : WidthAffine.IsAdd c₁ c₂ d)
variable {F₁ F₁' : BLex (widthChart E s₁') C} {F₂ F₂' : BLex (widthChart E s₂') C}
variable {G G' : BLex (widthChart E t') C}
variable (x : IsBox₂ F₁ F₂ G)

def change : IsBox₂ (F₁.change c₁) (F₂.change c₂) (G.change d) where
  «over» := LexMod.XP₂.change a x.over
  gen := LexMod.XP₂.change a x.gen
  comm := x.comm.change a

@[simp] theorem change_over : (change a x).over = LexMod.XP₂.change a x.over := rfl
@[simp] theorem change_gen : (change a x).gen = LexMod.XP₂.change a x.gen := rfl

theorem change_eq_pre : x.change a = x.pre (a.preSplit E) := rfl

variable {x} in
theorem IsMap.change {y : IsBox₂ F₁' F₂' G'}
    {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g : G.Hom G'} (hg : x.IsMap y f₁ f₂ g) :
    (x.change a).IsMap (y.change a) (f₁.change c₁) (f₂.change c₂) (g.change d) :=
  hg.pre (a.preSplit E)

variable [EncodeAPI]

theorem change_splitTo
    (W₁ : Width) (W₂ : Width) (V : Width) (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂) :
    (x.change a).splitTo a.src W₁ W₂ V hW₁ hW₂ hv =
      x.splitTo a.tgt (c₁.wt W₁) (c₂.wt W₂) (d.wt V) (c₁.wt_valid hW₁) (c₂.wt_valid hW₂) (a.wt_of_eq hW₁ hW₂ hv) :=
  Bundle.Iso.ext (LexMod.XP₂.change_splitTo a x.over W₁ W₂ V hW₁ hW₂ hv)

theorem change_split
    (W₁ : Width) (W₂ : Width) (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) :
    (x.change a).split a.src W₁ W₂ hW₁ hW₂ =
      x.splitTo a.tgt (c₁.wt W₁) (c₂.wt W₂) (d.wt (W₁ + W₂)) (c₁.wt_valid hW₁) (c₂.wt_valid hW₂) (a.wt hW₁ hW₂) :=
  x.change_splitTo a W₁ W₂ _ hW₁ hW₂ rfl

end XP₂

end BLex
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness Stage AG AC
open RankCircuits.EC (Geo)

variable {C D : AC} [C.Tensor] [D.Tensor] {E : Geo}
variable [stage.GradeAPI]

namespace XP

variable {P : AC.Map C D}
variable {ι : Type} [Fintype ι] {s s' : ι → Scope} {t t' : Scope}
variable {c : ∀ i, WidthAffine (s i) (s' i)} {u : WidthAffine t t'}
variable {F : ∀ i, BLex (widthChart E (s' i)) C}
variable {F' : ∀ i, BLex (widthChart E (s' i)) D}
variable {G : BLex (widthChart E t') C} {G' : BLex (widthChart E t') D}
variable {x : IsBox F G} {y : IsBox F' G'} {m : Link P G G'}

theorem Rel.change [P.Monoidal]
    {l : ∀ i, Link P (F i) (F' i)}
    (r : Rel l m x y) (a : WidthAffine.IsSum c u) :
    Rel (fun i => (l i).changeWidth (c i)) (m.changeWidth u) (x.change a) (y.change a) :=
  r.pre (a.preSplit E)

end XP

namespace XP₂

variable {P : AC.Map C D}
variable {s₁ s₁' : Scope} {s₂ s₂' : Scope} {t t' : Scope}
variable {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {u : WidthAffine t t'}
variable {F₁ : BLex (widthChart E s₁') C} {F₂ : BLex (widthChart E s₂') C}
variable {F₁' : BLex (widthChart E s₁') D} {F₂' : BLex (widthChart E s₂') D}
variable {G : BLex (widthChart E t') C} {G' : BLex (widthChart E t') D}
variable {x : IsBox₂ F₁ F₂ G} {y : IsBox₂ F₁' F₂' G'} {m : Link P G G'}

theorem Rel.change [P.Monoidal]
    {l₁ : Link P F₁ F₁'} {l₂ : Link P F₂ F₂'}
    (r : Rel l₁ l₂ m x y) (a : WidthAffine.IsAdd c₁ c₂ u) :
    Rel (l₁.changeWidth c₁) (l₂.changeWidth c₂) (m.changeWidth u) (x.change a) (y.change a) :=
  r.pre (a.preSplit E)

end XP₂

variable [stage.SetupAPI] [EncodeAPI] [LexCogenAPI]

namespace XP₂

variable {s s' b t t' : Scope}
variable {c : WidthAffine s s'} {d : WidthAffine t t'}
variable {F : BLex (widthChart E s') C} {G : BLex (widthChart E b) C}
  {H : BLex (widthChart E t') C}
variable (x : IsBox₂ F G H) (a : WidthAffine.IsAdd c (.id b) d)

def changeLeft : IsBox₂ (F.change c) G (H.change d) :=
  (x.change a).congr (.refl _) G.changeIdIso (.refl _)

@[simp] theorem changeLeft_over : (x.changeLeft a).over = x.over.changeLeft a := rfl
@[simp] theorem changeLeft_gen : (x.changeLeft a).gen = x.gen.changeLeft a := rfl

theorem changeLeft_splitTo
    (U V W : Width) (hu : GoodWidthIn s U) (hv : GoodWidthIn b V) (hw : W = U + V) :
    (x.changeLeft a).splitTo a.src U V W hu hv hw =
      x.splitTo a.tgt (c.wt U) V (d.wt W) (c.wt_valid hu) hv (a.wt_of_eq hu hv hw) :=
  Bundle.Iso.ext (x.over.changeLeft_splitTo a U V W hu hv hw)

theorem changeLeft_split (U V : Width) (hu : GoodWidthIn s U) (hv : GoodWidthIn b V) :
    (x.changeLeft a).split a.src U V hu hv =
      x.splitTo a.tgt (c.wt U) V (d.wt (U+V)) (c.wt_valid hu) hv (a.wt hu hv) :=
  x.changeLeft_splitTo a U V (U+V) hu hv rfl

variable {x} in
theorem Rel.changeLeft {F' : BLex (widthChart E s') D} {G' : BLex (widthChart E b) D}
    {H' : BLex (widthChart E t') D} {y : IsBox₂ F' G' H'}
    {P : AC.Map C D} [P.Monoidal]
    {l : Link P F F'} {n : Link P G G'} {m : Link P H H'}
    (h : Rel l n m x y) :
    Rel (l.changeWidth c) n (m.changeWidth d) (x.changeLeft a) (y.changeLeft a) :=
  h.over.changeLeft a

abbrev shiftLeft (p : FParts₂ s' b t') {W : Width} (hw : GoodWidthIn s' W) :
    IsBox₂ (F.shift hw) G (H.shift (hw.mono p.left)) :=
  x.changeLeft (c := .shift hw) (d := .shift (hw.mono p.left)) ⟨p,p,p.add_proj.symm,(add_zero W).symm⟩

abbrev shrinkLeft (p : FParts₂ s' b t') (q : FParts₂ s b t)
    (hs : s ⊆ s') (ht : t ⊆ t') :
    IsBox₂ (F.shrink hs) G (H.shrink ht) :=
  x.changeLeft (c := .incl hs) (d := .incl ht) ⟨q,p,q.add_proj.symm,(add_zero _).symm⟩

end XP₂
end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex
open AG
open LexMod (XPAPI XPStageAPI)
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo}

variable [XPAPI] [XPStageAPI] [stage.GradeAPI]

open scoped ComplexOrder

namespace XP

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F : ∀ i, BLex (widthChart E (s i)) C}
variable {G : BLex (widthChart E t) C}
variable (x : IsBox F G) (h : FParts s t)
include x h

theorem isAcyclic_grid {D : ι → Set Width}
    (hD : ∀ i, IsGrid (s i) (D i))
    (ha : ∀ i, ∀ w ∈ D i, (F i).IsAcyclic w)
    {W : ι → Width} (hw : ∀ i, W i ∈ D i) :
    G.IsAcyclic (∑ i, W i) :=
  LexMod.XP.isAcyclic_grid x.over h hD ha hw

theorem isAcyclic {W : ι → Width} (ha : ∀ i, (F i).Good (W i)) :
    G.IsAcyclic (∑ i, W i) :=
  LexMod.XP.isAcyclic x.over h ha

theorem good {W : ι → Width} (ha : ∀ i, (F i).Good (W i)) :
    G.Good (∑ i, W i) :=
  LexMod.XP.good x.over h ha

theorem hasGood (ha : ∀ i, (F i).HasGood) : G.HasGood :=
  LexMod.XP.hasGood x.over h ha

theorem goodPD [LexSiteAPI] [stage.PDDAPI] (ha : ∀ i, (F i).GoodPD) : G.GoodPD :=
  LexMod.XP.goodPD x.over h ha

end XP

namespace XP₂

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ : BLex (widthChart E s₁) C} {F₂ : BLex (widthChart E s₂) C}
variable {G : BLex (widthChart E t) C}
variable (x : IsBox₂ F₁ F₂ G) (h : FParts₂ s₁ s₂ t)
include x h

theorem isAcyclic_grid {D₁ : Set Width} {D₂ : Set Width}
    (hD₁ : IsGrid s₁ D₁) (hD₂ : IsGrid s₂ D₂)
    (ha₁ : ∀ w ∈ D₁, F₁.IsAcyclic w) (ha₂ : ∀ w ∈ D₂, F₂.IsAcyclic w)
    {W₁ : Width} {W₂ : Width} (hw₁ : W₁ ∈ D₁) (hw₂ : W₂ ∈ D₂) :
    G.IsAcyclic (W₁ + W₂) :=
  LexMod.XP₂.isAcyclic_grid x.over h hD₁ hD₂ ha₁ ha₂ hw₁ hw₂

theorem isAcyclic {W₁ : Width} {W₂ : Width} (ha₁ : F₁.Good W₁) (ha₂ : F₂.Good W₂) :
    G.IsAcyclic (W₁ + W₂) :=
  LexMod.XP₂.isAcyclic x.over h ha₁ ha₂

theorem good {W₁ : Width} {W₂ : Width} (ha₁ : F₁.Good W₁) (ha₂ : F₂.Good W₂) :
    G.Good (W₁ + W₂) :=
  LexMod.XP₂.good x.over h ha₁ ha₂

theorem hasGood (ha₁ : F₁.HasGood) (ha₂ : F₂.HasGood) : G.HasGood :=
  LexMod.XP₂.hasGood x.over h ha₁ ha₂

theorem goodPD [LexSiteAPI] [stage.PDDAPI] (ha₁ : F₁.GoodPD) (ha₂ : F₂.GoodPD) : G.GoodPD :=
  LexMod.XP₂.goodPD x.over h ha₁ ha₂

end XP₂
end OAI.NumberTheory.BSD.BLex

namespace OAI.NumberTheory.BSD.BLex
open AG ShaFiniteness
open RankCircuits.EC (Geo)

variable {C : AC} [C.Tensor] {E : Geo} {t t' : Scope}
variable {G : BLex (widthChart E t') C} {d : WidthAffine t t'}
variable [LexMod.XPAPI] [LexMod.XPStageAPI] [stage.GradeAPI]

theorem XP.changeGood {ι : Type} [Fintype ι] {s s' : ι → Scope}
    {F : ∀ i, BLex (widthChart E (s' i)) C}
    {c : ∀ i, WidthAffine (s i) (s' i)} {W : ι → Width}
    (x : IsBox F G) (e : WidthAffine.IsSum c d)
    (h : ∀ i, (F i).ChangeGood (c i) (W i)) :
    G.ChangeGood d (∑ i, W i) :=
  x.over.changeGood e h

theorem XP₂.changeGood {s₁ s₂ s₁' s₂' : Scope}
    {F₁ : BLex (widthChart E s₁') C} {F₂ : BLex (widthChart E s₂') C}
    {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {W₁ W₂ : Width}
    (x : IsBox₂ F₁ F₂ G) (e : WidthAffine.IsAdd c₁ c₂ d)
    (h₁ : F₁.ChangeGood c₁ W₁) (h₂ : F₂.ChangeGood c₂ W₂) :
    G.ChangeGood d (W₁ + W₂) :=
  x.over.changeGood e h₁ h₂

end OAI.NumberTheory.BSD.BLex
