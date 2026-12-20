module

public import OAI.NumberTheory.BSD.C06.XP.BoxDefs
public import OAI.NumberTheory.BSD.C06.XP.Base
public import OAI.NumberTheory.BSD.C06.XP.Parts
public import OAI.NumberTheory.BSD.AG.Grade.API

/-!
# External products on split widths

Applied to an external product witness `x`, `x.split` is the
comparison isomorphism for evaluation at (a sum of) valid widths.

`splitTo` gives the comparison at any output width equal to that sum.
Use to avoid casts when rearranging iterated products, for instance.
-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.AG.Line
open VB

def pullPartsFrame {ι : Type} [Fintype ι] {Y : ι → Space} {X : Space}
    {p : ∀ i, AG.Hom X (Y i)} {L : ∀ i, Line (Y i)} {M : Line X}
    (eq : M = ∑ i, (L i).pull (p i)) :
    FramePerm M.vb (prodTensor fun i => (L i).vb.pull (p i)) :=
  partsFrame (fun i => (L i).pull (p i)) eq

def pullPartsFrame₂ {Y Z X : Space}
    {p : AG.Hom X Y} {q : AG.Hom X Z} {L : Line Y} {K : Line Z} {M : Line X}
    (eq : M = L.pull p + K.pull q) :
    FramePerm M.vb ((L.vb.pull p).tensor (K.vb.pull q)) :=
  partsFrame₂ (L.pull p) (K.pull q) eq

end OAI.NumberTheory.BSD.AG.Line

namespace OAI.NumberTheory.BSD.LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}
variable [stage.GradeAPI]

namespace XP

variable {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope}
variable {F F' : ∀ i, LexMod (widthChart E (s i)) C}
  {G G' : LexMod (widthChart E t) C}

variable (x : IsBox F G)
variable (h : FParts s t) (W : ι → Width) (V : Width)
  (hW : ∀ i, GoodWidthIn (s i) (W i))
  (hv : V = ∑ i, W i)

include h hW hv in
theorem tagLine_eq :
    tagLine E t V = ∑ i, (tagLine E (s i) (W i)).pull (boxProj E t (s i)) := by
  subst V
  rw [GoodWidthIn.tagLine_eq (h.sumGoodWidthIn hW), widthLine, stage.line_sum_disjoint (I := s)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [GoodWidthIn.tagLine_eq (hW i)]
  · exact fun _ _ _ _ ne => h.disj ne
  · exact fun i _ => (hW i).2

variable (E) in
def splitFrame : VB.FramePerm (tagLine E t V).vb
    (VB.prodTensor fun i => (tagLine E (s i) (W i)).vb.pull (boxProj E t (s i))) :=
  Line.pullPartsFrame (L := fun i => tagLine E (s i) (W i)) (tagLine_eq h W V hW hv)

/-- The comparison at valid widths (with flexibility on output width). -/
def splitTo : G.eval V ≅ₒ Obj.tensor fun i => (F i).eval (W i) :=
  x.via (fun i => .ofTag (W i)) (.ofTag V) (splitFrame E h W V hW hv).iso

/-- The comparison at valid widths. -/
def split : G.eval (∑ i, W i) ≅ₒ Obj.tensor fun i => (F i).eval (W i) :=
  x.splitTo h W (∑ i, W i) hW rfl

theorem splitTo_sum : x.splitTo h W (∑ i, W i) hW rfl = x.split h W hW := rfl

theorem splitTo_eq_via
    (e : (tagLine E t V).vb ≃ᵥ
      VB.prodTensor fun i => (tagLine E (s i) (W i)).vb.pull (boxProj E t (s i)))
    (he : e.IsPerm) :
    x.splitTo h W V hW hv = x.via (fun i => .ofTag (W i)) (.ofTag V) e :=
  congrArg _ ((splitFrame E h W V hW hv).iso_isPerm.unique he (inferInstanceAs (Subsingleton Unit)))

variable {x} {y : IsBox F' G'} {f : ∀ i, (F i).Hom (F' i)} {g : G.Hom G'}

theorem IsMap.splitTo (hg : x.IsMap y f g) :
    (y.splitTo h W V hW hv).hom.comp (g.eval V) =
      (Obj.Hom.tensor fun i => (f i).eval (W i)).comp (x.splitTo h W V hW hv).hom :=
  hg.via ..

theorem IsMap.split (hg : x.IsMap y f g) :
    (y.split h W hW).hom.comp (g.eval _) =
      (Obj.Hom.tensor fun i => (f i).eval (W i)).comp (x.split h W hW).hom :=
  hg.splitTo ..

end XP

namespace XP₂

variable {s₁ : Scope} {s₂ : Scope} {t : Scope}
variable {F₁ F₁' : LexMod (widthChart E s₁) C} {F₂ F₂' : LexMod (widthChart E s₂) C}
  {G G' : LexMod (widthChart E t) C}

variable (x : IsBox₂ F₁ F₂ G)
variable (h : FParts₂ s₁ s₂ t) (W₁ : Width) (W₂ : Width) (V : Width)
  (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂)
  (hv : V = W₁ + W₂)

include h hW₁ hW₂ hv in
theorem tagLine_eq :
    tagLine E t V = (tagLine E s₁ W₁).pull (boxProj E t s₁) + (tagLine E s₂ W₂).pull (boxProj E t s₂) := by
  subst V
  rw [GoodWidthIn.tagLine_eq (h.addGoodWidthIn hW₁ hW₂), hW₁.tagLine_eq, hW₂.tagLine_eq,
    widthLine, widthLine, widthLine, boxProj, boxProj,
    stage.pull_line_resize _ _ _ _ hW₁.2, stage.pull_line_resize _ _ _ _ hW₂.2]
  refine stage.line_add_disjoint _ _ _ _ fun a _ => ?_
  by_cases ha : a ∈ s₁
  · exact .inr (hW₂.2.1 (Finset.disjoint_left.mp h.disj ha))
  · exact .inl (hW₁.2.1 ha)

variable (E) in
def splitFrame : VB.FramePerm (tagLine E t V).vb
    (((tagLine E s₁ W₁).vb.pull (boxProj E t s₁)).tensor ((tagLine E s₂ W₂).vb.pull (boxProj E t s₂))) :=
  Line.pullPartsFrame₂ (tagLine_eq h W₁ W₂ V hW₁ hW₂ hv)

/-- The comparison at valid widths (with flexibility on output width). -/
def splitTo : G.eval V ≅ₒ F₁.eval W₁ ⊗ₒ F₂.eval W₂ :=
  x.via (.ofTag W₁) (.ofTag W₂) (.ofTag V) (splitFrame E h W₁ W₂ V hW₁ hW₂ hv).iso

/-- The comparison at valid widths. -/
def split : G.eval (W₁ + W₂) ≅ₒ F₁.eval W₁ ⊗ₒ F₂.eval W₂ :=
  x.splitTo h W₁ W₂ (W₁ + W₂) hW₁ hW₂ rfl

theorem splitTo_add : x.splitTo h W₁ W₂ (W₁ + W₂) hW₁ hW₂ rfl = x.split h W₁ W₂ hW₁ hW₂ := rfl

theorem splitTo_eq_via
    (e : (tagLine E t V).vb ≃ᵥ
      ((tagLine E s₁ W₁).vb.pull (boxProj E t s₁)).tensor ((tagLine E s₂ W₂).vb.pull (boxProj E t s₂)))
    (he : e.IsPerm) :
    x.splitTo h W₁ W₂ V hW₁ hW₂ hv = x.via (.ofTag W₁) (.ofTag W₂) (.ofTag V) e :=
  congrArg _ ((splitFrame E h W₁ W₂ V hW₁ hW₂ hv).iso_isPerm.unique he (inferInstanceAs (Subsingleton Unit)))

variable {x} {y : IsBox₂ F₁' F₂' G'} {f₁ : F₁.Hom F₁'} {f₂ : F₂.Hom F₂'} {g : G.Hom G'}

theorem IsMap.splitTo (hg : x.IsMap y f₁ f₂ g) :
    (y.splitTo h W₁ W₂ V hW₁ hW₂ hv).hom.comp (g.eval V) =
      (f₁.eval W₁ ⊗ₕ f₂.eval W₂).comp (x.splitTo h W₁ W₂ V hW₁ hW₂ hv).hom :=
  hg.via ..

theorem IsMap.split (hg : x.IsMap y f₁ f₂ g) :
    (y.split h W₁ W₂ hW₁ hW₂).hom.comp (g.eval _) =
      (f₁.eval W₁ ⊗ₕ f₂.eval W₂).comp (x.split h W₁ W₂ hW₁ hW₂).hom :=
  hg.splitTo ..

end XP₂

end OAI.NumberTheory.BSD.LexMod
