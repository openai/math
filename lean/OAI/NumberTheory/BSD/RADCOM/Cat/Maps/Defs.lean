module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

structure Map (C D : Sheet) where
  Dom : C.Ob → Prop
  dom_zero : Dom 0
  dom_plus {X Y} : Dom X → Dom Y → Dom (X ⊞ Y)
  dom_iso {f : C.Arr} : f.Iso → Dom f.src → Dom f.tgt
  ob : C.Ob → D.Ob
  arr : C.Arr → D.Arr
  src_arr (f) : (arr f).src = ob f.src
  tgt_arr (f) : (arr f).tgt = ob f.tgt
  arr_id' (X) : Dom X → arr X.id = (ob X).id
  arr_add' (f g : C.Arr) : f.Par g → Dom f.src → Dom f.tgt → arr (f + g) = arr f + arr g
  arr_comp' (g f : C.Arr) : f.tgt = g.src → Dom f.src → Dom f.tgt → Dom g.tgt →
    arr (g ⊚ f) = arr g ⊚ arr f

namespace Map

variable {C D : Sheet} (F : C.Map D)

/-- The functor has full domain. -/
class Total : Prop where
  all (X) : F.Dom X

/-- The functor preserves short exact sequences. Weaker than
preserving all exact pairs on its domain! -/
class ExactOn : Prop where
  short {f g} (h : ShortExact f g) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.tgt → ShortExact (F.arr f) (F.arr g)

/-- The functor preserves all exact pairs on its domain. -/
class MidExact : Prop where
  mid {f g} (h : Exact f g) :
    F.Dom f.src → F.Dom f.tgt → F.Dom g.tgt → Exact (F.arr f) (F.arr g)

/-- Action on cuts preserving positive primitive operations on objects
in the domain. We also require preservation of joins on all cuts,
but of course not meets (the objects may get identified!). -/
class PP where
  cut : C.Cut → D.Cut
  bot : cut ⊥ = ⊥
  sup (U V) : cut (U ⊔ V) = cut U ⊔ cut V
  full (X) : F.Dom X → cut X.full = (F.ob X).full
  inf (U V) {X} : F.Dom X → U ≤ X.full → V ≤ X.full → cut (U ⊓ V) = cut U ⊓ cut V
  map (f : C.Arr) (U) : F.Dom f.src → F.Dom f.tgt → U ≤ f.src.full →
    cut (f.map U) = (F.arr f).map (cut U)
  comap (f : C.Arr) (U) : F.Dom f.src → F.Dom f.tgt → U ≤ f.tgt.full →
    cut (f.comap U) = (F.arr f).comap (cut U)

def cut [F.PP] : C.Cut → D.Cut := PP.cut (F := F)

/-- The functor preserves zero and binary biproduct data strictly,
not just up to isomorphism. -/
class StrictAdd : Prop where
  zero : F.ob 0 = 0
  fst (X Y) : F.Dom X → F.Dom Y → F.arr (X.fst Y) = (F.ob X).fst (F.ob Y)
  snd (X Y) : F.Dom X → F.Dom Y → F.arr (X.snd Y) = (F.ob X).snd (F.ob Y)

/-- Domain closed under subobjects. -/
class ClosedSub : Prop where
  sub_closed {f : C.Arr} : f.Mono → F.Dom f.tgt → F.Dom f.src
/-- Domain closed under quotients. -/
class ClosedQuot : Prop where
  quot_closed {f : C.Arr} : f.Epi → F.Dom f.src → F.Dom f.tgt

/-- Subobjects preserved strictly (where defined).
Combine with `ClosedSub` to use unconditionally on the domain. -/
class StrictSub [C.Reg] [D.Reg] [F.PP] : Prop where
  incl (X U) : F.Dom X → F.Dom (X.sub U) → U ≤ X.full →
    F.arr (X.incl U) = (F.ob X).incl (F.cut U)
/-- Quotients preserved strictly (where defined). -/
class StrictQuot [C.Coker] [D.Coker] [F.PP] : Prop where
  proj (X U) : F.Dom X → F.Dom (X.quot U) → U ≤ X.full →
    F.arr (X.proj U) = (F.ob X).proj (F.cut U)

/-- Faithful on morphisms in the domain. -/
class Faithful : Prop where
  inj {f g : C.Arr} : f.Par g → F.Dom f.src → F.Dom f.tgt → F.arr f = F.arr g → f = g

/-- Full on morphisms in the domain. -/
class Full : Prop where
  surj (X Y) : F.Dom X → F.Dom Y → ∀ g : D.Arr, (g :ₒ F.ob X ⟶ F.ob Y) →
    ∃ f, (f :ₒ X ⟶ Y) ∧ F.arr f = g

/-- Target-side model of a source object. -/
structure Link where
  src : C.Ob
  tgt : D.Ob
  dom : F.Dom src
  iso : D.Arr
  iso_on : iso :ₒ F.ob src ⟶ tgt
  isIso : iso.Iso

def Link.cut {F : C.Map D} [F.PP] (l : F.Link) (U : C.Cut) : D.Cut :=
  l.iso.map (F.cut (U ⊓ l.src.full))

/-- Essentially surjective. -/
class EssSurj : Prop where
  ess_surj (Y : D.Ob) : ∃ l : F.Link, l.tgt = Y

/-- Reflects cut inequalities on objects of the domain. -/
class Reflects [F.PP] : Prop where
  le_of {X} : F.Dom X → ∀ {U V}, U ≤ X.full → V ≤ X.full →
    F.cut U ≤ F.cut V → U ≤ V

/-- Surjective on cuts at objects of the domain. -/
class CutSurj [F.PP] : Prop where
  cut_surj (X) : F.Dom X → ∀ V, V ≤ (F.ob X).full →
    ∃ U, U ≤ X.full ∧ F.cut U = V

/-- Embeds the source into the target: on the domain, fully faithful
and identifies cuts. (Full faithfulness is a consequence.) -/
class Embeds [F.PP] : Prop extends F.Reflects, F.CutSurj

/-- Equivalence on domain. Doesn't ask totality. -/
class IsEquiv [F.PP] : Prop extends F.Embeds, F.EssSurj

/-- A natural transformation. The target functor may have larger domain. -/
structure Trans (G : C.Map D) where
  dom {X} : F.Dom X → G.Dom X
  app : C.Ob → D.Arr
  on (X) : app X :ₒ F.ob X ⟶ G.ob X
  natural' (f : C.Arr) : F.Dom f.src → F.Dom f.tgt →
    G.arr f ⊚ app f.src = app f.tgt ⊚ F.arr f

variable {F} {G : C.Map D}

/-- Pointwise isomorphism over source domain. -/
def Trans.IsIso (η : F.Trans G) : Prop :=
  ∀ X, F.Dom X → (η.app X).Iso

/-- Respects cut actions. -/
def Trans.Pres [F.PP] [G.PP] (η : F.Trans G) : Prop :=
  ∀ X, F.Dom X → ∀ U, U ≤ X.full → (η.app X).map (F.cut U) ≤ G.cut U

end Map

end OAI.NumberTheory.BSD.RADCOM.Sheet
