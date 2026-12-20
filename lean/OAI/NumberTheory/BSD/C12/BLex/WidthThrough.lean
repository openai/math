module

public import OAI.NumberTheory.BSD.C12.BLex.WidthPush
public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
import OAI.NumberTheory.BSD.C06.Lex.WidthThrough

/-! Operations through changing widths. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open scoped ComplexOrder

variable {E : Geo} {I J K : Scope} {C D : AC}
variable {F G : BLex (widthChart E J) C} {T W : Width}

section products

variable [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI]

theorem HasGood.prod (h : F.HasGood) (k : G.HasGood) : (F.prod G).HasGood :=
  LexMod.HasGood.prod h k

theorem hasGood_prod_iff : (F.prod G).HasGood ↔ F.HasGood ∧ G.HasGood :=
  LexMod.hasGood_prod_iff

theorem HasGood.exists_common_pi {ι : Type*} [Finite ι] {C : ι → AC}
    {F : ∀ i, BLex (widthChart E J) (C i)}
    (h : ∀ i, (F i).HasGood) : ∃ W, GoodWidthIn J W ∧ ∀ i, (F i).Good W :=
  LexMod.HasGood.exists_common_pi (F := fun i => (F i).over) h

variable {ι : Type} [Finite ι] {F : ι → BLex (widthChart E J) C}

theorem HasGood.pi (h : ∀ i, (F i).HasGood) : (BLex.pi F).HasGood :=
  LexMod.HasGood.pi (F := fun i => (F i).over) h

theorem hasGood_pi_iff : (pi F).HasGood ↔ ∀ i, (F i).HasGood :=
  LexMod.hasGood_pi_iff (F := fun i => (F i).over)

end products

section changeGood

variable {c : WidthAffine I J}

theorem ChangeGood.prod (h : F.ChangeGood c W) (k : G.ChangeGood c W) :
    (F.prod G).ChangeGood c W :=
  LexMod.ChangeGood.prod h k

theorem changeGood_prod_iff :
    (F.prod G).ChangeGood c W ↔ F.ChangeGood c W ∧ G.ChangeGood c W :=
  LexMod.changeGood_prod_iff

section
variable {ι : Type} [Finite ι] {F : ι → BLex (widthChart E J) C}

theorem ChangeGood.pi (v : GoodWidthIn I W) (h : ∀ i, (F i).ChangeGood c W) :
    (BLex.pi F).ChangeGood c W :=
  LexMod.ChangeGood.pi (F := fun i => (F i).over) v h

theorem changeGood_pi_iff (v : GoodWidthIn I W) :
    (pi F).ChangeGood c W ↔ ∀ i, (F i).ChangeGood c W :=
  LexMod.changeGood_pi_iff (F := fun i => (F i).over) v

end

variable (P : AC.Map C D)

theorem ChangeGood.push (h : F.ChangeGood c W) :
    (F.push P).ChangeGood c W :=
  LexMod.ChangeGood.push P.C h

variable {P} {f : BLex (widthChart E J) D}
variable (l : Link P F f)
include l

theorem Link.changeGood_of (h : F.ChangeGood c W) :
    f.ChangeGood c W :=
  LexMod.Link.changeGood_of l.over h

theorem Link.reflect_changeGood [P.C.Faithful] (h : f.ChangeGood c W) :
    F.ChangeGood c W :=
  LexMod.Link.reflect_changeGood l.over h

end changeGood

variable [stage.GradeAPI]

section
variable (F G) (c : WidthAffine I J)

theorem change_push (P : AC.Map C D) :
    (F.push P).change c = (F.change c).push P := rfl

theorem change_prod :
    (F.prod G).change c = (F.change c).prod (G.change c) := rfl

theorem change_pi {ι : Type} [Finite ι] (F : ι → BLex (widthChart E J) C) :
    (pi F).change c = pi fun i => (F i).change c := rfl

end

namespace Link
variable {P : AC.Map C D} {f g : BLex (widthChart E J) D}
variable {l : Link P F f} {m : Link P G g}

abbrev changeWidth (l : Link P F f) (c : WidthAffine I J) :
    Link P (F.change c) (f.change c) :=
  l.pre (c.pre E)

theorem relHom.change {a b} (h : l.relHom m a b) (c : WidthAffine I J) :
    (l.changeWidth c).relHom (m.changeWidth c) (a.change c) (b.change c) :=
  h.pre (c.pre E)

theorem relIso.change {a b} (h : l.relIso m a b) (c : WidthAffine I J) :
    (l.changeWidth c).relIso (m.changeWidth c) (a.change c) (b.change c) :=
  h.pre (c.pre E)

abbrev shift (l : Link P F f) (ht : GoodWidthIn J T) :
    Link P (F.shift ht) (f.shift ht) :=
  l.changeWidth (.shift ht)

theorem relHom.shift {a b} (h : l.relHom m a b) (ht : GoodWidthIn J T) :
    (l.shift ht).relHom (m.shift ht) (a.shift ht) (b.shift ht) :=
  h.change (.shift ht)

theorem relIso.shift {a b} (h : l.relIso m a b) (ht : GoodWidthIn J T) :
    (l.shift ht).relIso (m.shift ht) (a.shift ht) (b.shift ht) :=
  h.change (.shift ht)

abbrev shrink (l : Link P F f) (hi : I ⊆ J) :
    Link P (F.shrink hi) (f.shrink hi) :=
  l.changeWidth (.incl hi)

theorem relHom.shrink {a b} (h : l.relHom m a b) (hi : I ⊆ J) :
    (l.shrink hi).relHom (m.shrink hi) (a.shrink hi) (b.shrink hi) :=
  h.change (.incl hi)

theorem relIso.shrink {a b} (h : l.relIso m a b) (hi : I ⊆ J) :
    (l.shrink hi).relIso (m.shrink hi) (a.shrink hi) (b.shrink hi) :=
  h.change (.incl hi)

abbrev subst (l : Link P F f) (ha : RoundSubst T) (hs : T.On I J) :
    Link P (F.subst ha hs) (f.subst ha hs) :=
  l.changeWidth (.linear ha hs)

theorem relHom.subst {a b} (h : l.relHom m a b) (ha : RoundSubst T) (hs : T.On I J) :
    (l.subst ha hs).relHom (m.subst ha hs) (a.subst ha hs) (b.subst ha hs) :=
  h.change (.linear ha hs)

theorem relIso.subst {a b} (h : l.relIso m a b) (ha : RoundSubst T) (hs : T.On I J) :
    (l.subst ha hs).relIso (m.subst ha hs) (a.subst ha hs) (b.subst ha hs) :=
  h.change (.linear ha hs)

theorem changeWidth_evalLink (l : Link P F f) (c : WidthAffine I J) (W) :
    (l.changeWidth c).evalLink W = l.evalLink (c.wt W) := rfl

omit [stage.GradeAPI] in
theorem rel_evalCongr (l : Link P F f) (h : roundWidth J T = roundWidth J W) :
    (l.evalLink T).relIso (l.evalLink W) (F.evalCongr h) (f.evalCongr h) :=
  l.rel_mapIsoObj _ _ _

theorem rel_shrinkEval (l : Link P F f) (hi : I ⊆ J) (hw : GoodWidthIn I W) :
    ((l.shrink hi).evalLink W).relIso (l.evalLink W) (F.shrinkEval hi hw) (f.shrinkEval hi hw) :=
  l.rel_evalCongr _

variable [stage.SetupAPI] [LexCogenAPI]

theorem relHom_of_grid {Dom : Set Width} (hd : IsGrid J Dom) {a : F.Hom G} {b : f.Hom g}
    (h : ∀ W ∈ Dom, (l.evalLink W).relHom (m.evalLink W) (a.eval W) (b.eval W)) :
    l.relHom m a b :=
  LexMod.Link.relHom_of_grid hd h

theorem relIso_of_grid {Dom : Set Width} (hd : IsGrid J Dom) {a : F.Iso G} {b : f.Iso g}
    (h : ∀ W ∈ Dom, (l.evalLink W).relIso (m.evalLink W) (a.eval W) (b.eval W)) :
    l.relIso m a b :=
  LexMod.Link.relIso_of_grid hd h

variable [EncodeAPI] (l)

theorem rel_changeIdIso :
    (l.changeWidth (.id J)).relIso l F.changeIdIso f.changeIdIso :=
  l.over.rel_changeIdIso

theorem rel_changeTransIso (c : WidthAffine K I) (d : WidthAffine I J) :
    ((l.changeWidth d).changeWidth c).relIso (l.changeWidth (c.trans d))
      (F.changeTransIso c d) (f.changeTransIso c d) :=
  l.over.rel_changeTransIso c d

variable {c d : WidthAffine I J}

theorem rel_changeIso (ha : c.A = d.A) (ht : c.T = d.T) :
    (l.changeWidth c).relIso (l.changeWidth d) (F.changeIso ha ht) (f.changeIso ha ht) :=
  l.over.rel_changeIso ha ht

theorem rel_changeMap (ha : c.A = d.A) {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) :
    (l.changeWidth c).relHom (l.changeWidth d) (F.changeMap ha hs) (f.changeMap ha hs) :=
  l.over.rel_changeMap ha hs

theorem rel_shiftMap (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) :
    l.relHom (l.shift ht) (F.shiftMap ht hs) (f.shiftMap ht hs) :=
  l.over.rel_shiftMap ht hs

end Link
end OAI.NumberTheory.BSD.BLex
