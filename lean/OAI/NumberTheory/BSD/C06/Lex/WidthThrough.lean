module

public import OAI.NumberTheory.BSD.C06.Lex.WidthPush
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove

/-!
# Operation compatibility on width functors

Pushing/links commute strictly with change of widths, as do products.
For links, `l.changeWidth c` (not `l.change`, which is used to compare
targets), `l.shrink`, `l.shift`, `l.subst`.
Transport API for `changeIdIso`, `changeTransIso`, `changeMap`,
`changeIso`, `shiftMap`, `shrinkEval`.
Detection of compatibility (`relHom`/`relIso`) on a grid.
Goodness and products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open scoped ComplexOrder

variable {E : Geo} {I J K : Scope} {C D : Stage}
variable {F G : LexMod (widthChart E J) C} {T W : Width}

section products

variable [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI]

theorem HasGood.prod (h : F.HasGood) (k : G.HasGood) : (F.prod G).HasGood :=
  let ⟨_,a,b⟩ := h.exists_common k
  ⟨_, a.prod b⟩

theorem hasGood_prod_iff : (F.prod G).HasGood ↔ F.HasGood ∧ G.HasGood :=
  ⟨fun ⟨_,h⟩ => ⟨⟨_,(good_prod_iff.mp h).1⟩, ⟨_,(good_prod_iff.mp h).2⟩⟩,
   fun h => h.1.prod h.2⟩

theorem HasGood.exists_common_pi {ι : Type*} [Finite ι] {C : ι → Stage}
    {F : ∀ i, LexMod (widthChart E J) (C i)}
    (h : ∀ i, (F i).HasGood) : ∃ W, GoodWidthIn J W ∧ ∀ i, (F i).Good W := by
  obtain ⟨V,v,hp⟩ := (IsGrid.pd J).nonempty
  obtain ⟨n,hn⟩ := (Filter.eventually_all.mpr
    (fun i => (h i).eventually_add_nsmul .zero v hp)).exists
  exact ⟨_, GoodWidthIn.zero.add (v.nsmul n), hn⟩

variable {ι : Type} [Finite ι] {F : ι → LexMod (widthChart E J) C}

theorem HasGood.pi (h : ∀ i, (F i).HasGood) : (LexMod.pi F).HasGood :=
  let ⟨_,v,h⟩ := HasGood.exists_common_pi h
  ⟨_, Good.pi v h⟩

theorem hasGood_pi_iff : (pi F).HasGood ↔ ∀ i, (F i).HasGood :=
  ⟨fun ⟨_,h⟩ i => ⟨_, (good_pi_iff h.valid).mp h i⟩, HasGood.pi⟩

end products

section changeGood

variable {c : WidthAffine I J}

theorem ChangeGood.prod (h : F.ChangeGood c W) (k : G.ChangeGood c W) :
    (F.prod G).ChangeGood c W :=
  ⟨h.valid, fun d => (h.good_add d).prod (k.good_add d)⟩

theorem changeGood_prod_iff :
    (F.prod G).ChangeGood c W ↔ F.ChangeGood c W ∧ G.ChangeGood c W :=
  ⟨fun h => ⟨⟨h.valid, fun d => (good_prod_iff.mp (h.good_add d)).1⟩,
              ⟨h.valid, fun d => (good_prod_iff.mp (h.good_add d)).2⟩⟩,
   fun h => h.1.prod h.2⟩

section
variable {ι : Type} [Finite ι] {F : ι → LexMod (widthChart E J) C}

theorem ChangeGood.pi (v : GoodWidthIn I W) (h : ∀ i, (F i).ChangeGood c W) :
    (LexMod.pi F).ChangeGood c W :=
  ⟨v, fun d => Good.pi (c.wt_valid (v.add d.valid)) (fun i => (h i).good_add d)⟩

theorem changeGood_pi_iff (v : GoodWidthIn I W) :
    (pi F).ChangeGood c W ↔ ∀ i, (F i).ChangeGood c W :=
  ⟨fun h i => ⟨v, fun d =>
    (good_pi_iff (h.good_add d).valid).mp (h.good_add d) i⟩, ChangeGood.pi v⟩

end

variable (P : AddFun C D) [P.LExact]

theorem ChangeGood.push [P.RExact] (h : F.ChangeGood c W) :
    (F.push P).ChangeGood c W :=
  ⟨h.valid, fun d => (h.good_add d).push P⟩

variable {P} {f : LexMod (widthChart E J) D}
variable (l : Link P F f)
include l

theorem Link.changeGood_of [P.RExact] (h : F.ChangeGood c W) :
    f.ChangeGood c W :=
  l.changeGood (h.push P)

theorem Link.reflect_changeGood [P.Faithful] (h : f.ChangeGood c W) :
    F.ChangeGood c W :=
  ⟨h.valid, fun d => l.reflect_good (h.good_add d)⟩

end changeGood

variable [stage.GradeAPI]

section
variable (F G) (c : WidthAffine I J)

theorem change_push (P : AddFun C D) [P.LExact] :
    (F.push P).change c = (F.change c).push P := rfl

theorem change_prod :
    (F.prod G).change c = (F.change c).prod (G.change c) := rfl

theorem change_pi {ι : Type} [Finite ι] (F : ι → LexMod (widthChart E J) C) :
    (pi F).change c = pi fun i => (F i).change c := rfl

end

namespace Link
variable {P : AddFun C D} [P.LExact] {f g : LexMod (widthChart E J) D}
variable {l : Link P F f} {m : Link P G g}

@[xfer] abbrev changeWidth (l : Link P F f) (c : WidthAffine I J) :
    Link P (F.change c) (f.change c) :=
  l.pre (c.pre E)

@[xfer] theorem relHom.change {a b} (h : l.relHom m a b) (c : WidthAffine I J) :
    (l.changeWidth c).relHom (m.changeWidth c) (a.change c) (b.change c) :=
  h.pre (c.pre E)

@[xfer] theorem relIso.change {a b} (h : l.relIso m a b) (c : WidthAffine I J) :
    (l.changeWidth c).relIso (m.changeWidth c) (a.change c) (b.change c) :=
  h.pre (c.pre E)

@[xfer] abbrev shift (l : Link P F f) (ht : GoodWidthIn J T) :
    Link P (F.shift ht) (f.shift ht) :=
  l.changeWidth (.shift ht)

@[xfer] theorem relHom.shift {a b} (h : l.relHom m a b) (ht : GoodWidthIn J T) :
    (l.shift ht).relHom (m.shift ht) (a.shift ht) (b.shift ht) :=
  h.change (.shift ht)

@[xfer] theorem relIso.shift {a b} (h : l.relIso m a b) (ht : GoodWidthIn J T) :
    (l.shift ht).relIso (m.shift ht) (a.shift ht) (b.shift ht) :=
  h.change (.shift ht)

@[xfer] abbrev shrink (l : Link P F f) (hi : I ⊆ J) :
    Link P (F.shrink hi) (f.shrink hi) :=
  l.changeWidth (.incl hi)

@[xfer] theorem relHom.shrink {a b} (h : l.relHom m a b) (hi : I ⊆ J) :
    (l.shrink hi).relHom (m.shrink hi) (a.shrink hi) (b.shrink hi) :=
  h.change (.incl hi)

@[xfer] theorem relIso.shrink {a b} (h : l.relIso m a b) (hi : I ⊆ J) :
    (l.shrink hi).relIso (m.shrink hi) (a.shrink hi) (b.shrink hi) :=
  h.change (.incl hi)

@[xfer] abbrev subst (l : Link P F f) (ha : RoundSubst T) (hs : T.On I J) :
    Link P (F.subst ha hs) (f.subst ha hs) :=
  l.changeWidth (.linear ha hs)

@[xfer] theorem relHom.subst {a b} (h : l.relHom m a b) (ha : RoundSubst T) (hs : T.On I J) :
    (l.subst ha hs).relHom (m.subst ha hs) (a.subst ha hs) (b.subst ha hs) :=
  h.change (.linear ha hs)

@[xfer] theorem relIso.subst {a b} (h : l.relIso m a b) (ha : RoundSubst T) (hs : T.On I J) :
    (l.subst ha hs).relIso (m.subst ha hs) (a.subst ha hs) (b.subst ha hs) :=
  h.change (.linear ha hs)

theorem changeWidth_evalLink (l : Link P F f) (c : WidthAffine I J) (W) :
    (l.changeWidth c).evalLink W = l.evalLink (c.wt W) := rfl

omit [stage.GradeAPI] in
@[xfer] theorem rel_evalCongr (l : Link P F f) (h : roundWidth J T = roundWidth J W) :
    (l.evalLink T).relIso (l.evalLink W) (F.evalCongr h) (f.evalCongr h) :=
  l.rel_mapIsoObj _ _ _

@[xfer] theorem rel_shrinkEval (l : Link P F f) (hi : I ⊆ J) (hw : GoodWidthIn I W) :
    ((l.shrink hi).evalLink W).relIso (l.evalLink W) (F.shrinkEval hi hw) (f.shrinkEval hi hw) :=
  l.rel_evalCongr _

variable [stage.SetupAPI] [LexCogenAPI]

theorem relHom_of_grid {Dom : Set Width} (hd : IsGrid J Dom) {a : F.Hom G} {b : f.Hom g}
    (h : ∀ W ∈ Dom, (l.evalLink W).relHom (m.evalLink W) (a.eval W) (b.eval W)) :
    l.relHom m a b :=
  (l.relHom_iff _).mpr (Hom.grid_ext hd h)

theorem relIso_of_grid {Dom : Set Width} (hd : IsGrid J Dom) {a : F.Iso G} {b : f.Iso g}
    (h : ∀ W ∈ Dom, (l.evalLink W).relIso (m.evalLink W) (a.eval W) (b.eval W)) :
    l.relIso m a b :=
  relHom_of_grid hd h

variable [EncodeAPI] (l)

@[xfer] theorem rel_changeIdIso :
    (l.changeWidth (.id J)).relIso l F.changeIdIso f.changeIdIso :=
  relIso_of_grid (.all _) fun W _ => by
    rw [changeIdIso_eval, changeIdIso_eval]
    exact (l.evalLink W).rel_refl

@[xfer] theorem rel_changeTransIso (c : WidthAffine K I) (d : WidthAffine I J) :
    ((l.changeWidth d).changeWidth c).relIso (l.changeWidth (c.trans d))
      (F.changeTransIso c d) (f.changeTransIso c d) :=
  relIso_of_grid (.all _) fun W _ => by
    rw [changeTransIso_eval, changeTransIso_eval]
    exact (l.evalLink _).rel_refl

variable {c d : WidthAffine I J}

@[xfer] theorem rel_changeIso (ha : c.A = d.A) (ht : c.T = d.T) :
    (l.changeWidth c).relIso (l.changeWidth d) (F.changeIso ha ht) (f.changeIso ha ht) :=
  relIso_of_grid (.all _) fun W _ => by
    rw [changeIso_eval, changeIso_eval]
    exact l.rel_evalCongr _

@[xfer] theorem rel_changeMap (ha : c.A = d.A) {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) :
    (l.changeWidth c).relHom (l.changeWidth d) (F.changeMap ha hs) (f.changeMap ha hs) :=
  relHom_of_grid (.all _) fun W _ => by
    rw [changeMap_eval, changeMap_eval]
    exact l.rel_action _ _ _

@[xfer] theorem rel_shiftMap (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) :
    l.relHom (l.shift ht) (F.shiftMap ht hs) (f.shiftMap ht hs) :=
  relHom_of_grid (.all _) fun W _ => by
    rw [shiftMap_eval, shiftMap_eval]
    exact l.rel_action _ _ _

end Link
end OAI.NumberTheory.BSD.LexMod
