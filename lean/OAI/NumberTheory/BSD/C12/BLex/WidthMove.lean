module

public import OAI.NumberTheory.BSD.C12.BLex.WidthChange
public import OAI.NumberTheory.BSD.C12.BLex.Cogen
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove

/-!
# Width grids and moves at bundle level

Mirrors `OAI.NumberTheory.BSD.C06.Lex.WidthGrid`, `OAI.NumberTheory.BSD.C06.Lex.WidthMove`.

* Propagation of goodness.
* `Hom.ofGrid` etc.
* `F.ChangeGood`.
* `F.changeIdIso`, `changeTransIso`, `changeIso`, `changeMap`, `shiftMap`.
* Reflection of goodness etc. under invertible changes.
-/

-- For performance of Module Kalg synthesis.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG
open AC

open scoped ComplexOrder

section grids

variable {E : Geo} {J : Scope} {W V : Width} {D : Set Width} {C : AC}

section
variable [stage.GradeAPI] [stage.SetupAPI]

variable [LexSiteAPI] (F : BLex (widthChart E J) C)

theorem exact_of_grid (h : IsGrid J D)
    (back : ∀ W ∈ D, ∀ i ∈ J, W - 2 • i.sq ∈ D)
    (ha : ∀ W ∈ D, F.IsAcyclic W) :
    F.Exact :=
  F.over.exact_of_grid h back ha

theorem exact_of_width (h : ∀ W, GoodWidthIn J W → F.IsAcyclic W) : F.Exact :=
  F.over.exact_of_width h

theorem exact_of_good (h : ∀ W, GoodWidthIn J W → F.Good W) : F.Exact :=
  F.over.exact_of_good h

end

section
variable [stage.GradeAPI] [stage.PDDAPI]

variable [LexSiteAPI] {F : BLex (widthChart E J) C}

theorem Good.of_pdd (h : F.Good W) (hv : GoodWidthIn J V) (hp : PDD J (V-W)) :
    F.Good V :=
  LexMod.Good.of_pdd h.over hv hp

theorem Good.add_pdd (h : F.Good W) (hv : GoodWidthIn J V) (hp : PDD J V) :
    F.Good (W+V) :=
  LexMod.Good.add_pdd h.over hv hp

theorem Good.of_pd (h : F.Good W) (hv : GoodWidthIn J V) (hp : (V-W).PD J) :
    F.Good V :=
  LexMod.Good.of_pd h.over hv hp

theorem Good.add_pd (h : F.Good W) (hv : GoodWidthIn J V) (hp : V.PD J) :
    F.Good (W+V) :=
  LexMod.Good.add_pd h.over hv hp

variable (F)

theorem goodPD_of_diagonal
    (h : ∀ W, DiagonalWidthIn J W → W.PD J → F.IsAcyclic W) :
    F.GoodPD :=
  F.over.goodPD_of_diagonal h

theorem goodPD_of_zero (h : F.Good 0) : F.GoodPD :=
  F.over.goodPD_of_zero h

end

open Filter

section
variable [LexSiteAPI] [stage.GradeAPI] [stage.PDDAPI] {F : BLex (widthChart E J) C}

theorem HasGood.exists_grid (h : F.HasGood) (hd : IsGrid J D) :
    ∃ W ∈ D, F.Good W :=
  LexMod.HasGood.exists_grid h.over hd

theorem HasGood.grid (h : F.HasGood) (hd : IsGrid J D) :
    IsGrid J {W | W ∈ D ∧ F.Good W} :=
  LexMod.HasGood.grid h.over hd

theorem HasGood.exists_common {C' : AC} {G : BLex (widthChart E J) C'}
    (h : F.HasGood) (g : G.HasGood) :
    ∃ W, F.Good W ∧ G.Good W :=
  LexMod.HasGood.exists_common h.over g.over

theorem HasGood.eventually_add_nsmul (h : F.HasGood)
    (hw : GoodWidthIn J W) (hv : GoodWidthIn J V) (hp : V.PD J) :
    ∀ᶠ n : ℕ in atTop, F.Good (W + n • V) :=
  LexMod.HasGood.eventually_add_nsmul h.over hw hv hp

end

variable {I : Type*}

/-! ## Construction and detection of transformations -/

variable [LexCogenAPI]
variable {F G : BLex (widthChart E J) C}
variable (w : I → Width) (hc : LexMod.Cogen (fun i => widthTag E J (w i)))

namespace Hom

include hc in
theorem probe_ext {t t' : F.Hom G} (h : ∀ i, t.eval (w i) = t'.eval (w i)) : t = t' :=
  cogen_ext _ hc h

section
variable [stage.GradeAPI] [stage.SetupAPI]

theorem grid_ext (hd : IsGrid J D) {t t' : F.Hom G}
    (h : ∀ W ∈ D, t.eval W = t'.eval W) : t = t' :=
  cogen_ext _ (hd.cogen E) fun i => h _ i.property

theorem eval_valid_ext {t t' : F.Hom G}
    (h : ∀ W, GoodWidthIn J W → t.eval W = t'.eval W) : t = t' :=
  grid_ext (.all J) h

theorem eval_ext {t t' : F.Hom G} (h : ∀ W, t.eval W = t'.eval W) : t = t' :=
  eval_valid_ext fun W _ => h W

end

variable [EncodeAPI]

section

variable (p : ∀ i, F.eval (w i) ⟶ᵦ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ tagMarks E J (w i) (w j),
  (p j).comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i))

def ofProbes : F.Hom G :=
  F.extendHom G _ hc p fun i j f => by
    have h := hp i j _ (encodeHom_mem_tag f)
    rwa [act_encodeHom, act_encodeHom] at h

@[simp] theorem ofProbes_over :
    (ofProbes w hc p hp).over = LexMod.Hom.ofProbes w hc (fun i => (p i).obj)
          (fun i j s hs => congrArg Bundle.Hom.obj (hp i j s hs)) := rfl
@[simp] theorem ofProbes_gen :
    (ofProbes w hc p hp).gen = LexMod.Hom.ofProbes w hc (fun i => (p i).fiber)
          (fun i j s hs => congrArg Bundle.Hom.fiber (hp i j s hs)) := rfl

theorem ofProbes_eval (i : I) :
    (ofProbes w hc p hp).eval (w i) = p i := by
  rw [ofProbes, eval, extendHom_app]

end

variable [stage.GradeAPI]

section
variable (hw : ∀ i, GoodWidthIn J (w i))
variable (p : ∀ i, F.eval (w i) ⟶ᵦ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ marks E (w j - w i),
  (p j).comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i))

def ofValidProbes : F.Hom G :=
  ofProbes w hc p fun i j s hs => hp i j s (by rwa [← tagMarks_eq E (hw i) (hw j)])

@[simp] theorem ofValidProbes_over :
    (ofValidProbes w hc hw p hp).over = LexMod.Hom.ofValidProbes w hc hw (fun i => (p i).obj)
          (fun i j s hs => congrArg Bundle.Hom.obj (hp i j s hs)) := rfl
@[simp] theorem ofValidProbes_gen :
    (ofValidProbes w hc hw p hp).gen = LexMod.Hom.ofValidProbes w hc hw (fun i => (p i).fiber)
          (fun i j s hs => congrArg Bundle.Hom.fiber (hp i j s hs)) := rfl

theorem ofValidProbes_eval (i : I) :
    (ofValidProbes w hc hw p hp).eval (w i) = p i := by
  rw [ofValidProbes, ofProbes_eval]

end

variable [stage.SetupAPI]

section
variable (hd : IsGrid J D) (p : ∀ W ∈ D, F.eval W ⟶ᵦ G.eval W)
variable (hp : ∀ U, ∀ hu : U ∈ D, ∀ V, ∀ hv : V ∈ D, ∀ s ∈ marks E (V-U),
  (p V hv).comp (F.act U V s) = (G.act U V s).comp (p U hu))

def ofGrid : F.Hom G :=
  ofValidProbes (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property)

@[simp] theorem ofGrid_over :
    (ofGrid hd p hp).over = LexMod.Hom.ofGrid hd (fun W h => (p W h).obj)
          (fun U h V k s hs => congrArg Bundle.Hom.obj (hp U h V k s hs)) := rfl
@[simp] theorem ofGrid_gen :
    (ofGrid hd p hp).gen = LexMod.Hom.ofGrid hd (fun W h => (p W h).fiber)
          (fun U h V k s hs => congrArg Bundle.Hom.fiber (hp U h V k s hs)) := rfl

theorem ofGrid_eval (hw : W ∈ D) :
    (ofGrid hd p hp).eval W = p W hw := by
  rw [ofGrid]
  exact ofValidProbes_eval (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property) ⟨W,hw⟩

end

section
variable (p : ∀ W, GoodWidthIn J W → (F.eval W ⟶ᵦ G.eval W))
variable (hp : ∀ U hu V hv, ∀ s ∈ marks E (V-U),
  (p V hv).comp (F.act U V s) = (G.act U V s).comp (p U hu))

def ofValid : F.Hom G :=
  ofGrid (.all J) p hp

@[simp] theorem ofValid_over :
    (ofValid p hp).over = LexMod.Hom.ofValid (fun W h => (p W h).obj)
          (fun U h V k s hs => congrArg Bundle.Hom.obj (hp U h V k s hs)) := rfl
@[simp] theorem ofValid_gen :
    (ofValid p hp).gen = LexMod.Hom.ofValid (fun W h => (p W h).fiber)
          (fun U h V k s hs => congrArg Bundle.Hom.fiber (hp U h V k s hs)) := rfl

theorem ofValid_eval (hw : GoodWidthIn J W) :
    (ofValid p hp).eval W = p W hw :=
  ofGrid_eval (.all J) p hp hw

end

section
variable (p : ∀ W, F.eval W ⟶ᵦ G.eval W)
variable (hp : ∀ U V, ∀ s ∈ tagMarks E J U V,
  (p V).comp (F.act U V s) = (G.act U V s).comp (p U))

def ofTags : F.Hom G :=
  ofProbes (fun W => W) (LexMod.cogen_tags E J) p hp

@[simp] theorem ofTags_over :
    (ofTags p hp).over = LexMod.Hom.ofTags (fun i => (p i).obj)
          (fun i j s hs => congrArg Bundle.Hom.obj (hp i j s hs)) := rfl
@[simp] theorem ofTags_gen :
    (ofTags p hp).gen = LexMod.Hom.ofTags (fun i => (p i).fiber)
          (fun i j s hs => congrArg Bundle.Hom.fiber (hp i j s hs)) := rfl

theorem ofTags_eval (W : Width) :
    (ofTags p hp).eval W = p W :=
  ofProbes_eval (fun W => W) (LexMod.cogen_tags E J) p hp W

end
end Hom

namespace Iso

include hc in
theorem probe_ext {t t' : F.Iso G} (h : ∀ i, t.eval (w i) = t'.eval (w i)) : t = t' :=
  cogen_ext _ hc h

section
variable [stage.GradeAPI] [stage.SetupAPI]

theorem grid_ext (hd : IsGrid J D) {t t' : F.Iso G}
    (h : ∀ W ∈ D, t.eval W = t'.eval W) : t = t' :=
  cogen_ext _ (hd.cogen E) fun i => h _ i.property

theorem eval_valid_ext {t t' : F.Iso G}
    (h : ∀ W, GoodWidthIn J W → t.eval W = t'.eval W) : t = t' :=
  grid_ext (.all J) h

theorem eval_ext {t t' : F.Iso G} (h : ∀ W, t.eval W = t'.eval W) : t = t' :=
  eval_valid_ext fun W _ => h W

end

variable [EncodeAPI]

section

variable (p : ∀ i, F.eval (w i) ≅ᵦ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ tagMarks E J (w i) (w j),
  (p j).hom.comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i).hom)

def ofProbes : F.Iso G :=
  F.extendIso G _ hc p fun i j f => by
    have h := hp i j _ (encodeHom_mem_tag f)
    rwa [act_encodeHom, act_encodeHom] at h

@[simp] theorem ofProbes_over :
    (ofProbes w hc p hp).over = LexMod.Iso.ofProbes w hc (fun i => (p i).obj)
          (fun i j s hs => congrArg Bundle.Hom.obj (hp i j s hs)) := rfl
@[simp] theorem ofProbes_gen :
    (ofProbes w hc p hp).gen = LexMod.Iso.ofProbes w hc (fun i => (p i).fiber)
          (fun i j s hs => congrArg Bundle.Hom.fiber (hp i j s hs)) := rfl

theorem ofProbes_eval (i : I) :
    (ofProbes w hc p hp).eval (w i) = p i := by
  rw [ofProbes, eval, extendIso_app]

end

variable [stage.GradeAPI]

section
variable (hw : ∀ i, GoodWidthIn J (w i))
variable (p : ∀ i, F.eval (w i) ≅ᵦ G.eval (w i))
variable (hp : ∀ i j, ∀ s ∈ marks E (w j - w i),
  (p j).hom.comp (F.act (w i) (w j) s) = (G.act (w i) (w j) s).comp (p i).hom)

def ofValidProbes : F.Iso G :=
  ofProbes w hc p fun i j s hs => hp i j s (by rwa [← tagMarks_eq E (hw i) (hw j)])

@[simp] theorem ofValidProbes_over :
    (ofValidProbes w hc hw p hp).over = LexMod.Iso.ofValidProbes w hc hw (fun i => (p i).obj)
          (fun i j s hs => congrArg Bundle.Hom.obj (hp i j s hs)) := rfl
@[simp] theorem ofValidProbes_gen :
    (ofValidProbes w hc hw p hp).gen = LexMod.Iso.ofValidProbes w hc hw (fun i => (p i).fiber)
          (fun i j s hs => congrArg Bundle.Hom.fiber (hp i j s hs)) := rfl

theorem ofValidProbes_eval (i : I) :
    (ofValidProbes w hc hw p hp).eval (w i) = p i := by
  rw [ofValidProbes, ofProbes_eval]

end

variable [stage.SetupAPI]

section
variable (hd : IsGrid J D) (p : ∀ W ∈ D, F.eval W ≅ᵦ G.eval W)
variable (hp : ∀ U, ∀ hu : U ∈ D, ∀ V, ∀ hv : V ∈ D, ∀ s ∈ marks E (V-U),
  (p V hv).hom.comp (F.act U V s) = (G.act U V s).comp (p U hu).hom)

def ofGrid : F.Iso G :=
  ofValidProbes (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property)

@[simp] theorem ofGrid_over :
    (ofGrid hd p hp).over = LexMod.Iso.ofGrid hd (fun W h => (p W h).obj)
          (fun U h V k s hs => congrArg Bundle.Hom.obj (hp U h V k s hs)) := rfl
@[simp] theorem ofGrid_gen :
    (ofGrid hd p hp).gen = LexMod.Iso.ofGrid hd (fun W h => (p W h).fiber)
          (fun U h V k s hs => congrArg Bundle.Hom.fiber (hp U h V k s hs)) := rfl

theorem ofGrid_eval (hw : W ∈ D) :
    (ofGrid hd p hp).eval W = p W hw := by
  rw [ofGrid]
  exact ofValidProbes_eval (fun i : D => i) (hd.cogen E) (fun i => hd.valid i.property)
    (fun i => p i i.property) (fun i j => hp i i.property j j.property) ⟨W,hw⟩

end

section
variable (p : ∀ W, GoodWidthIn J W → (F.eval W ≅ᵦ G.eval W))
variable (hp : ∀ U hu V hv, ∀ s ∈ marks E (V-U),
  (p V hv).hom.comp (F.act U V s) = (G.act U V s).comp (p U hu).hom)

def ofValid : F.Iso G :=
  ofGrid (.all J) p hp

@[simp] theorem ofValid_over :
    (ofValid p hp).over = LexMod.Iso.ofValid (fun W h => (p W h).obj)
          (fun U h V k s hs => congrArg Bundle.Hom.obj (hp U h V k s hs)) := rfl
@[simp] theorem ofValid_gen :
    (ofValid p hp).gen = LexMod.Iso.ofValid (fun W h => (p W h).fiber)
          (fun U h V k s hs => congrArg Bundle.Hom.fiber (hp U h V k s hs)) := rfl

theorem ofValid_eval (hw : GoodWidthIn J W) :
    (ofValid p hp).eval W = p W hw :=
  ofGrid_eval (.all J) p hp hw

end

section
variable (p : ∀ W, F.eval W ≅ᵦ G.eval W)
variable (hp : ∀ U V, ∀ s ∈ tagMarks E J U V,
  (p V).hom.comp (F.act U V s) = (G.act U V s).comp (p U).hom)

def ofTags : F.Iso G :=
  ofProbes (fun W => W) (LexMod.cogen_tags E J) p hp

@[simp] theorem ofTags_over :
    (ofTags p hp).over = LexMod.Iso.ofTags (fun i => (p i).obj)
          (fun i j s hs => congrArg Bundle.Hom.obj (hp i j s hs)) := rfl
@[simp] theorem ofTags_gen :
    (ofTags p hp).gen = LexMod.Iso.ofTags (fun i => (p i).fiber)
          (fun i j s hs => congrArg Bundle.Hom.fiber (hp i j s hs)) := rfl

theorem ofTags_eval (W : Width) :
    (ofTags p hp).eval W = p W :=
  ofProbes_eval (fun W => W) (LexMod.cogen_tags E J) p hp W

end
end Iso

end grids

/-! ## Goodness of affine changes -/

variable {E : Geo} {C : AC}
variable {I J K : Scope} {U V W T : Width}

abbrev ChangeGood (F : BLex (widthChart E J) C)
    (c : WidthAffine I J) (W : Width) : Prop :=
  F.over.ChangeGood c W

section

variable {F : BLex (widthChart E J) C} {c : WidthAffine I J}

theorem ChangeGood.over (h : F.ChangeGood c W) : F.over.ChangeGood c W := h

theorem ChangeGood.valid (h : F.ChangeGood c W) : GoodWidthIn I W :=
  h.over.valid

theorem ChangeGood.good_add (h : F.ChangeGood c W) {D} (hd : DiagonalWidthIn I D) :
    F.Good (c.wt (W + D)) :=
  h.over.good_add hd

theorem ChangeGood.gen (h : F.ChangeGood c W) : F.gen.ChangeGood c W :=
  ⟨h.valid, fun hd => (ChangeGood.good_add h hd).gen⟩

theorem ChangeGood.good (h : F.ChangeGood c W) : F.Good (c.wt W) :=
  LexMod.ChangeGood.good h.over

theorem ChangeGood.change_good [stage.GradeAPI] (h : F.ChangeGood c W) :
    (F.change c).Good W :=
  LexMod.ChangeGood.change_good h.over

theorem ChangeGood.add_diag (h : F.ChangeGood c W) (d : DiagonalWidthIn I U) :
    F.ChangeGood c (W+U) :=
  LexMod.ChangeGood.add_diag h.over d

theorem ChangeGood.hasGood (h : F.ChangeGood c W) : F.HasGood :=
  LexMod.ChangeGood.hasGood h.over

theorem ChangeGood.grid (h : F.ChangeGood c W) : IsGrid I {W | F.ChangeGood c W} :=
  LexMod.ChangeGood.grid h.over

theorem Iso.changeGood {G : BLex (widthChart E J) C} (e : F.Iso G)
    (h : F.ChangeGood c W) :
    G.ChangeGood c W :=
  LexMod.Iso.changeGood e.over h.over

variable (c)

theorem Exact.changeGood (h : F.Exact) (hw : GoodWidthIn I W) : F.ChangeGood c W :=
  LexMod.Exact.changeGood c h.over hw

theorem Good.changeGood_diag (hw : GoodWidthIn I W) (h : F.Good (c.wt W))
    (m : ∀ U, DiagonalWidthIn I U → DiagonalWidthIn J (pullW c.A U)) :
    F.ChangeGood c W :=
  LexMod.Good.changeGood_diag c hw h.over m

theorem Good.changeGood_shift (ht : GoodWidthIn J T) (h : F.Good (W+T)) :
    F.ChangeGood (.shift ht) W :=
  LexMod.Good.changeGood_shift ht h.over

theorem Good.changeGood_id (h : F.Good W) : F.ChangeGood (.id J) W :=
  LexMod.Good.changeGood_id h.over

theorem Good.changeGood_shrink (hs : I ⊆ J) (hw : GoodWidthIn I W) (h : F.Good W) :
    F.ChangeGood (.incl hs) W :=
  LexMod.Good.changeGood_shrink hs hw h.over

theorem GoodPD.changeGood (h : F.GoodPD) (hw : GoodWidthIn I W)
    (hp : (c.wt W).PD J) :
    F.ChangeGood c W :=
  LexMod.GoodPD.changeGood c h.over hw hp

variable [stage.GradeAPI] [LexSiteAPI]

theorem good_of_positive_image
    (hw : GoodWidthIn I W)
    (hp : (tagLine E I W).vb.Positive (fun U : {U // F.Good (c.wt U)} => tagLine E I U)) :
    F.Good (c.wt W) :=
  LexMod.good_of_positive_image (F := F.over) c hw hp

variable [stage.PDDAPI]

theorem Good.changeGood_of_pdd (hw : GoodWidthIn I W) (h : F.Good V)
    (hp : PDD J (c.wt W - V)) :
    F.ChangeGood c W :=
  LexMod.Good.changeGood_of_pdd c hw h.over hp

variable {c}

theorem ChangeGood.of_pdd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : PDD I (V-W)) :
    F.ChangeGood c V :=
  LexMod.ChangeGood.of_pdd h.over hv hp

theorem ChangeGood.of_pd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : (V-W).PD I) :
    F.ChangeGood c V :=
  LexMod.ChangeGood.of_pd h.over hv hp

theorem ChangeGood.add_pdd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : PDD I V) :
    F.ChangeGood c (W+V) :=
  LexMod.ChangeGood.add_pdd h.over hv hp

theorem ChangeGood.add_pd (h : F.ChangeGood c W)
    (hv : GoodWidthIn I V) (hp : V.PD I) :
    F.ChangeGood c (W+V) :=
  LexMod.ChangeGood.add_pd h.over hv hp

end

/-! ## Coherence isomorphisms -/

section
variable {F G H : BLex (widthChart E J) C}

theorem Hom.comp_eval (g : G.Hom H) (f : F.Hom G) (W : Width) :
    (g.comp f).eval W = (g.eval W).comp (f.eval W) := rfl

theorem Iso.trans_eval (f : F.Iso G) (g : G.Iso H) (W : Width) :
    (f.trans g).eval W = (f.eval W).trans (g.eval W) := rfl

theorem Iso.hom_eval (e : F.Iso G) (W : Width) : e.hom.eval W = (e.eval W).hom := rfl

theorem Iso.symm_eval (e : F.Iso G) (W : Width) : e.symm.eval W = (e.eval W).symm := rfl

end

variable [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
variable (F : BLex (widthChart E J) C)

def changeIdIso : (F.change (.id J)).Iso F :=
  Iso.ofTags (fun W => .refl (F.eval W)) fun U V s _ => by
    rw [F.change_act_of_proj _ rfl]
    rfl

@[simp] theorem changeIdIso_over : F.changeIdIso.over = F.over.changeIdIso := rfl
@[simp] theorem changeIdIso_gen : F.changeIdIso.gen = F.gen.changeIdIso := rfl

theorem changeIdIso_eval (W : Width) :
    F.changeIdIso.eval W = .refl (F.eval W) := by
  rw [changeIdIso, Iso.ofTags_eval]

def changeTransIso (c : WidthAffine K I) (d : WidthAffine I J) :
    ((F.change d).change c).Iso (F.change (c.trans d)) :=
  Iso.ofTags (fun W => .refl (F.eval (d.wt (c.wt W)))) fun U V s hs => by
    rw [change_act_tag _ _ hs, F.change_act_tag d (c.pullM_mem_tag hs),
      F.change_act_tag _ hs, pullM_pullM c.subst.toRatBlock d.subst.toRatBlock]
    rfl

@[simp] theorem changeTransIso_over (c : WidthAffine K I) (d : WidthAffine I J) :
    (F.changeTransIso c d).over = F.over.changeTransIso c d := rfl
@[simp] theorem changeTransIso_gen (c : WidthAffine K I) (d : WidthAffine I J) :
    (F.changeTransIso c d).gen = F.gen.changeTransIso c d := rfl

theorem changeTransIso_eval (c : WidthAffine K I) (d : WidthAffine I J) (W : Width) :
    (F.changeTransIso c d).eval W = .refl (F.eval (d.wt (c.wt W))) := by
  rw [changeTransIso, Iso.ofTags_eval]

section

variable {c d : WidthAffine I J} (ha : c.A = d.A)

omit [stage.SetupAPI] [LexCogenAPI] in
include ha in
theorem natural_act (s : MarkVal) (U V : Width) (t : MarkVal)
    (ht : t ∈ tagMarks E I U V)
    (hu : s ∈ tagMarks E J (c.wt U) (d.wt U)) (hv : s ∈ tagMarks E J (c.wt V) (d.wt V)) :
    (F.act (c.wt V) (d.wt V) s).comp ((F.change c).act U V t) =
      ((F.change d).act U V t).comp (F.act (c.wt U) (d.wt U) s) :=
  Bundle.Hom.ext (F.over.natural_act ha s U V t ht hu hv)

def changeMap {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) :
    (F.change c).Hom (F.change d) :=
  Hom.ofTags (fun W => F.act (c.wt W) (d.wt W) s) fun _ _ _ ht =>
    F.natural_act ha _ _ _ _ ht
      (by rwa [LexMod.tagMarks_change ha]) (by rwa [LexMod.tagMarks_change ha])

@[simp] theorem changeMap_over {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) :
    (F.changeMap ha hs).over = F.over.changeMap ha hs := rfl
@[simp] theorem changeMap_gen {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) :
    (F.changeMap ha hs).gen = F.gen.changeMap ha hs := rfl

theorem changeMap_eval {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) (W : Width) :
    (F.changeMap ha hs).eval W = F.act (c.wt W) (d.wt W) s := by
  rw [changeMap, Hom.ofTags_eval]

def changeIso (ht : c.T = d.T) : (F.change c).Iso (F.change d) :=
  Iso.ofTags (fun W => F.evalCongr (LexMod.round_change ha ht W)) fun U V _ hs => by
    rw [F.change_act_tag _ hs, F.change_act_tag _ hs, evalCongr_hom, evalCongr_hom,
      F.act_one_comp _ (LexMod.round_change ha ht V), F.act_comp_one _ (LexMod.round_change ha ht U), ha]

@[simp] theorem changeIso_over (ht : c.T = d.T) :
    (F.changeIso ha ht).over = F.over.changeIso ha ht := rfl
@[simp] theorem changeIso_gen (ht : c.T = d.T) : (F.changeIso ha ht).gen = F.gen.changeIso ha ht := rfl

theorem changeIso_eval (ht : c.T = d.T) (W : Width) :
    (F.changeIso ha ht).eval W = F.evalCongr (LexMod.round_change ha ht W) := by
  rw [changeIso, Iso.ofTags_eval]

end

def shiftMap (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) :
    F.Hom (F.shift ht) :=
  (F.changeMap (c := .id J) (d := .shift ht) (s := s) rfl (by simpa)).comp F.changeIdIso.symm.hom

@[simp] theorem shiftMap_over (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) :
    (F.shiftMap ht hs).over = F.over.shiftMap ht hs := rfl
@[simp] theorem shiftMap_gen (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) :
    (F.shiftMap ht hs).gen = F.gen.shiftMap ht hs := rfl

theorem shiftMap_eval (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) (W : Width) :
    (F.shiftMap ht hs).eval W = F.act W (W+T) s :=
  Bundle.Hom.ext (F.over.shiftMap_eval ht hs W)

/-! ## Reflection -/

section

-- c : I → J and d : J → I; apply F.change c then .change d.
variable (c : WidthAffine I J) (d : WidthAffine J I)
variable (ha : d.A * c.A = projW J) (ht : pullW c.A d.T + c.T = 0)

def changeCancelIso : ((F.change c).change d).Iso F :=
  (F.changeTransIso d c).trans
    ((F.changeIso (c := d.trans c) (d := .id J) ha ht).trans F.changeIdIso)

@[simp] theorem changeCancelIso_over :
    (F.changeCancelIso c d ha ht).over = F.over.changeCancelIso c d ha ht := rfl
@[simp] theorem changeCancelIso_gen :
    (F.changeCancelIso c d ha ht).gen = F.gen.changeCancelIso c d ha ht := rfl

include ha ht

theorem exact_change_iff : (F.change c).Exact ↔ F.Exact :=
  F.over.exact_change_iff c d ha ht

theorem isAcyclic_of_change {W : Width} (h : (F.change c).IsAcyclic (d.wt W)) :
    F.IsAcyclic W :=
  F.over.isAcyclic_of_change c d ha ht h

theorem good_of_change {W : Width} (hw : GoodWidthIn J W)
    (h : (F.change c).Good (d.wt W))
    (m : ∀ U, DiagonalWidthIn J U → DiagonalWidthIn I (pullW d.A U)) :
    F.Good W :=
  F.over.good_of_change c d ha ht hw h m

end

section

variable (ht : GoodWidthIn J T)

def shiftCancelIso : ((F.shift ht).shift ht.neg).Iso F :=
  F.changeCancelIso (.shift ht) (.shift ht.neg)
    (FMat.proj_mul_self J) (by
      rw [WidthAffine.shift_A, WidthAffine.shift_T, WidthAffine.shift_T,
        ht.neg.2.pullW_proj, neg_add_cancel])

@[simp] theorem shiftCancelIso_over : (F.shiftCancelIso ht).over = F.over.shiftCancelIso ht := rfl
@[simp] theorem shiftCancelIso_gen : (F.shiftCancelIso ht).gen = F.gen.shiftCancelIso ht := rfl

theorem shift_exact_iff : (F.shift ht).Exact ↔ F.Exact :=
  F.over.shift_exact_iff ht

theorem shift_isAcyclic_iff (W : Width) :
    (F.shift ht).IsAcyclic W ↔ F.IsAcyclic (W+T) :=
  F.over.shift_isAcyclic_iff ht W

theorem shift_good_iff (W : Width) :
    (F.shift ht).Good W ↔ F.Good (W+T) :=
  F.over.shift_good_iff ht W

theorem shift_hasGood_iff :
    (F.shift ht).HasGood ↔ F.HasGood :=
  F.over.shift_hasGood_iff ht

end

end OAI.NumberTheory.BSD.BLex
