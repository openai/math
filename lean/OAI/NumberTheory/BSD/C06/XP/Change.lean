module

public import OAI.NumberTheory.BSD.C06.XP.Pre
public import OAI.NumberTheory.BSD.C06.XP.ChangeGeometry
import OAI.NumberTheory.BSD.C06.XP.BaseSplit

/-!
# External products and blockwise affine substitutions

`x.change a` gives a witness from blockwise changes of widths
(`a : WidthAffine.IsSum c d`, respectively
`a : WidthAffine.IsAdd c₁ c₂ d`).

This uses compatibility of the underlying chart precompositions
on *all* bundles; thus we do not need to reconstruct from a grid
or impose flatness. On valid tags, we get the expected comparison
`x.change_splitTo`. Here the key is transition in the
line-bundle frame: an equality at the raw stage (with a
frame permutation to compare the two products) remains an
equality at the stage of tags, by coherence of ratios on
block sums via purity for encoded sections.

-/

@[expose] public section

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD
open LexMod
open AG
open RankCircuits.EC (Geo)

variable {C : Stage} [C.Tensor] {E : Geo}

namespace WidthAffine

theorem bareLineIso_isPerm {s t : Scope} (c : WidthAffine s t) (E : Geo) (W : Width) :
    (c.bareLineIso E W).IsPerm := by
  -- Identity on fibers; only fiber maps matter in IsPerm.
  exact VB.Iso.IsPerm.refl (c.bareLine E W).vb

namespace IsSum

open XP

private theorem whisker {X : Space} {A B C D : VB X}
    {e : A ≃ᵥ B} {f : C ≃ᵥ D} {q : A ≃ᵥ C} {r : B ≃ᵥ D}
    (h : f.hom.comp q.hom = r.hom.comp e.hom) :
    f = q.symm.trans (e.trans r) := by
  refine VB.Iso.ext ?_
  change _ = (r.hom.comp e.hom).comp q.inv
  rw [← h, VB.Hom.assoc, q.hom_inv, VB.Hom.comp_id]

private theorem assoc {X : Space} {A B C D : VB X} (f : A ≃ᵥ B) (g : B ≃ᵥ C) (h : C ≃ᵥ D) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  VB.Iso.ext (VB.Hom.assoc ..).symm

private theorem retag {ι : Type} [Fintype ι] {s : ι → Scope} {t : Scope} [EncodeAPI]
    (h : FParts s t)
    {M M' : Line (stage E Kalg true t)}
    {L L' : ∀ i, Line (stage E Kalg true (s i))}
    {U : ∀ i, VB (stage E Kalg true (s i))} {V : VB (stage E Kalg true t)}
    (eq : M = ∑ i, (L i).pull (boxProj E t (s i)))
    (eq' : M' = ∑ i, (L' i).pull (boxProj E t (s i)))
    (r : ∀ i, stage.Rel (L i) (L' i))
    (q : stage.Rel M M')
    {e : V ≃ᵥ splitVB (fun i => boxProj E t (s i)) U}
    {u : ∀ i, U i ≃ᵥ (L i).vb} {v : V ≃ᵥ M.vb}
    (he : e.IsPerm) (hu : ∀ i, (u i).IsPerm) (hv : v.IsPerm) :
    ((v.trans q.iso.vb).symm.trans (e.trans
      (splitIso _ fun i => (u i).trans (r i).iso.vb))).IsPerm := by
  let p := fun i => boxProj E t (s i)
  let a := Line.pullPartsFrame eq
  let b := Line.pullPartsFrame eq'
  let w := fun i => (r i).iso.vb
  have hw : splitIso p (fun i => (u i).trans (w i)) =
      (splitIso p u).trans (splitIso p w) :=
    VB.Iso.ext (VB.Hom.prodTensor_comp (fun i => (w i).hom.pull (p i)) (fun i => (u i).hom.pull (p i)))
  have ha : a.iso = v.symm.trans (e.trans (splitIso p u)) :=
    a.iso_isPerm.unique (hv.symm.trans (he.trans (splitIso_isPerm p hu))) (inferInstanceAs (Subsingleton Unit))
  have hb : b.iso = q.iso.vb.symm.trans (a.iso.trans (splitIso p w)) :=
    whisker (parts_rel_square h eq eq' r q a b)
  rw [hw]
  rw [ha, assoc v.symm, assoc e, ← assoc] at hb
  rw [show (v.trans q.iso.vb).symm = q.iso.vb.symm.trans v.symm from rfl, ← hb]
  exact b.iso_isPerm

variable [stage.GradeAPI]
variable {ι : Type} [Fintype ι] {s s' : ι → Scope} {t t' : Scope}
variable {c : ∀ i, WidthAffine (s i) (s' i)} {d : WidthAffine t t'}
variable (a : WidthAffine.IsSum c d)
variable (E)
local notation "P" => (fun i => boxProj E t (s i))
local notation "P'" => (fun i => boxProj E t' (s' i))

def bareSplit :
    PreSplit P P' (fun i => (c i).bare E) (d.bare E) :=
  (PreSplit.twist _ _ P' _ _ (a.line_eq E)).comp
    (.pull _ _ _ _ P P' (fun i => (c i).sub E) (d.sub E) (a.boxProj_sub E))

theorem bareSplit_perm : (a.bareSplit E).Perm :=
  PreSplit.Perm.comp (PreSplit.perm_twist _ _ _ _ _ _) (PreSplit.perm_pull _ _ _ _ _ _ _ _ _)

def preSplit :
    PreSplit P P' (fun i => (c i).pre E) (d.pre E) :=
  (a.bareSplit E).congr (fun i => (c i).preIso E) (d.preIso E)

theorem preSplit_tag [EncodeAPI]
    {W : ι → Width} {V : Width} (hW : ∀ i, GoodWidthIn (s i) (W i)) (hv : V = ∑ i, W i)
    (e) (he : e.IsPerm) :
    ((a.preSplit E).via (fun i => .ofTag (W i)) (.ofTag V) e).IsPerm :=
  retag a.tgt (a.bareLine_eq E hW hv)
    (tagLine_eq a.tgt _ _ (fun i => (c i).wt_valid (hW i)) (a.wt_of_eq hW hv))
    (fun i => (c i).rel_tag E (W i)) (d.rel_tag E V)
    (a.bareSplit_perm E (fun i => .ofTag (W i)) (.ofTag V) e he)
    (fun i => (c i).bareLineIso_isPerm E (W i)) (d.bareLineIso_isPerm E V)

end IsSum

namespace IsAdd

open XP

private theorem via₂_perm {S S' : Bool → LexChart} {T T' : LexChart}
    {p : ∀ i, AG.Hom T.X (S i).X} {p' : ∀ i, AG.Hom T'.X (S' i).X}
    {c : ∀ i, (S i).Pre (S' i)} {d : T.Pre T'}
    (b : PreSplit p p' c d) (U : ∀ i, (S i).Obj) (V : T.Obj)
    (h : ∀ e, e.IsPerm → (b.via U V e).IsPerm)
    (e) (he : e.IsPerm) :
    (b.via₂ (U false) (U true) V e).IsPerm := by
  cases U using boolCases
  exact (h _ (he.trans (VB.prodTensorBool_isPerm _).symm)).trans (VB.prodTensorBool_isPerm _)

variable {s₁ s₁' : Scope} {s₂ s₂' : Scope} {t t' : Scope}
variable {c₁ : WidthAffine s₁ s₁'} {c₂ : WidthAffine s₂ s₂'} {d : WidthAffine t t'}
variable (a : WidthAffine.IsAdd c₁ c₂ d)
include a in
theorem bool : IsSum (s := Bool.rec s₁ s₂) (s' := Bool.rec s₁' s₂') (Bool.rec c₁ c₂) d where
  src := FParts₂.bool_iff.mpr a.src
  tgt := FParts₂.bool_iff.mpr a.tgt
  A := by rw [Fintype.sum_bool, add_comm]; exact a.A
  T := by rw [Fintype.sum_bool, add_comm]; exact a.T

variable [stage.GradeAPI] (E)

abbrev preSplit := a.bool.preSplit E

theorem preSplit_tag [EncodeAPI]
    {W₁ W₂ V : Width} (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) (hv : V = W₁ + W₂)
    (e) (he : e.IsPerm) :
    ((a.preSplit E).via₂ (.ofTag W₁) (.ofTag W₂) (.ofTag V) e).IsPerm := by
  let W : Bool → Width := Bool.rec W₁ W₂
  have hs : V = ∑ i, W i := by rw [Fintype.sum_bool, add_comm]; exact hv
  exact via₂_perm (a.bool.preSplit E) (fun i => .ofTag (W i)) (.ofTag V)
    (a.bool.preSplit_tag E (W := W) (Bool.rec hW₁ hW₂) hs) e he

end IsAdd
end WidthAffine

namespace LexMod
variable [stage.GradeAPI]

namespace XP

variable {ι : Type} [Fintype ι] {s s' : ι → Scope} {t t' : Scope}
variable {c : ∀ i, WidthAffine (s i) (s' i)} {d : WidthAffine t t'}
variable (a : WidthAffine.IsSum c d)
variable {F F' : ∀ i, LexMod (widthChart E (s' i)) C}
variable {G G' : LexMod (widthChart E t') C}
variable (x : IsBox F G)

def change : IsBox (fun i => (F i).change (c i)) (G.change d) :=
  x.pre (a.preSplit E)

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
      x.splitTo a.tgt (fun i => (c i).wt (W i)) (d.wt V) (fun i => (c i).wt_valid (hW i)) (a.wt_of_eq hW hv) := by
  rw [splitTo, change_eq_pre, pre_via]
  exact (x.splitTo_eq_via _ _ _ _ _ _ (a.preSplit_tag E hW hv _ (splitFrame E a.src W V hW hv).iso_isPerm)).symm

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
variable {F₁ F₁' : LexMod (widthChart E s₁') C} {F₂ F₂' : LexMod (widthChart E s₂') C}
variable {G G' : LexMod (widthChart E t') C}
variable (x : IsBox₂ F₁ F₂ G)

def change : IsBox₂ (F₁.change c₁) (F₂.change c₂) (G.change d) :=
  x.pre (a.preSplit E)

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
      x.splitTo a.tgt (c₁.wt W₁) (c₂.wt W₂) (d.wt V) (c₁.wt_valid hW₁) (c₂.wt_valid hW₂) (a.wt_of_eq hW₁ hW₂ hv) := by
  rw [splitTo, change_eq_pre, pre_via]
  exact (x.splitTo_eq_via _ _ _ _ _ _ _ _
    (a.preSplit_tag E hW₁ hW₂ hv _ (splitFrame E a.src W₁ W₂ V hW₁ hW₂ hv).iso_isPerm)).symm

theorem change_split
    (W₁ : Width) (W₂ : Width) (hW₁ : GoodWidthIn s₁ W₁) (hW₂ : GoodWidthIn s₂ W₂) :
    (x.change a).split a.src W₁ W₂ hW₁ hW₂ =
      x.splitTo a.tgt (c₁.wt W₁) (c₂.wt W₂) (d.wt (W₁ + W₂)) (c₁.wt_valid hW₁) (c₂.wt_valid hW₂) (a.wt hW₁ hW₂) :=
  x.change_splitTo a W₁ W₂ _ hW₁ hW₂ rfl

end XP₂

end LexMod
end OAI.NumberTheory.BSD
