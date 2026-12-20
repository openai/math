module
public import OAI.NumberTheory.BSD.C06.LexCut.Grid
public import OAI.NumberTheory.BSD.C06.LexCut.ShortHom
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
import OAI.NumberTheory.BSD.AG.Stage.SubComp

/-!
# Width changes on Lex cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage AG
open RankCircuits.EC (Geo)

variable {C : Stage}

section
variable {S T : LexChart} {F G H : LexMod T C}
variable {p : F.Hom G} {q : G.Hom H}
namespace Short

/-- Local surjectivity pulls through a precomposition cofinal on extension arrows. -/
theorem pre (h : Short p q) (r : LexChart.Pre S T)
    (he : ∀ (U : S.Obj) (V W : T.Obj) {f : (r.obj U).vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb},
      VB.SES f g → ∃ (V' W' : S.Obj) (m : U.vb ⟶ᵥ V'.vb) (n : V'.vb ⟶ᵥ W'.vb)
        (k : V.vb ⟶ᵥ (r.obj V').vb), VB.SES m n ∧ r.map U V' m = k.comp f) :
    Short (p.pre r) (q.pre r) where
  lex _ := h.lex _
  local_surj U := by
    obtain ⟨V,W,f,g,e,hf⟩ := h.local_surj (r.obj U)
    obtain ⟨V',W',m,n,k,e',hm⟩ := he U V W e
    refine ⟨V',W',m,n,e',?_⟩
    change (H.map (r.obj U) (r.obj V') (r.map _ _ m)).range ≤ (q.app (r.obj V')).range
    rw [hm, H.map_comp _ V]
    rw [Obj.Hom.range_comp]
    refine ((H.map V _ k).map_mono hf).trans ?_
    rw [← Obj.Hom.range_comp, ← q.naturality, Obj.Hom.range_comp]
    exact (q.app _).map_mono le_top

theorem preIso {r s : LexChart.Pre S T} (h : Short (p.pre r) (q.pre r)) (e : r.Iso s) :
    Short (p.pre s) (q.pre s) :=
  h.transport (F.preIso e) (G.preIso e) (H.preIso e)
    (Hom.ext fun U => (p.naturality _ _ (e.app U).hom).symm)
    (Hom.ext fun U => (q.naturality _ _ (e.app U).hom).symm)

theorem twist (h : Short p q) (L : Line T.X) :
    Short (p.pre (.twist T L)) (q.pre (.twist T L)) := by
  apply h.pre
  intro U V W f g e
  let a : V.vb ≃ᵥ (V.vb.twist (-L)).twist L :=
    ((V.vb.isoTwistTwist' (neg_add_cancel L)).trans (V.vb.isoTwistZero)).symm
  let b : (U.vb.twist L).twist (-L) ≃ᵥ U.vb :=
    (U.vb.isoTwistTwist' (add_neg_cancel L)).trans U.vb.isoTwistZero
  exact ⟨.ofVB (V.vb.twist (-L)), .ofVB (W.vb.twist (-L)), _, _, a.hom,
    LexChart.Pre.modifySES (e.twist (-L)) b (.refl _) (.refl _), rfl⟩

end Short
end

variable {E : Geo} {I J K : Scope} {A U V W T : Width}
variable {F G H : LexMod (widthChart E J) C}

theorem Short.shift [stage.GradeAPI] {p : F.Hom G} {q : G.Hom H}
    (h : Short p q) (ht : GoodWidthIn J T) :
    Short (p.shift ht) (q.shift ht) := by
  apply Short.preIso _ ((WidthAffine.shift ht).preIso E)
  rw [WidthAffine.bare, show (WidthAffine.shift ht).sub E = AG.Hom.id _ from stage.sub_projW_self]
  exact h.twist _

namespace Cut

variable (X Y : F.Cut)

@[simp] theorem evalCongr_cut (e : roundWidth J U = roundWidth J V) :
    (F.evalCongr e).cut (X.eval U) = X.eval V :=
  X.mapIso_cut _ _ _

variable [stage.GradeAPI]
variable (c : WidthAffine I J)

@[implicit_reducible] def change : (F.change c).Cut :=
  X.pre (c.pre E)

abbrev shift (ht : GoodWidthIn J T) : (F.shift ht).Cut := X.change (.shift ht)

abbrev subst (ha : RoundSubst A) (hs : A.On I J) : (F.subst ha hs).Cut :=
  X.change (.linear ha hs)

abbrev shrink (h : I ⊆ J) : (F.shrink h).Cut := X.change (.incl h)

theorem change_eval (W : Width) :
    (X.change c).eval W = X.eval (c.wt W) := rfl

theorem shift_eval (ht : GoodWidthIn J T) (W : Width) :
    (X.shift ht).eval W = X.eval (W+T) := rfl

theorem subst_eval (ha : RoundSubst A) (hs : A.On I J) (W : Width) :
    (X.subst ha hs).eval W = X.eval (pullW A W) := rfl

theorem shrink_eval (h : I ⊆ J) (W : Width) :
    (X.shrink h).eval W = X.eval (pullW (projW I) W) := rfl

@[simp] theorem shrinkEval_cut (h : I ⊆ J) (hw : GoodWidthIn I W) :
    (F.shrinkEval h hw).cut ((X.shrink h).eval W) = X.eval W :=
  X.evalCongr_cut (U := pullW (projW I) W) _

theorem change_sub : (X.change c).sub = X.sub.change c := rfl
theorem change_incl : (X.change c).incl = X.incl.change c := rfl

@[gcongr] theorem change_mono {X Y : F.Cut} (h : X ≤ Y) : X.change c ≤ Y.change c :=
  fun _ => h _

@[simp] theorem change_inf : (X ⊓ Y).change c = X.change c ⊓ Y.change c := rfl
@[simp] theorem change_top : (⊤ : F.Cut).change c = ⊤ := rfl
@[simp] theorem change_bot : (⊥ : F.Cut).change c = ⊥ := rfl

theorem change_comap (p : G.Hom F) :
    (p.comap X).change c = (p.change c).comap (X.change c) := rfl

theorem change_cut (e : F.Iso G) :
    (e.cut X).change c = (e.change c).cut (X.change c) := rfl

abbrev ChangeGood (W : Width) := X.sub.ChangeGood c W

theorem exact_change (h : X.Exact) : (X.change c).Exact := h.change c

theorem change_good (h : X.ChangeGood c W) : (X.change c).Good W :=
  h.change_good

theorem shift_good (ht : GoodWidthIn J T) (h : X.Good (W+T)) : (X.shift ht).Good W :=
  h.shift ht

theorem shrink_good (hs : I ⊆ J) (hw : GoodWidthIn I W) (h : X.Good W) :
    (X.shrink hs).Good W :=
  h.shrink hs hw

variable [stage.SetupAPI]

@[simp] theorem shift_le_iff (ht : GoodWidthIn J T) :
    X.shift ht ≤ Y.shift ht ↔ X ≤ Y := by
  refine ⟨fun h => le_of_grid (.all J) (fun W _ => ?_), change_mono _⟩
  rw [← sub_add_cancel W T]
  exact eval_mono h (W-T)

variable [EncodeAPI] [LexCogenAPI]

@[simp] theorem changeIdIso_cut :
    F.changeIdIso.cut (X.change (.id J)) = X :=
  eq_of_grid (.all _) fun W _ => by
    rw [Iso.cut_eval, F.changeIdIso_eval]
    change (Obj.Iso.refl _).cut (X.eval W) = _
    rw [Obj.Iso.cut_refl]
    rfl

@[simp] theorem changeTransIso_cut (d : WidthAffine K I) :
    (F.changeTransIso d c).cut ((X.change c).change d) = X.change (d.trans c) :=
  eq_of_grid (.all _) fun W _ => by
    rw [Iso.cut_eval, F.changeTransIso_eval]
    change (Obj.Iso.refl _).cut (X.eval (c.wt (d.wt W))) = _
    rw [Obj.Iso.cut_refl]
    rfl

variable {c} {d : WidthAffine I J}

theorem le_comap_changeMap (ha : c.A = d.A) {s : MarkVal} (hs : s ∈ marks E (d.T - c.T)) :
    X.change c ≤ (F.changeMap ha hs).comap (X.change d) :=
  le_of_grid (.all _) fun W _ => by
    rw [Hom.comap_eval, F.changeMap_eval]
    exact X.le_comap _ _ _

@[simp] theorem changeIso_cut (ha : c.A = d.A) (ht : c.T = d.T) :
    (F.changeIso ha ht).cut (X.change c) = X.change d :=
  eq_of_grid (.all _) fun W _ => by
    rw [Iso.cut_eval, F.changeIso_eval, change_eval, change_eval, evalCongr_cut]

theorem le_comap_shiftMap (ht : GoodWidthIn J T) {s : MarkVal} (hs : s ∈ marks E T) :
    X ≤ (F.shiftMap ht hs).comap (X.shift ht) :=
  le_of_grid (.all _) fun W _ => by
    rw [Hom.comap_eval, F.shiftMap_eval]
    exact X.le_comap _ _ _

@[simp] theorem changeCancelIso_cut (c : WidthAffine I J) (d : WidthAffine J I)
    (ha : d.A * c.A = projW J) (ht : pullW c.A d.T + c.T = 0) :
    (F.changeCancelIso c d ha ht).cut ((X.change c).change d) = X := by
  rw [changeCancelIso, Iso.trans_cut, Iso.trans_cut, changeTransIso_cut, changeIso_cut,
    changeIdIso_cut]

@[simp] theorem shiftCancelIso_cut (ht : GoodWidthIn J T) :
    (F.shiftCancelIso ht).cut ((X.shift ht).shift ht.neg) = X :=
  X.changeCancelIso_cut _ _ _ _

def shiftEquiv (F : LexMod (widthChart E J) C) (ht : GoodWidthIn J T) :
    F.Cut ≃o (F.shift ht).Cut where
  toFun X := X.shift ht
  invFun Z := (F.shiftCancelIso ht).cut (Z.shift ht.neg)
  left_inv X := X.shiftCancelIso_cut ht
  right_inv Z := by
    rw [le_antisymm_iff, ← shift_le_iff _ _ ht.neg, ← shift_le_iff Z _ ht.neg,
      ← le_antisymm_iff]
    exact (F.shiftCancelIso ht).cut.injective (shiftCancelIso_cut _ _)
  map_rel_iff' := shift_le_iff _ _ ht

theorem shift_good_iff (ht : GoodWidthIn J T) (W : Width) :
    (X.shift ht).Good W ↔ X.Good (W+T) :=
  X.sub.shift_good_iff ht W

theorem shift_exact_iff (ht : GoodWidthIn J T) :
    (X.shift ht).Exact ↔ X.Exact :=
  X.sub.shift_exact_iff ht

end Cut

variable [stage.GradeAPI] [stage.SetupAPI] {c : WidthAffine I J}

theorem Short.change {p : F.Hom G} {q : G.Hom H}
    (h : Short p q) (hg : F.ChangeGood c W) :
    Short (p.change c) (q.change c) :=
  Short.of_grid hg.grid fun _ hw => h.eval (ChangeGood.good hw)

section
variable [C.Full]

theorem Cut.change_sup (X Y : F.Cut) (h : (X ⊓ Y).ChangeGood c W) :
    (X ⊔ Y).change c = X.change c ⊔ Y.change c :=
  eq_of_grid h.grid fun W hw => by
    have hw' : (X ⊓ Y).ChangeGood c W := hw
    have hc : (X.change c ⊓ Y.change c).Good W := hw'.change_good
    rw [sup_eval _ _ hc, change_eval, change_eval, change_eval, sup_eval _ _ hw'.good]

theorem Hom.change_image (p : F.Hom G) (h : p.ker.ChangeGood c W) :
    p.image.change c = (p.change c).image :=
  Cut.eq_of_grid h.grid fun W hw => by
    have hw' : p.ker.ChangeGood c W := hw
    have hc : (p.change c).ker.Good W := hw'.change_good
    rw [image_eval _ hc, Cut.change_eval, image_eval _ hw'.good]
    rfl

theorem Hom.change_map (p : F.Hom G) (X : F.Cut) (h : (X ⊓ p.ker).ChangeGood c W) :
    (p.map X).change c = (p.change c).map (X.change c) :=
  Cut.eq_of_grid h.grid fun W hw => by
    have hw' : (X ⊓ p.ker).ChangeGood c W := hw
    have hc : (X.change c ⊓ (p.change c).ker).Good W := hw'.change_good
    rw [map_eval _ _ hc, Cut.change_eval, map_eval _ _ hw'.good]
    rfl

end
end OAI.NumberTheory.BSD.LexMod
