module
public import OAI.NumberTheory.BSD.C06.LexCut.Red
public import OAI.NumberTheory.BSD.C06.LexCut.Width

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR AG
open RankCircuits.EC (Geo)

variable {E : Geo} {J : Scope} {A : AC} [A.Tensor]
variable (F : BLex (widthChart E J) A) (P : A.Point)

namespace BLex

abbrev compareEval (W : Width) :
    P.obj (F.obj (.ofTag W)) ⟶ₒ (F.red P).eval W := F.compare P _

abbrev evalSpec (X : F.gen.Cut) (W : Width) : ((F.red P).eval W).Cut :=
  F.atSpec P X (.ofTag W)

/-- Specialization relation on a good domain. -/
protected structure Specializes (X : F.gen.Cut) (Y : (F.red P).Cut) (W : Width) : Prop where
  good : F.over.Good W
  good_gen : X.Good W
  good_red : Y.Good W
  diag : ∀ {D}, DiagonalWidthIn J D → F.evalSpec P X (W + D) = Y.eval (W + D)

/-- Clean specialization: the `specCut` is good here and has the right values. -/
abbrev Clean (X : F.gen.Cut) (W : Width) : Prop :=
  F.Specializes P X (F.specCut P X) W

variable {W : Width}

theorem specializes_bot (h : F.over.Good W) : F.Specializes P ⊥ ⊥ W :=
  ⟨h, LexMod.Cut.bot_good.mpr h.valid, LexMod.Cut.bot_good.mpr h.valid,
    fun _ => F.atSpec_bot P _⟩

theorem clean_bot (h : F.over.Good W) : F.Clean P ⊥ W := by
  rw [Clean, specCut_bot]; exact F.specializes_bot P h

theorem specializes_genPoint {X : F.gen.Cut} (h : F.over.Good W) (hx : X.Good W) :
    F.Specializes A.genPoint X (F.genRedIso.cut X) W :=
  ⟨h, hx, (F.genRedIso.cut_good _).mpr hx, fun _ => F.atSpec_genPoint X _⟩

theorem clean_genPoint {X : F.gen.Cut} (h : F.over.Good W) (hx : X.Good W) :
    F.Clean A.genPoint X W := by
  rw [Clean, specCut_genPoint]; exact F.specializes_genPoint h hx

namespace Specializes

variable {F P} {X : F.gen.Cut} {Y : (F.red P).Cut}

theorem valid (h : F.Specializes P X Y W) : GoodWidthIn J W := h.good.valid

theorem eval (h : F.Specializes P X Y W) : F.evalSpec P X W = Y.eval W := by
  have k := h.diag .zero
  rw [add_zero] at k
  exact k

theorem add_diag (h : F.Specializes P X Y W) {D} (d : DiagonalWidthIn J D) :
    F.Specializes P X Y (W + D) :=
  ⟨h.good.add_diag d, h.good_gen.add_diag d, h.good_red.add_diag d,
    fun d' => by rw [add_assoc]; exact h.diag (d.add d')⟩

end Specializes

end BLex

/-- Point reduction and propagation. -/
class LexRedAPI : Prop where
  good : ∀ {E : Geo} {J : Scope} {A : AC} [A.Tensor]
    (F : BLex (widthChart E J) A) (P : A.Point) {W}, F.over.Good W →
    F.CanRed P ∧ (F.red P).Good W
  specCut_eq : ∀ {E : Geo} {J : Scope} {A : AC} [A.Tensor]
    (F : BLex (widthChart E J) A) (P : A.Point)
    {X : F.gen.Cut} {Y : (F.red P).Cut} {W : Width},
    GoodWidthIn J W →
    (∀ {D}, DiagonalWidthIn J D → F.evalSpec P X (W+D) = Y.eval (W+D)) →
    F.specCut P X = Y
  propagate : ∀ {E : Geo} {J : Scope} {A : AC} [A.Tensor]
    (F : BLex (widthChart E J) A) (P : A.Point)
    {X : F.gen.Cut} {Y : (F.red P).Cut} {W : Width},
    F.CanRed P → GoodWidthIn J W →
    (∀ {D}, DiagonalWidthIn J D → F.evalSpec P X (W+D) = Y.eval (W+D)) →
    ∀ U : (widthChart E J).Obj, Y.Acyclic U.vb →
    X.Acyclic U.vb ∧ F.atSpec P X U = Y.obj U

namespace BLex

variable [LexRedAPI] {W : Width}

theorem canRed (h : F.over.Good W) : F.CanRed P := (LexRedAPI.good F P h).1

theorem good_red (h : F.over.Good W) : (F.red P).Good W := (LexRedAPI.good F P h).2

/-- Comparison iso on good widths. -/
def compareIso (h : F.over.Good W) :
    P.obj (F.obj (.ofTag W)) ≅ₒ (F.red P).eval W :=
  (F.canRed P h).iso (.ofTag W) h.isAcyclic

@[simp] theorem compareIso_hom (h : F.over.Good W) :
    (F.compareIso P h).hom = F.compareEval P W := rfl

theorem compareEval_bijective (h : F.over.Good W) :
    Function.Bijective (F.compareEval P W) := (F.compareIso P h).bijective

theorem vol_red_eval (h : F.over.Good W) :
    ((F.red P).eval W).vol = (F.gen.eval W).vol :=
  (F.canRed P h).vol _ h.isAcyclic

theorem len_evalSpec (h : F.over.Good W) (X : F.gen.Cut) :
    len (F.evalSpec P X W) = len (X.eval W) :=
  (F.canRed P h).len_atSpec X _

theorem compareIso_cut (h : F.over.Good W) (X : F.gen.Cut) :
    (F.compareIso P h).cut (P.spec (F.obj (.ofTag W)) (X.eval W)) = F.evalSpec P X W := rfl

theorem specializes_of_red {X : F.gen.Cut} {Y : (F.red P).Cut}
    (h : F.over.Good W) (hy : Y.Good W)
    (hd : ∀ {D}, DiagonalWidthIn J D → F.evalSpec P X (W + D) = Y.eval (W + D)) :
    F.Specializes P X Y W :=
  ⟨h, ⟨h.valid, fun {D} d =>
    (LexRedAPI.propagate F P (F.canRed P h) h.valid hd (.ofTag (W + D))
      (hy.acyclic_add d)).1⟩,
    hy, hd⟩

theorem specializes_top (h : F.over.Good W) : F.Specializes P ⊤ ⊤ W :=
  F.specializes_of_red P h (LexMod.Cut.top_good.mpr (F.good_red P h))
    (fun d => (F.canRed P h).atSpec_top _ (h.acyclic_add d))

theorem clean_top (h : F.over.Good W) : F.Clean P ⊤ W := by
  rw [Clean, specCut_top]; exact F.specializes_top P h

namespace Specializes

variable {F P} {X : F.gen.Cut} {Y : (F.red P).Cut}

theorem canRed (h : F.Specializes P X Y W) : F.CanRed P := F.canRed P h.good

theorem specCut_eq (h : F.Specializes P X Y W) : F.specCut P X = Y :=
  LexRedAPI.specCut_eq F P h.valid h.diag

theorem le (h : F.Specializes P X Y W) (U : (widthChart E J).Obj) :
    F.atSpec P X U ≤ Y.obj U := h.specCut_eq ▸ F.le_specCut P X U

theorem atSpec (h : F.Specializes P X Y W) (U : (widthChart E J).Obj)
    (ha : Y.Acyclic U.vb) :
    F.atSpec P X U = Y.obj U :=
  (LexRedAPI.propagate F P h.canRed h.valid h.diag U ha).2

theorem acyclic (h : F.Specializes P X Y W) {V : VB (widthChart E J).X}
    (ha : Y.Acyclic V) : X.Acyclic V :=
  (LexRedAPI.propagate F P h.canRed h.valid h.diag (.ofVB V) ha).1

theorem evalSpec (h : F.Specializes P X Y W) {V} (ha : Y.IsAcyclic V) :
    F.evalSpec P X V = Y.eval V := h.atSpec (.ofTag V) ha

theorem compareIso_cut (h : F.Specializes P X Y W) :
    (F.compareIso P h.good).cut (P.spec (F.obj (.ofTag W)) (X.eval W)) = Y.eval W :=
  (F.compareIso_cut P h.good X).trans h.eval

theorem len_eq (h : F.Specializes P X Y W) :
    len (Y.eval W) = len (X.eval W) := by rw [← h.eval, F.len_evalSpec P h.good X]

theorem at_width (h : F.Specializes P X Y W) {V} (hv : F.over.Good V) (hy : Y.Good V) :
    F.Specializes P X Y V :=
  F.specializes_of_red P hv hy (fun d => h.evalSpec (hy.acyclic_add d))

theorem clean (h : F.Specializes P X Y W) : F.Clean P X W := by
  rw [Clean, h.specCut_eq]; exact h

theorem unique (h : F.Specializes P X Y W) {Y' W'} (h' : F.Specializes P X Y' W') :
    Y = Y' := h.specCut_eq.symm.trans h'.specCut_eq

theorem mono (h : F.Specializes P X Y W)
    {X' Y' W'} (h' : F.Specializes P X' Y' W') (hx : X ≤ X') : Y ≤ Y' := by
  rw [← h.specCut_eq, ← h'.specCut_eq]
  exact F.specCut_mono P hx

end Specializes

theorem specializes_iff {X : F.gen.Cut} {Y : (F.red P).Cut} :
    F.Specializes P X Y W ↔ F.Clean P X W ∧ F.specCut P X = Y :=
  ⟨fun h => ⟨h.clean, h.specCut_eq⟩, by rintro ⟨h,rfl⟩; exact h⟩

theorem clean_iff {X : F.gen.Cut} :
    F.Clean P X W ↔ ∃ Y, F.Specializes P X Y W :=
  ⟨fun h => ⟨_,h⟩, by rintro ⟨_,h⟩; exact h.clean⟩

end BLex
end OAI.NumberTheory.BSD
