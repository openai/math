module
public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C06.Lex.LaxBasic
import OAI.NumberTheory.BSD.Cat.ExactIso

/-!
# Reduction of morphisms

`Hom.red`, `Iso.red`; comparison; behavior of `specCut` and
`Specializes`. Reduction is additive. For composition we assume
lexification at the middle object; for endomorphisms we do not
need this assumption (the reduced object is zero on failure).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.BLex

open ShaFiniteness ShaFiniteness.Stage
open RankCircuits.EC (Geo)

variable {S : LexChart} {A : AC} [A.Tensor]
variable {F G H : BLex S A}

namespace Hom

def red (f : F.Hom G) (P : A.Point) : (F.red P).Hom (G.red P) := f.over.lexify P.F

variable (f g : F.Hom G) (P : A.Point)

@[simp] theorem zero_red : (0 : F.Hom G).red P = 0 := LexMod.Hom.zero_lexify ..

@[simp] theorem add_red : (f + g).red P = f.red P + g.red P :=
  f.over.add_lexify ..

end Hom

variable (P : A.Point)

@[simp] theorem id_red (F : BLex S A) : F.id.red P = (F.red P).id := F.over.id_lexify _

def redAdd (F G : BLex S A) (P : A.Point) : F.Hom G →+ (F.red P).Hom (G.red P) where
  toFun f := f.red P
  map_zero' := Hom.zero_red _
  map_add' f g := f.add_red g P

namespace Hom

@[simp] theorem neg_red (f : F.Hom G) : (-f).red P = -f.red P :=
  (F.redAdd G P).map_neg f

@[simp] theorem sub_red (f g : F.Hom G) : (f - g).red P = f.red P - g.red P :=
  (F.redAdd G P).map_sub f g

theorem comp_red (g : G.Hom H) (f : F.Hom G) (h : G.over.Lexifies P.F) :
    (g.comp f).red P = (g.red P).comp (f.red P) :=
  g.over.comp_lexify f.over h

@[simp] theorem one_red : (1 : F.Hom F).red P = 1 := F.id_red P

@[simp] theorem mul_red (f g : F.Hom F) : (f * g).red P = f.red P * g.red P := by
  by_cases h : F.over.Lexifies P.F
  · exact f.comp_red P g h
  · exact LexMod.Hom.ext fun U => Obj.Hom.ext fun _ => (subsingleton_red_of_not h U).allEq ..

variable (f : F.Hom G)

theorem red_compare (h : F.over.Lexifies P.F) (U : S.Obj) :
    (f.red P).app U ∘ₒ F.compare P U = G.compare P U ∘ₒ P.map (f.app U) := by
  apply (Obj.Hom.cancel_right (P.link (F.obj U)).iso.surjective).mp
  rw [Obj.Hom.assoc, F.compare_link, Obj.Hom.assoc, ← (P.rel_map (f.app U)).comm,
    ← Obj.Hom.assoc, G.compare_link]
  exact f.over.lexify_app_comp h U

theorem genRedIso_red :
    (f.red A.genPoint).comp F.genRedIso.hom = G.genRedIso.hom.comp f.gen :=
  LexMod.Hom.ext <| f.red_compare A.genPoint F.canRed_genPoint.lexifies

variable {X : F.gen.Cut} {Y : G.gen.Cut}

theorem map_red_atSpec (U : S.Obj)
    (h : (f.gen.app U).map (X.obj U) ≤ Y.obj U) :
    ((f.red P).app U).map (F.atSpec P X U) ≤ G.atSpec P Y U := by
  by_cases k : F.over.Lexifies P.F
  · rw [atSpec, atSpec, ← Obj.Hom.comp_map, f.red_compare P k U, Obj.Hom.comp_map]
    exact Obj.Hom.map_mono _ (P.respect (f.app U) h)
  · apply (Obj.Hom.gc _ _ _).mpr
    intro x _
    rw [(subsingleton_red_of_not k U).allEq x 0]
    exact Obj.Cut.zero_mem _

theorem specCut_le_comap (h : X ≤ f.gen.comap Y) :
    F.specCut P X ≤ (f.red P).comap (G.specCut P Y) :=
  (F.specCut_le P).mpr fun U =>
    (Obj.Hom.gc _ _ _).mp <|
      (f.map_red_atSpec P U ((Obj.Hom.gc _ _ _).mpr (h U))).trans (G.le_specCut P Y U)

theorem specCut_comap_le (Y : G.gen.Cut) :
    F.specCut P (f.gen.comap Y) ≤ (f.red P).comap (G.specCut P Y) :=
  f.specCut_le_comap P le_rfl

theorem specCut_ker_le : F.specCut P f.gen.ker ≤ (f.red P).ker := by
  simpa using f.specCut_comap_le P ⊥

theorem map_specCut_le (X : F.gen.Cut) :
    (f.red P).map (F.specCut P X) ≤ G.specCut P (f.gen.map X) :=
  ((f.red P).gc _ _).mpr (f.specCut_le_comap P (f.gen.gc.le_u_l X))

theorem image_red_le : (f.red P).image ≤ G.specCut P f.gen.image := by
  simpa using f.map_specCut_le P ⊤

end Hom

def redEnd (F : BLex S A) (P : A.Point) : F.End →+* (F.red P).End where
  __ := F.redAdd F P
  map_one' := Hom.one_red P
  map_mul' := Hom.mul_red P

@[simp] theorem redEnd_apply (f : F.End) : F.redEnd P f = f.red P := rfl

namespace Iso

def red (e : F.Iso G) (P : A.Point) : (F.red P).Iso (G.red P) := e.over.lexify P.F

variable (e : F.Iso G)

@[simp] theorem red_hom : (e.red P).hom = e.hom.red P := rfl

@[simp] theorem refl_red : (refl F).red P = .refl _ := LexMod.Iso.refl_lexify ..

theorem trans_red (d : G.Iso H) : (e.trans d).red P = (e.red P).trans (d.red P) :=
  e.over.trans_lexify P.F d.over

theorem symm_red : e.symm.red P = (e.red P).symm := e.over.symm_lexify P.F

theorem red_compare (U : S.Obj) :
    ((e.red P).app U).hom ∘ₒ F.compare P U =
    G.compare P U ∘ₒ (P.mapIso (e.app U)).hom := by
  by_cases h : F.over.Lexifies P.F
  · exact e.hom.red_compare P h U
  · exact Obj.Hom.ext fun _ =>
      (subsingleton_red_of_not (mt e.symm.over.lexifies h) U).allEq ..

include e in
theorem canRed (h : F.CanRed P) : G.CanRed P where
  lexifies := e.over.lexifies h.lexifies
  injective U :=
    (Obj.Hom.injective_iff_of_iso _ _ (e.red_compare P U)).mp (h.injective U)
  bijective U ha :=
    (Obj.Hom.bijective_iff_of_iso _ _ (e.red_compare P U)).mp
      (h.bijective U (e.symm.acyclic ha))

include e in
theorem canRed_iff : F.CanRed P ↔ G.CanRed P :=
  ⟨e.canRed P, e.symm.canRed P⟩

theorem red_cut_atSpec (X : F.gen.Cut) (U : S.Obj) :
    ((e.red P).app U).cut (F.atSpec P X U) = G.atSpec P (e.gen.cut X) U := by
  change ((e.red P).app U).hom.map _ = _
  rw [atSpec, atSpec, ← Obj.Hom.comp_map, e.red_compare P U,
    Obj.Hom.comp_map, P.mapIso_map_spec]
  rfl

private theorem red_cut_specCut_le (X : F.gen.Cut) :
    (e.red P).cut (F.specCut P X) ≤ G.specCut P (e.gen.cut X) := by
  rw [LexMod.Iso.cut_eq_map, LexMod.Iso.cut_eq_map]
  exact e.hom.map_specCut_le P X

theorem red_cut_specCut (X : F.gen.Cut) :
    (e.red P).cut (F.specCut P X) = G.specCut P (e.gen.cut X) := by
  refine le_antisymm (e.red_cut_specCut_le P X)
    ((G.specCut_le P).mpr fun U => ?_)
  rw [← e.red_cut_atSpec, LexMod.Iso.cut_obj]
  exact ((e.red P).app U).cut.monotone (F.le_specCut P X U)

end Iso

section width

variable {E : Geo} {J : Scope} {F G : BLex (widthChart E J) A} {W : Width}

theorem Hom.red_compareEval (f : F.Hom G) (h : F.over.Lexifies P.F) (W : Width) :
    (f.red P).eval W ∘ₒ F.compareEval P W =
    G.compareEval P W ∘ₒ P.map (f.eval W) :=
  f.red_compare P h _

theorem Hom.red_compareIso [LexRedAPI] (f : F.Hom G)
    (h : F.Good W) (h' : G.Good W) :
    (f.red P).eval W ∘ₒ (F.compareIso P h).hom =
    (G.compareIso P h').hom ∘ₒ P.map (f.eval W) :=
  f.red_compareEval P (F.canRed P h).lexifies W

theorem Iso.red_compareEval (e : F.Iso G) (W : Width) :
    ((e.red P).eval W).hom ∘ₒ F.compareEval P W =
    G.compareEval P W ∘ₒ (P.mapIso (e.eval W)).hom :=
  e.red_compare P _

theorem Iso.red_cut_evalSpec (e : F.Iso G) (X : F.gen.Cut) (W : Width) :
    ((e.red P).eval W).cut (F.evalSpec P X W) = G.evalSpec P (e.gen.cut X) W :=
  e.red_cut_atSpec P X _

variable {P} {X : F.gen.Cut} {Y : (F.red P).Cut}

theorem Specializes.iso (h : F.Specializes P X Y W) (e : F.Iso G) :
    G.Specializes P (e.gen.cut X) ((e.red P).cut Y) W where
  good := e.over.good h.good
  good_gen := (e.gen.cut_good X).mpr h.good_gen
  good_red := ((e.red P).cut_good Y).mpr h.good_red
  diag d := by rw [← e.red_cut_evalSpec, h.diag d, LexMod.Iso.cut_eval]

theorem Clean.iso_clean (h : F.Clean P X W) (e : F.Iso G) :
    G.Clean P (e.gen.cut X) W := by
  rw [Clean, ← e.red_cut_specCut P X]
  exact h.iso e

theorem Specializes.respect [LexRedAPI] {X' : G.gen.Cut} {Y' : (G.red P).Cut} {W'}
    (h : F.Specializes P X Y W) (h' : G.Specializes P X' Y' W')
    (f : F.Hom G) (hle : X ≤ f.gen.comap X') :
    Y ≤ (f.red P).comap Y' := by
  rw [← h.specCut_eq, ← h'.specCut_eq]
  exact f.specCut_le_comap P hle

end width
end OAI.NumberTheory.BSD.BLex
