module
public import OAI.NumberTheory.BSD.C06.LexCut.RedPropagate
public import OAI.NumberTheory.BSD.C06.LexCut.RedHom
public import OAI.NumberTheory.BSD.C06.LexCut.Length
public import OAI.NumberTheory.BSD.C06.LexCut.GridSite
import OAI.NumberTheory.BSD.Cat.IsoCut

/-!
# Specialization criterion

* `specializes_of_gen`: from goodness of the generic cut and
  agreement (no goodness of red cut required).
* `specCut_eval_grid`: column criterion on grid.
* `clean_iff_step`: Clean iff column criterion after point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR AG
open RankCircuits.EC (Geo)

variable {E : Geo} {J : Scope} {A : AC} [A.Tensor]
variable (F : BLex (widthChart E J) A) (P : A.Point)
variable {U V W : Width} {D : Set Width}

theorem compareEval_act (U V : Width) (s : MarkVal) :
    F.compareEval P V ∘ₒ P.map (F.act U V s) =
    (F.red P).act U V s ∘ₒ F.compareEval P U := F.compare_map P _ _ _

theorem evalSpec_act (X : F.gen.Cut) (U V : Width) (s : MarkVal) :
    ((F.red P).act U V s).map (F.evalSpec P X U) ≤ F.evalSpec P X V :=
  F.map_atSpec P X _ _ _

section

variable [LexRedAPI]

theorem compareIso_act (hu : F.Good U) (hv : F.Good V) (s : MarkVal) :
    (F.compareIso P hv).hom ∘ₒ P.map (F.act U V s) =
    (F.red P).act U V s ∘ₒ (F.compareIso P hu).hom :=
  F.compareEval_act P U V s

theorem specializes_of_gen [LexLength] {X : F.gen.Cut} {Y : (F.red P).Cut}
    (h : F.Good W) (hx : X.Good W)
    (hd : ∀ {d}, DiagonalWidthIn J d → F.evalSpec P X (W + d) = Y.eval (W + d)) :
    F.Specializes P X Y W := by
  refine ⟨h, hx, Y.good_of_diagAffine h.valid (hx.diagAffine_len.congr ?_), hd⟩
  intro d ha
  rw [← hd ha, F.len_evalSpec P (h.add_diag ha)]

theorem clean_iff_len [LexLength] {X : F.gen.Cut} (h : F.Good W) (hx : X.Good W) :
    F.Clean P X W ↔ ∀ d, DiagonalWidthIn J d →
      len ((F.specCut P X).eval (W + d)) = len (X.eval (W + d)) :=
  ⟨fun hh _ hd => (hh.add_diag hd).len_eq, fun he =>
    F.specializes_of_gen P h hx fun hd =>
      ((F.canRed P h).atSpec_eq_iff X _).mpr (he _ hd).symm⟩

end

section

variable [stage.GradeAPI] [stage.SetupAPI]
variable {X : F.gen.Cut} {Y : (F.red P).Cut}

theorem specCut_le_of_grid (hd : IsGrid J D)
    (h : ∀ W ∈ D, F.evalSpec P X W ≤ Y.eval W) :
    F.specCut P X ≤ Y :=
  F.specCut_le_of_cogen P (hd.cogen E) (fun W => h _ W.property)

theorem specCut_eq_of_grid (hd : IsGrid J D)
    (h : ∀ W ∈ D, F.evalSpec P X W = Y.eval W) :
    F.specCut P X = Y :=
  F.specCut_eq_of_cogen P (hd.cogen E) (fun W => h _ W.property)

variable [EncodeAPI] [Curve.CoordAPI] [Curve.ThetaAPI] [LexCogenAPI] [LexSiteAPI]

theorem specCut_eval_grid (hd : IsGrid J D)
    (hs : ∀ U ∈ D, ∀ i ∈ J,
      let V := U + 2 • i.sq
      ((F.red P).act U V (markZ E i ^ 2)).comap (F.evalSpec P X V) ⊓
        ((F.red P).act U V (markX E i)).comap (F.evalSpec P X V) ≤ F.evalSpec P X U)
    (hw : W ∈ D) :
    (F.specCut P X).eval W = F.evalSpec P X W := by
  obtain ⟨Y,h⟩ := LexMod.Cut.exists_of_grid hd (fun U _ => F.evalSpec P X U)
    (fun U V _ _ s _ => F.evalSpec_act P X U V s) hs
  rw [F.specCut_eq_of_grid P hd (fun V hv => (h V hv).symm), h W hw]

end

/-- Column criterion after specializing bundles. -/
def SpecStep (X : F.gen.Cut) (U : Width) (i : Axis) : Prop :=
  let V := U + 2 • i.sq
  let z := P.spec (F.eval V) (X.eval V)
  (P.map (F.act U V (markZ E i ^ 2))).comap z ⊓
    (P.map (F.act U V (markX E i))).comap z ≤ P.spec (F.eval U) (X.eval U)

variable [LexRedAPI]

theorem specStep_iff (X : F.gen.Cut) (hu : F.Good U) {i : Axis} (hi : i ∈ J) :
    F.SpecStep P X U i ↔
      let V := U + 2 • i.sq
      ((F.red P).act U V (markZ E i ^ 2)).comap (F.evalSpec P X V) ⊓
        ((F.red P).act U V (markX E i)).comap (F.evalSpec P X V) ≤ F.evalSpec P X U := by
  let V := U + 2 • i.sq
  have hv : F.Good V := hu.step hi
  have h (s) : Sq (F.compareIso P hu).hom (F.compareIso P hv).hom
      (P.map (F.act U V s)) ((F.red P).act U V s) :=
    ⟨F.compareIso_act P hu hv s⟩
  dsimp only [SpecStep]
  rw [← (F.compareIso P hu).hom_map_le_map, Obj.Iso.hom_map_inf,
    (h _).w_map_comap, (h _).w_map_comap]
  rfl

variable {X : F.gen.Cut} [EncodeAPI] [stage.GradeAPI]

theorem Specializes.specStep [MarkAPI] {F : BLex (widthChart E J) A} {P : A.Point}
    {X : F.gen.Cut} {Y : (F.red P).Cut} (h : F.Specializes P X Y U)
    {i : Axis} (hi : i ∈ J) :
    F.SpecStep P X U i := by
  apply (F.specStep_iff P X h.good hi).mpr
  dsimp only
  rw [h.diag (.step hi), h.eval, Y.comap_step U hi]

variable [stage.SetupAPI] [Curve.CoordAPI] [Curve.ThetaAPI] [LexCogenAPI] [LexSiteAPI]

theorem specCut_eval_of_step (hd : IsGrid J D)
    (hg : ∀ U ∈ D, F.Good U)
    (hs : ∀ U ∈ D, ∀ i ∈ J, F.SpecStep P X U i)
    (hw : W ∈ D) :
    (F.specCut P X).eval W = F.evalSpec P X W :=
  F.specCut_eval_grid P hd
    (fun U hu i hi => (F.specStep_iff P X (hg U hu) hi).mp (hs U hu i hi)) hw

variable [LexLength]

theorem clean_of_step (h : F.Good W) (hx : X.Good W)
    (hs : ∀ d, DiagonalWidthIn J d → ∀ i ∈ J, F.SpecStep P X (W + d) i) :
    F.Clean P X W := by
  apply F.specializes_of_gen P h hx
  intro d hd
  refine (F.specCut_eval_of_step P (.diagonal_add h.valid) (fun U hu => ?_)
    (fun U hu => ?_) ?_).symm
  · simpa using h.add_diag (V := U - W) hu
  · simpa using hs (U - W) hu
  · simpa

theorem clean_iff_step [MarkAPI] (h : F.Good W) (hx : X.Good W) :
    F.Clean P X W ↔ ∀ d, DiagonalWidthIn J d → ∀ i ∈ J, F.SpecStep P X (W + d) i :=
  ⟨fun hh _ hd _ hi => (hh.add_diag hd).specStep hi, F.clean_of_step P h hx⟩

end OAI.NumberTheory.BSD.BLex
