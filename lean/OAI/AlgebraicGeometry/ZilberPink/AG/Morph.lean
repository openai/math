module

public import OAI.AlgebraicGeometry.ZilberPink.Varieties
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots

/-!
# Morphisms of varieties

The `Morph` predicate and the associated arrows. Following `OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.Basic`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type} [Var X] [Var Y] [Var Z]
  {f : X → Y} {g : Y → Z}

lemma supp_injective : Function.Injective (supp : X → _) :=
  (model X).support_injective.comp (points X).injective

/-- Analytic identification. -/
def pointsHomeo (X : Type) [Var X] : X ≃ₜ (model X).ratPt where
  toEquiv := points X
  continuous_toFun := continuous_iff_continuousAt.mpr fun x => (Var.hol_points x).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun x => (Var.hol_points_symm x).continuousAt

@[simp] lemma coe_pointsHomeo : ⇑(pointsHomeo X) = points X := rfl
@[simp] lemma coe_pointsHomeo_symm : ⇑(pointsHomeo X).symm = (points X).symm := rfl

@[fun_prop] lemma regAt_points {k} (x : X) : RegAt k (points X) x :=
  .of_holAt (Var.hol_points x)

@[fun_prop] lemma regAt_points_symm {k} (x : (model X).ratPt) : RegAt k (points X).symm x :=
  .of_holAt (Var.hol_points_symm x)

lemma pt_points (a : model X ⟶ model Y) (x : X) :
    a.pt (points X x) = points Y (onPts a x) :=
  ((points Y).apply_symm_apply _).symm

lemma eq_onPts_iff (a : model X ⟶ model Y) :
    f = onPts a ↔ ∀ x, a.pt (points X x) = points Y (f x) :=
  ⟨by rintro rfl; exact pt_points _, fun h => funext fun x =>
    (points Y).injective ((h x).symm.trans (pt_points _ _))⟩

lemma hom_supp (a : model X ⟶ model Y) (x : X) : a.hom (supp x) = supp (onPts a x) :=
  congrArg (fun z => z.val.support) (pt_points a x)

lemma onPts_injective : Function.Injective (onPts (X := X) (Y := Y)) := by
  intro a b e
  apply SFT.Hom.ext_ratPt
  intro x
  obtain ⟨x,rfl⟩ := (points X).surjective x
  rw [pt_points, pt_points, e]

@[fun_prop] lemma morph_onPts (a : model X ⟶ model Y) : Morph (onPts a) := ⟨a,rfl⟩

@[simp] lemma onPts_id (x : X) : onPts (𝟙 _) x = x := by simp [onPts]
@[simp] lemma onPts_comp (a : model X ⟶ model Y) (b : model Y ⟶ model Z) (x : X) :
    onPts (a ≫ b) x = onPts b (onPts a x) := by simp [onPts]

namespace Morph

/-- Arrow in `SchFT ℂ`. -/
def arrow (h : Morph f) : model X ⟶ model Y := h.choose

/-- Arrow of schemes. -/
abbrev hom (h : Morph f) := h.arrow.hom

@[simp] lemma onPts_arrow (h : Morph f) : onPts h.arrow = f := h.choose_spec.symm

@[simp] lemma arrow_points (h : Morph f) (x : X) :
    h.arrow.pt (points X x) = points Y (f x) := by rw [pt_points, onPts_arrow]

-- State as arrow.hom to use more often.
@[simp] lemma hom_supp (h : Morph f) (x : X) : h.arrow.hom (supp x) = supp (f x) := by
  rw [AG.hom_supp, onPts_arrow]

lemma arrow_eq (h : Morph f) (a : model X ⟶ model Y)
    (he : ∀ x, a.pt (points X x) = points Y (f x)) : h.arrow = a :=
  onPts_injective (by rw [onPts_arrow]; exact (eq_onPts_iff a).mpr he)

lemma mk (a : model X ⟶ model Y)
    (he : ∀ x, a.pt (points X x) = points Y (f x)) : Morph f :=
  ⟨a, (eq_onPts_iff a).mpr he⟩

lemma congr (h : Morph f) {f' : X → Y} (he : ∀ x, f x = f' x) : Morph f' :=
  funext he ▸ h

@[fun_prop] lemma id : Morph (fun x : X => x) := mk (𝟙 _) fun _ => SFT.pt_id _

@[fun_prop] lemma comp (hg : Morph g) (hf : Morph f) : Morph (fun x => g (f x)) :=
  mk (hf.arrow ≫ hg.arrow) fun _ => by rw [SFT.pt_comp, arrow_points, arrow_points]

@[fun_prop] lemma const (y : Y) : Morph (fun _ : X => y) :=
  mk ((model X).toBase ≫ (model Y).sectionEquiv (points Y y)) (fun _ => by simp)

lemma arrow_onPts (a : model X ⟶ model Y) : (morph_onPts a).arrow = a :=
  arrow_eq _ _ (pt_points a)

lemma arrow_id : (id (X := X)).arrow = 𝟙 _ :=
  arrow_eq _ _ fun _ => SFT.pt_id _

lemma arrow_comp (hg : Morph g) (hf : Morph f) :
    (hg.comp hf).arrow = hf.arrow ≫ hg.arrow :=
  arrow_eq _ _ fun _ => by rw [SFT.pt_comp, arrow_points, arrow_points]

lemma regAt {k} (h : Morph f) (x : X) : RegAt k f x := by
  rw [← h.onPts_arrow]
  exact (regAt_points_symm _).comp ((h.arrow.regAt_pt _).comp (regAt_points _))

lemma holAt (h : Morph f) (x : X) : HolAt f x := h.regAt x

lemma continuous (h : Morph f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.holAt x).continuousAt

lemma zcontinuous (h : Morph f) : @Continuous X Y (zar X) (zar Y) f := by
  let := zar X
  let := zar Y
  apply continuous_induced_rng.mpr
  exact (h.arrow.hom.continuous.comp continuous_induced_dom).congr (h.hom_supp)

end Morph

end OAI.AlgebraicGeometry.ZilberPink.AG
