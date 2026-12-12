module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.RegularSections
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.MatrixLocal
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg

/-!
# Regular frames
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG

abbrev cv {X n : Type} (e : X → Mat n) (j : n) (x : X) := (e x).col j

namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {x : C.T}
variable {e f : C.T → Mat s.n} {v w : C.T → s.n → ℂ}

lemma Frame.hv_col (h : C.Frame e x) (j) : C.HV (cv e j) x :=
  fun _ hf => (hf.ratio h).lit_col j

lemma markSection_cv (C : SNCModel V) (e j) :
    C.markSection (cv e j) = cv (C.mark e) j := rfl

structure AF (C : SNCModel V) (e : C.T → Mat s.n) (x : C.T) : Prop where
  av (j) : C.AV (cv e j) x
  unit : IsUnit (e x)

lemma gram_unit_iff : IsUnit (C.gram x (e x)) ↔ IsUnit (e x) :=
  ⟨fun h => isUnit_of_mul_isUnit_right h, C.gram_unit⟩

namespace AF

lemma frame (h : C.AF e x) : C.Frame e x :=
  have f := C.frame_origin x
  f.of_ratio (regAt_matrix.mpr fun i j => ((h.av j).hv f).apply i) h.unit

lemma gram (h : C.AF e x) : MorphAt (fun y => C.gram y (e y)) x :=
  morphAt_matrix_iff.mpr fun i j => by
    simp only [C.gram_bil]
    exact (h.av i).bil (h.av j)

lemma eventually (h : C.AF e x) : ∀ᶠ y in znhds x, C.AF e y :=
  ((eventually_all.mpr fun j => (h.av j).eventually).and (h.gram.ev_unit
    (C.gram_unit h.unit))).mono fun _ hy => ⟨hy.1,gram_unit_iff.mp hy.2⟩

lemma mer (h : C.AF e x) {y} (hf : C.Frame f y) :
    Mer (fun t => (f t)⁻¹ * e t) y :=
  .matrix fun i j => ((h.av j).mer y hf).apply i

lemma mer_inv (h : C.AF e x) {y} (hf : C.Frame f y) :
    Mer (fun t => (e t)⁻¹ * f t) y :=
  (h.mer hf).matInv.congr (hf.eventually.mono fun _ hy => by
    simp only [Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hy.unit)])

lemma coord_mer (h : C.AF e x) {y} (hv : C.MV v y) :
    Mer (fun t => (e t)⁻¹ *ᵥ v t) y :=
  have f := C.frame_origin y
  ((h.mer_inv f).mulVec (hv f)).congr (f.eventually.mono fun _ hy => by
    dsimp only; rw [← mulVec_mulVec,miv hy.unit])

lemma coord (h : C.AF e x) (hv : C.AV v x) :
    MorphAt (fun y => (e y)⁻¹ *ᵥ v y) x :=
  .pi fun i => C.projModel.gaga (fun y => (h.coord_mer (hv.mer y)).apply i)
    ((h.eventually.and hv.hol).mono fun _ hy => (hy.2 hy.1.frame).apply i)

lemma ratio (h : C.AF e x) (hf : C.AF f x) :
    MorphAt (fun y => (e y)⁻¹ * f y) x :=
  morphAt_matrix_iff.mpr fun i j => (h.coord (hf.av j)).apply i

lemma mulVec (h : C.AF e x) (hv : MorphAt v x) :
    C.AV (fun y => e y *ᵥ v y) x where
  mer y _ hf := by
    simp only [mulVec_mulVec]
    exact (h.mer hf).mulVec (.pi fun i => C.projModel.mer_of (hv.apply i) y)
  hol := (h.eventually.and hv.eventually).mono fun _ hy => hy.1.frame.mulVec hy.2.holAt

lemma av_of (h : C.AF e x) (hv : MorphAt (fun y => (e y)⁻¹ *ᵥ v y) x) :
    C.AV v x :=
  (h.mulVec hv).congr (h.eventually.mono fun _ hy => miv hy.unit _)

lemma mul (h : C.AF e x) (hf : MorphAt f x) (hu : IsUnit (f x)) :
    C.AF (fun y => e y * f y) x :=
  ⟨fun j => h.mulVec (hf.col j), h.unit.mul hu⟩

lemma of_ratio (h : C.AF e x) (hf : MorphAt (fun y => (e y)⁻¹ * f y) x)
    (hu : IsUnit (f x)) : C.AF f x :=
  ⟨fun j => h.av_of (hf.col j),hu⟩

end AF
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
