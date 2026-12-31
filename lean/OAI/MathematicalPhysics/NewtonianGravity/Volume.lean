module

public import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import OAI.MathematicalPhysics.NewtonianGravity.FastVolume
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Density
import OAI.MathematicalPhysics.NewtonianGravity.FiberMap
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory Set
open scoped ENNReal FastNormed FastBox FastVolume

open Symp in
/-- Normalization of laboratory Liouville volume, in velocity coordinates. -/
lemma Mass.Pos.density {ι : Type} [Fintype ι] {m : Mass ι} (hm : m.Pos) (d : ℕ) :
    Symp.density (m.symp d) = ∏ i, m i ^ d := by
  let B : ι → Bil (V d) := fun i => m i • innerSL ℝ
  have e : m.pairing = piForm B := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    rw [Mass.pairing_apply, piForm_apply]
    rfl
  rw [Mass.symp, e, density_ofPairing, density_piForm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e' : ofPairing (B i) = m i • canon (V d) := by
    refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
    rw [smul_apply, smul_apply, canon, ofPairing_apply, ofPairing_apply, smul_sub]
    rfl
  have hd : Module.finrank ℝ (V d × V d) = d * 2 := by
    simp [Module.finrank_prod, V, Nat.mul_two]
  rw [← density_ofPairing, e', density_smul d hd, density_canon,
    abs_of_pos (hm i), mul_one]

lemma Modes.density (κ : Type) (d : ℕ) [Fintype κ] :
    Symp.density (Modes.symp κ d) = 1 := by
  rw [Modes.symp, Symp.density_piForm]
  exact Finset.prod_eq_one fun _ _ => Symp.density_canon _

/-! ### Slice rule

When conditioning at `(a, b)` on the map `x ↦ (x.1, g x)`, equivalently
use the slice map `y ↦ g(a,y)`. Indeed this is the product rule after
shearing the transverse derivative. -/

section
variable {E F B : Type}
  [FastBox E] [FastVolume E] [FastBox F] [FastBox B] [FastVolume B]
  {g : E × F → B}

open ContinuousLinearMap in
private lemma slice_shear (a : E) (y : F) (hg : DifferentiableAt ℝ g (a, y)) :
    ∃ A : E × B →L[ℝ] E × B, jac A = 1 ∧
      fderiv ℝ (fun x => (x.1, g x)) (a, y) =
        A.comp (fderiv ℝ (fun x : E × F => (x.1, g (a, x.2))) (a, y)) := by
  let L := fderiv ℝ g (a, y)
  refine ⟨(fst ..).prod ((L.comp (inl ..)).coprod (ContinuousLinearMap.id ..)), ?_, ?_⟩
  · rw [jac_lower_triangular rfl _ (ContinuousLinearMap.id ℝ E)
      (ContinuousLinearMap.id ℝ B) (fun _ => rfl) ?_, jac_id, jac_id, one_mul]
    intro z
    exact add_eq_right.mpr (map_zero (L.comp (inl ..)))
  · have h := (hasFDerivAt_const (𝕜 := ℝ) a (a, y)).prodMk hasFDerivAt_snd
    have e := hg.hasFDerivAt.comp (a, y) h
    simp only [Function.comp_def] at e
    rw [(hasFDerivAt_fst.prodMk hg.hasFDerivAt).fderiv,
      (hasFDerivAt_fst.prodMk e).fderiv]
    refine ContinuousLinearMap.ext fun z => Prod.ext rfl ?_
    change L z = L (z.1, 0) + L (0, z.2)
    rw [← map_add]; simp

private lemma slice_reg {a : E} {y : F} (hg : ContDiffAt ℝ 1 g (a, y)) :
    (a, y) ∈ regularSet (fun x => (x.1, g x)) ↔
      (a, y) ∈ regularSet (fun x => (x.1, g (a, x.2))) := by
  obtain ⟨A, hj, h⟩ := slice_shear _ _ (hg.differentiableAt one_ne_zero)
  have hA := jac_pos.mp (hj.symm ▸ zero_lt_one)
  constructor
  · rintro ⟨-, H⟩
    rw [h] at H
    refine ⟨contDiffAt_fst.prodMk (hg.comp (a, y) (contDiffAt_const.prodMk contDiffAt_snd)),
      fun z => ?_⟩
    obtain ⟨w, hw⟩ := H (A z)
    exact ⟨w, hA.injective hw⟩
  · rintro ⟨-, H⟩
    refine ⟨contDiffAt_fst.prodMk hg, ?_⟩
    rw [h]
    exact hA.surjective.comp H

private lemma slice_regFiber {x : E × F} (hg : ContDiffAt ℝ 1 g x) (a : E) (b : B) :
    x ∈ regFiber (fun x => (x.1, g x)) (a, b) ↔
      x ∈ regFiber (Prod.map id (fun y => g (a, y))) (a, b) := by
  obtain ⟨x, y⟩ := x
  constructor <;> rintro ⟨h, e⟩ <;> have he : x = a := congrArg Prod.fst e <;> subst x
  · exact ⟨(slice_reg hg).mp h, e⟩
  · exact ⟨(slice_reg hg).mpr h, e⟩

lemma regFiber_slice {a : E} {y : F} (hg : ContDiffAt ℝ 1 g (a, y)) {b : B} :
    (a, y) ∈ regFiber (fun x => (x.1, g x)) (a, b) ↔
      y ∈ regFiber (fun z => g (a, z)) b := by
  have ha : a ∈ regFiber id a := by
    refine ⟨⟨contDiffAt_id, ?_⟩, rfl⟩
    rw [fderiv_id]
    exact fun x => ⟨x, rfl⟩
  rw [slice_regFiber hg, regFiber_prodMap]
  exact and_iff_right ha

variable [FastVolume F]

lemma fiberVol_slice {s : Set (E × F)} (hs : MeasurableSet s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) (a : E) (b : B) :
    (fiberVol (fun x => (x.1, g x)) (a, b)).restrict s =
      ((fiberVol (fun y => g (a, y)) b).restrict (Prod.mk a ⁻¹' s)).map (Prod.mk a) := by
  have h : PiecewiseCarries
      ((fiberVol (Prod.map id (fun y => g (a, y))) (a, b)).withDensity (fun _ => 1))
      (fiberVol (fun x => (x.1, g x)) (a, b)) id s := by
    refine piecewiseCarries_fiberVol le_rfl hs (fun _ _ => contDiffAt_id)
      (fun x hx => slice_regFiber (hg x hx) a b) ?_
    rintro ⟨x, y⟩ ⟨hs, -, e⟩
    have he : x = a := congrArg Prod.fst e
    subst x
    obtain ⟨A, hj, h⟩ := slice_shear a y ((hg _ hs).differentiableAt one_ne_zero)
    rw [fderiv_id, jac_id]
    refine ⟨A, by rw [hj]; exact one_pos, ?_, by simp [hj]⟩
    rw [ContinuousLinearMap.comp_id]
    exact h
  rw [show (fun _ : E × F => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at h
  rw [← (h.carries (injOn_id _)).restrict_eq_id, fiberVol_prodMap, fiberVol_id, Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left hs]

end

namespace Jacobi

variable {ι κ : Type} {d : ℕ} [Fintype ι] [DecidableEq ι] [Fintype κ]

variable (j : Jacobi ι κ)

/-- Ordinary domain on mode phase space (centered problem). -/
def dom (m : Mass ι) (d : ℕ) : Set (Modes κ d) :=
  j.write m ⁻¹' ordinary

lemma isOpen_dom (m : Mass ι) (d : ℕ) : IsOpen (j.dom m d) :=
  isOpen_ordinary.preimage (j.write m).continuous

variable {m : Mass ι} (hm : m.Pos)
include hm

lemma jac_encode (d : ℕ) : jac (j.encode m (d := d)) = ∏ i, m i ^ d := by
  have h := (j.preserves_encode hm d).density_eq
    (j.coords hm).toLinearEquiv.finrank_eq
  rw [hm.density, Symp.density_prodForm, Symp.density_canon, Modes.density,
    one_mul, one_mul] at h
  exact h.symm

lemma jac_decode (d : ℕ) : jac (j.decode m (d := d)) = (∏ i, m i ^ d)⁻¹ := by
  rw [← j.jac_encode hm]
  exact jac_symm (j.coords hm)

omit hm in
lemma decode_mem_ordinary (m : Mass ι) (x : (V d × V d) × Modes κ d) :
    j.decode m x ∈ ordinary ↔ x.2 ∈ j.dom m d := by
  rw [decode_apply, add_comm]
  exact galilean_mem ((Real.sqrt m.total)⁻¹ • x.1)

private lemma fiberVol_eq_map_decode {B : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasureSpace B] [BorelSpace B] [Measure.IsAddHaarMeasure (volume : Measure B)]
    (f : Phase ι d → B) (b : B) :
    m.scaling d • (fiberVol f b).restrict ordinary = Measure.map (j.decode m)
      ((fiberVol (f ∘ j.decode m) b).restrict {x | x.2 ∈ j.dom m d}) := by
  have hj : Function.Bijective (j.encode m (d := d)) := (j.coords hm).bijective
  have hp : 0 < ∏ i, m i ^ d := by
    rw [← j.jac_encode hm]
    exact jac_pos.mpr hj
  have h : Carries (m.scaling d • fiberVol f b)
      (fiberVol (f ∘ j.decode m) b) (j.encode m) ordinary :=
    carries_fiberVol_smul (A := ContinuousLinearMap.id ℝ B)
      isOpen_ordinary (j.encode m).contDiff.contDiffOn hj.injective.injOn hp
      (fun _ _ => by rw [(j.encode m).fderiv, jac_id, mul_one, j.jac_encode hm])
      (by rw [jac_id]; exact one_pos)
      (fun _ _ => by rw [Function.comp_apply, j.decode_encode hm]; rfl)
  have e : {x | x.2 ∈ j.dom m d} = j.encode m '' ordinary := by
    ext x
    rw [mem_ofPred, ← decode_mem_ordinary]
    constructor
    · exact fun hx => ⟨_, hx, j.encode_decode hm x⟩
    · rintro ⟨z, hz, rfl⟩
      rwa [j.decode_encode hm]
  rw [e, ← h.map_restrict, Measure.map_map (j.decode m).continuous.measurable
    (j.encode m).continuous.measurable, show _ ∘ _ = id from funext (j.decode_encode hm),
    Measure.map_id, Measure.restrict_smul]

lemma vol_eq_map_decode (l : Level d) :
    m.vol l = Measure.map (j.decode m)
      ((fiberVol (m.integrals l ∘ j.decode m) l.value).restrict {x | x.2 ∈ j.dom m d}) :=
  j.fiberVol_eq_map_decode hm (m.integrals l) l.value

lemma decode_mem_locus (l : Level d) (x : (V d × V d) × Modes κ d) :
    j.decode m x ∈ m.locus l ↔
      x ∈ regFiber (m.integrals l ∘ j.decode m) l.value ∧ x.2 ∈ j.dom m d := by
  have h : x ∈ regularSet (j.decode m) :=
    ⟨(j.decode m).contDiff.contDiffAt, by
      rw [(j.decode m).fderiv]
      exact (j.coords hm).symm.surjective⟩
  rw [regFiber_comp_iff h, ← decode_mem_ordinary]
  rfl

/-! ### Centered levels -/

lemma com_decode (x : (V d × V d) × Modes κ d) : m.com (j.decode m x) = x.1 :=
  congrArg Prod.fst (j.encode_decode hm x)

omit hm in
lemma decode_zero (m : Mass ι) (y : Modes κ d) :
    j.decode m (0, y) = j.write m y := by
  simp [decode_apply]

omit hm in
private lemma ms_dom (m : Mass ι) (d : ℕ) :
    MeasurableSet {x : (V d × V d) × Modes κ d | x.2 ∈ j.dom m d} :=
  (j.isOpen_dom m d).measurableSet.preimage measurable_snd

omit hm in
private lemma map_decode_zero (m : Mass ι) (μ : Measure (Modes κ d)) :
    Measure.map (j.decode m) (μ.map (Prod.mk 0)) = μ.map (j.write m) := by
  rw [Measure.map_map (j.decode m).continuous.measurable
    measurable_prodMk_left]
  exact congrArg (fun f => μ.map f) (funext (j.decode_zero m))

section

variable {B : Type} [FastBox B] [FastVolume B] {g : Phase ι d → B}
  (hg : ∀ z ∈ ordinary, ContDiffAt ℝ 1 g z)
include hg

/-- Conditioning Liouville volume on centering and on arbitrary further C¹ observables `g`
amounts to conditioning mode-space volume on `g` in mode variables.
As usual, on the regular parts and the ordinary domain. -/
lemma fiberVol_com (b : B) :
    m.scaling d • (fiberVol (fun z => (m.com z, g z)) (0, b)).restrict ordinary =
      Measure.map (j.write m) ((fiberVol (g ∘ j.write m) b).restrict (j.dom m d)) := by
  rw [j.fiberVol_eq_map_decode hm]
  simp only [Function.comp_def, j.com_decode hm]
  rw [fiberVol_slice (g := fun x => g (j.decode m x)) (j.ms_dom m d) ?_]
  · simp only [decode_zero]
    exact j.map_decode_zero m _
  · exact fun x hx => (hg _ ((j.decode_mem_ordinary m x).mpr hx)).comp
      x (j.decode m).contDiff.contDiffAt

private lemma reg_slice (b : B) (y : Modes κ d) :
    (0, y) ∈ regFiber ((fun z => (m.com z, g z)) ∘ j.decode m) (0, b) ∧ y ∈ j.dom m d ↔
      y ∈ regFiber (g ∘ j.write m) b ∧ y ∈ j.dom m d := by
  simp only [Function.comp_def, j.com_decode hm]
  refine and_congr_left fun hy => ?_
  rw [regFiber_slice (g := fun x => g (j.decode m x)) ?_]
  · simp only [decode_zero]
  · exact (hg _ ((j.decode_mem_ordinary m (0, y)).mpr hy)).comp
      _ (j.decode m).contDiff.contDiffAt

end

lemma vol_centered (d : ℕ) :
    m.vol (.centered (d := d)) = Measure.map (j.write m) (volume.restrict (j.dom m d)) := by
  rw [j.vol_eq_map_decode hm]
  have e : m.integrals (.centered (d := d)) ∘ j.decode m = fun x => id x.1 :=
    funext (j.com_decode hm)
  rw [e, fiberVol_comp_fst, fiberVol_id, Measure.dirac_prod,
    Measure.restrict_map measurable_prodMk_left (j.ms_dom m d)]
  exact j.map_decode_zero m _

lemma vol_energy (d : ℕ) (E : ℝ) :
    m.vol (.energy E) = Measure.map (j.write m)
      ((fiberVol (m.H ∘ j.write m) E).restrict (j.dom m d)) :=
  j.fiberVol_com hm (fun _ => m.contDiffAt_H) E

lemma vol_joint (E : ℝ) (L : Biv d) :
    m.vol (.joint E L) = Measure.map (j.write m)
      ((fiberVol (m.HJ ∘ j.write m) (E, L)).restrict (j.dom m d)) :=
  j.fiberVol_com hm (fun _ => m.contDiffAt_HJ) (E, L)

lemma write_mem_locus_centered (y : Modes κ d) :
    j.write m y ∈ m.locus .centered ↔ y ∈ j.dom m d := by
  have := j.nonempty
  rw [hm.mem_locus_centered]
  exact and_iff_left (j.com_write hm y)

lemma write_mem_locus_energy (y : Modes κ d) (E : ℝ) :
    j.write m y ∈ m.locus (.energy E) ↔
      y ∈ regFiber (m.H ∘ j.write m) E ∧ y ∈ j.dom m d := by
  rw [← decode_zero, j.decode_mem_locus hm]
  exact j.reg_slice hm (fun _ => m.contDiffAt_H) E y

lemma write_mem_locus_joint (y : Modes κ d) (E : ℝ) (L : Biv d) :
    j.write m y ∈ m.locus (.joint E L) ↔
      y ∈ regFiber (m.HJ ∘ j.write m) (E, L) ∧ y ∈ j.dom m d := by
  rw [← decode_zero, j.decode_mem_locus hm]
  exact j.reg_slice hm (fun _ => m.contDiffAt_HJ) (E, L) y

end Jacobi

end OAI.MathematicalPhysics.NewtonianGravity
