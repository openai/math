module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Negative
public import OAI.Analysis.AsymptoticField.Symbol.GBlur
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.SamplingAndHorizontalDerivatives
import OAI.Analysis.AsymptoticField.Symbol.Comp
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.RealVariableRealization

/-!
# Marker realization — Paper III

Extend aperture markers and their levels to raw functions with
all-order Gevrey control along packet apertures. Both the markers
and the fields before projection use the same anisotropic blur.
Exact locality lets us keep quiet zones and support conditions.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Symbol
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VR

open Analysis.AsymptoticField Set Filter
open scoped ContDiff FastCol FastVector

/-! ## Rescaling GBlur -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All-order Gevrey bound on radius `r`, through the whole space,
in normalized coordinates `D`. -/
structure Dye (D : E ≃L[ℝ] E) (r : ℝ) (f : E → ℝ) (A : ℝ) : Prop where
  jets k x : JetBoundAt k 2 r (fun z => f (D z)) x A

lemma Dye.smooth {D r A} {f : E → ℝ} (h : Dye D r f A) : ContDiff ℝ ∞ f := by
  have m : ContDiff ℝ ∞ (fun z => f (D z)) :=
    contDiff_infty.mpr fun k => contDiff_iff_contDiffAt.mpr fun x => (h.jets k x).smooth
  simpa [Function.comp_def] using m.comp D.symm.contDiff

structure Softens (D : E ≃L[ℝ] E) (f g : E → ℝ) : Prop where
  fix {x c} : (∀ z, ‖z‖ ≤ 1 → f (x + D z) = c) → g x = c
  local_eq {x y} : (∀ z, ‖z‖ ≤ 1 → f (x + D z) = f (y + D z)) → g x = g y

section
variable [Scale] {X : Type} [Model X (fun _ => E)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Normalization frame with smooth representatives both ways. -/
structure Sizing (X E : Type) [Model X (fun _ => E)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  col : X ≃L[𝓡] X
  raw : RepresentativeSequence (E ≃L[ℝ] E)
  forward : SMRep (fun i => raw i) col
  back : SMRep (fun i => (raw i).symm) col.symm

namespace Sizing

/-- Scale a line by a power of N. -/
def line (a : ℝ) : Sizing 𝓡 ℝ where
  col := Units.mk0 _ (cpowN_pos a).ne' • ContinuousLinearEquiv.refl 𝓡 𝓡
  raw i := Units.mk0 _ (scalePower_pos a i).ne' • ContinuousLinearEquiv.refl ℝ ℝ
  forward := (SMRepOn.const (represents_cpowN _)).smul .id
  back := (SMRepOn.const ((represents_cpowN _).inv (cpowN_pos a).ne')).smul .id

variable [ModelNorm X (fun _ => E)]

def prod {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y (fun _ => F)]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y (fun _ => F)]
    (d : Sizing X E) (e : Sizing Y F) : Sizing (X × Y) (E × F) where
  col := d.col.prodCongr e.col
  raw i := (d.raw i).prodCongr (e.raw i)
  forward := (d.forward.comp_univ (SMRepOn.id.fst)).prodMk (e.forward.comp_univ (SMRepOn.id.snd))
  back := (d.back.comp_univ (SMRepOn.id.fst)).prodMk (e.back.comp_univ (SMRepOn.id.snd))

def pi {ι : Type} [Fintype ι] (d : ι → Sizing X E) : Sizing (ι → X) (ι → E) where
  col := .piCongrRight fun j => (d j).col
  raw i := .piCongrRight fun j => (d j).raw i
  forward := SMRepOn.pi fun j => (d j).forward.comp_univ (SMRepOn.id.proj j)
  back := SMRepOn.pi fun j => (d j).back.comp_univ (SMRepOn.id.proj j)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [FiniteDimensional 𝓡 X]

/-- Smooth at radius 1 in normalized coordinates; preservation in
Col is due to positive order gain **per** finite difference. -/
theorem soften (d : Sizing X E)
    {f : X → 𝓡} {dirs : Set X} {R A a ε : ℝ} (Rpos : 0 < R)
    (fits : ∀ v, ‖v‖ ≤ Real.exp R → d.col v ∈ dirs)
    (reg : Regular f) (bounds : ∀ x, JetBound dirs f x A)
    {f₀ : RepresentativeSequence (E → ℝ)} (he : RepOn f₀ f univ)
    (hf : Ev i, Measurable (f₀ i) ∧ ∀ x, ‖f₀ i x‖ ≤ scalePower a i)
    (hε : 0 < ε) :
    ∃ g, SMRep g f ∧
      Ev i, Softens (d.raw i) (f₀ i) (g i) ∧
        Dye (d.raw i) (scalePower ε i)⁻¹ (g i) (scalePower ε i * scalePower a i) := by
  obtain ⟨g, sm, blur⟩ := GBlur.blur Rpos
    (reg.after (RegularOn.id.clm d.col.toContinuousLinearMap))
    (fun _ => JetBound.comp_linear d.col.toContinuousLinearMap (bounds _) fits)
    (f₀ := fun i y => f₀ i (d.raw i y))
    (fun _ _ _ r => he trivial (d.forward.repOn trivial r))
    (hf.mono fun i h =>
      ⟨h.1.comp (d.raw i).continuous.measurable, fun _ => h.2 _⟩) hε
  refine ⟨fun i x => g i ((d.raw i).symm x), (sm.comp_univ d.back).congr
    (fun x _ => congrArg f (d.col.apply_symm_apply x).symm), ?_⟩
  filter_upwards [blur] with i b
  refine ⟨⟨fun h => b.fix ?_, fun h => b.echo ?_⟩, ⟨?_⟩⟩
  · simpa using h
  · simpa using h
  · simpa using b.jets

end Sizing

end

theorem Dye.pull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : E ≃L[ℝ] E}
    {f : E → ℝ} {r A s : ℝ} (h : Dye d r f A) (a : E) (L : F →L[ℝ] E)
    (hr : 0 ≤ r) (hs : 0 < s)
    (hL : ∀ v, ‖v‖ = 1 → ‖d.symm (L v)‖ ≤ r / s)
    {k x} :
    JetBoundAt k 2 s (fun y => f (a + L y)) x A := by
  have m : ‖d.symm.toContinuousLinearMap.comp L‖ * s ≤ r :=
    (le_div_iff₀ hs).mp (ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hr hs.le) hL)
  have j := JetBoundAt.pull (z := x) (a := d.symm a) _ (h.jets k _) m
  simpa only [map_add, ContinuousLinearMap.comp_apply, d.apply_symm_apply,
    ContinuousLinearEquiv.coe_coe] using j

end

/-!
## Smoothing the aperture markers

Preserve marker cores in Col; arrange exact exterior value at all
far-away points. This lets us transfer zone relationships (checked
only at polynomially bounded points) to exact global assertions.
-/

section
open ChamberPackets

variable [Scale] [k : Params]

namespace Tariff

@[scoped trop_rule pay] lemma a (i q) : (bills i).a q = scalePower (k.B q) i := rfl

@[scoped trop_rule pay] lemma v (i) : (bills i).V = scalePower (k.B 1000) i := rfl

@[scoped trop_rule pay] lemma x (i) : (bills i).x 1 = Real.exp (scalePower (k.B 700) i) := by
  change Real.exp (_ ^ ((1 : ℚ) : ℝ)) = _
  rw [Rat.cast_one, Real.rpow_one]

end Tariff

abbrev fee (q : ℚ) (i : ℕ) := (bills i).a q

open scoped Tariff

variable [Separated k]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Pigment (i : ℕ) (d : E ≃L[ℝ] E) (m : E → ℝ) : Prop
    extends Dye d (fee 500 i)⁻¹ m (fee 501 i)

structure Ink (i : ℕ) (d : E ≃L[ℝ] E) (m : E → ℝ) : Prop extends Pigment i d m where
  cut {x} : m x ≠ 1 → ‖x‖ ≤ fee 625 i

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {X : Type} [Model X (fun _ => E)] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [ModelNorm X (fun _ => E)] [FiniteDimensional 𝓡 X]

theorem Mark.ink {f : X → 𝓡} {dirs : Set X} (hf : Mark dirs f)
    (d : Sizing X E) (fits : ∀ v, ‖v‖ ≤ bill 500 → d.col v ∈ dirs)
    (small : Ev i, ∀ v, ‖v‖ ≤ 1 → ‖d.raw i v‖ ≤ 1) :
    ∃ m, SMRep m f ∧ (Ev i, Ink i (d.raw i) (m i)) := by
  obtain ⟨g, r, h⟩ := GBlur.bounded_represents (a := k.B 500) hf.reg.ni
    (fun x => (hf.jet x).norm.trans_lt (by trop [])) Represents.one
    (fun _ => norm_one.trans_le (one_le_scalePower (k.B_pos _).le _))
    (fun i => {x | ‖x‖ < fee 610 i})
    (fun _ => measurableSet_lt (by fun_prop) measurable_const)
    (fun _ x rx ne => rx.eventually_lt ((hf.cut x ne).trans_lt (by trop [])))
  obtain ⟨m, sm, dye⟩ := d.soften (k.B_pos 500) fits hf.reg hf.jet r
    (holds_of_all fun i => ⟨(h i).1, (h i).2.1⟩) (k.B_pos 500)
  refine ⟨m, sm, ?_⟩
  filter_upwards [eventually_funded, small, dye] with i hi small dy
  refine ⟨⟨⟨fun k x => (dy.2.jets k x).weaken (by bank [])⟩⟩, ?_⟩
  intro x ne
  by_contra! large
  refine ne (dy.1.fix ?_)
  intro z hz
  rw [← add_sub_cancel_right x (d.raw i z)] at large
  exact of_not_not fun outside => (by bank [small _ hz, large] :
    ¬ ‖x + d.raw i z‖ < fee 610 i) ((h i).2.2 _ outside)

end

/-! ## The two scales of spatial blur

Core marker has to leave cheap outer gradients, so gets isotropic
blur at 1/[601]. Edge markers (tight A, B, wide W) get the same
anisotropic blur aligned with the intended packet aperture.
-/

abbrev Grid := Fin 3 → ℝ

def planeSize (rate : Fin 3 → ℝ) : Sizing AsymptoticVector3 Grid :=
  Sizing.pi fun j => Sizing.line (-rate j)

inductive Shade where
  | core | edge

abbrev Shade.rate (b : Shade) (j : Fin 3) : ℝ :=
  match b with
  | .core => k.B 601
  | .edge => if j = 2 then k.B 811 else 0.982 * k.B 800

def Shade.size (b : Shade) := planeSize b.rate

def axialSize := Sizing.line (-k.B 811)

lemma fits_axial v (h : ‖v‖ ≤ bill 500) : axialSize.col v ∈ zMark := by
  change ‖cpowN (-k.B 811) * v‖ ≤ (bill 810.8)⁻¹
  rw [norm_mul, norm_cpowN]
  trop [h]

namespace Shade
variable (b : Shade)

omit [Separated k] in
lemma rise (i x j) : b.size.raw i x j = scalePower (-b.rate j) i * x j := rfl

omit [Separated k] in
lemma fall (i x j) : (b.size.raw i).symm x j = (scalePower (-b.rate j) i)⁻¹ * x j := rfl

lemma small : Ev i, ∀ v, ‖v‖ ≤ 1 → ‖b.size.raw i v‖ ≤ 1 := by
  filter_upwards [eventually_funded] with i hi v hv
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j; rw [rise]
  have h := (norm_le_pi_norm v j).trans hv
  unfold rate
  split
  · bank [h]
  · split <;> bank [h]

lemma fits_core v (h : ‖v‖ ≤ bill 500) : ‖core.size.col v‖ ≤ (bill 600)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by trop [])).mpr fun j => ?_
  change ‖cpowN (-k.B 601) * v j‖ ≤ _
  rw [norm_mul, norm_cpowN]
  trop [h, norm_le_pi_norm v j]

lemma fits_edge v (h : ‖v‖ ≤ bill 500) : edge.size.col v ∈ patchMark := by
  refine ⟨(norm_hor_le _).trans ?_, fits_axial _ ((norm_le_pi_norm _ _).trans h)⟩
  refine (pi_norm_le_iff_of_nonneg (by trop [])).mpr fun j => ?_
  change ‖cpowN (-edge.rate j) * v j‖ ≤ _
  rw [norm_mul, norm_cpowN]
  simp only [rate]
  split <;> trop [h, norm_le_pi_norm v j]

end Shade

lemma axial_small : Ev i, ∀ v, ‖v‖ ≤ 1 → ‖axialSize.raw i v‖ ≤ 1 := by
  filter_upwards [eventually_funded] with i hi v hv
  change ‖scalePower (-k.B 811) i * v‖ ≤ _
  bank [hv]

omit [Separated k] in
lemma Pigment.axial {i} {m : ℝ → ℝ} (hm : Pigment i (axialSize.raw i) m) :
    Pigment i (Shade.edge.size.raw i) (fun x => m (x 2)) := by
  let L : Grid →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  refine ⟨⟨fun k x => (hm.jets _ _).precomp L ?_⟩⟩
  exact mul_le_of_le_one_left (inv_nonneg.mpr (scalePower_pos _ _).le)
    (ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one
      (fun x hx => hx ▸ norm_le_pi_norm x 2))

/-! ## A common fine mesh

All markers are exceptionally stable at these dimensions. The spare
room beyond them is used both to get the aperture bounds and for
tick-size margins.
-/

abbrev stride (i : ℕ) := scalePower (-0.983 * k.B 800) i

structure Fine (i : ℕ) (v : Grid) : Prop where
  all : ‖v‖ ≤ stride i
  z : ‖v 2‖ ≤ (fee 812 i)⁻¹

-- The bank tactic uses Funded for search, even if not for the certificate.

variable {b : Shade} {i : ℕ} [Funded i]

section

omit [Funded i]

theorem Fine.of_norm {v} (h : ‖v‖ ≤ (fee 812 i)⁻¹) : Fine i v :=
  ⟨by bank [h], (norm_le_pi_norm v 2).trans h⟩

theorem Fine.normal {v} (h : Fine i v) (b : Shade) :
    ‖(b.size.raw i).symm v‖ ≤ (fee 701 i)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by bank [])).mpr fun j => ?_
  have h₀ := (norm_le_pi_norm v j).trans h.all
  rw [Shade.fall]
  unfold Shade.rate
  split
  · bank [h₀]
  · split
    · subst j; bank [h.z]
    · bank [h₀]

theorem Pigment.steady {m} (h : Pigment i (b.size.raw i) m)
    {x y} (d : Fine i (y - x)) : ‖m y - m x‖ ≤ (fee 700.5 i)⁻¹ := by
  let L := b.size.raw i
  have t := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (h.jets 1 z).smooth.differentiableAt (by simp))
    (fun z _ => (h.jets 1 z).fderiv_le (by bank []) le_rfl)
    (mem_univ (L.symm x)) (mem_univ (L.symm y))
  simp only [L, ContinuousLinearEquiv.apply_symm_apply, ← map_sub] at t
  bank [t, d.normal b]

end

theorem Pigment.tap {m} (h : Pigment i (b.size.raw i) m)
    {x y} (d : Fine i (y - x)) : m y ≤ m x + 0.001 :=
  sub_le_iff_le_add'.mp <| (le_abs_self _).trans <| (h.steady d).trans (by bank [])

end

/-!
## Levels, tapers, and aperture for the camera

Jet bounds in the blur frames give cheap jet bounds along the
aperture displacements after a smooth cutoff, even accounting for
the narrowest transition (one camera tick).
-/

open ChamberPackets
open scoped Tariff

section
variable {p : CostBounds} (c : Camera p) (z : ℝ)

lemma disp_z (v) : (displacement c z v).1 2 = p.V⁻¹ * v.1 2 := by
  simp [displacement_apply, Prod.fst_sum, c.gen_vertical]

variable [p.Ready]

lemma disp_space v : ‖(displacement c z v).1‖ ≤ 32 * p.rx * ‖v‖ := by
  let g := c.gen (c.lane z)
  have hop : ‖∑ i, v.2 i • (g i).1‖ ≤ 21 * (‖v‖ * p.rx) := by
    have card : (Finset.univ : Finset Gen).card = 21 := by simp [Gen, AngIdx]
    refine (norm_sum_le_of_le _ (n := fun _ => ‖v‖ * p.rx) (fun i _ => ?_)).trans ?_
    swap
    · simp only [Finset.sum_const, card, nsmul_eq_mul, Nat.cast_ofNat, le_rfl]
    · exact (norm_smul_le ..).trans <| mul_le_mul
        ((norm_le_pi_norm _ _).trans (norm_snd_le _))
          (c.gen_horiz _ _) (norm_nonneg _) (norm_nonneg _)
  have lead : ‖p.V⁻¹ • v.1‖ ≤ ‖v‖ * p.rx := by spend [norm_fst_le v]
  rw [displacement_apply, Prod.fst_add, Prod.fst_sum]
  refine (norm_add_le ..).trans ((add_le_add lead hop).trans ?_)
  have := mul_nonneg (norm_nonneg v) p.rx_pos.le
  linarith only [this]

lemma disp_compensate (v) (j) :
    (displacement c z v).2 j + c.phase (c.lane z) (displacement c z v).1 j =
      c.phase (c.lane z) (p.V⁻¹ • v.1) j + v.2 (.inr j) * p.ra j := by
  apply (div_left_inj' (p.ra_pos j).ne').mp
  rw [← c.coord_inr, displacement_apply, map_add, map_sum, c.coord_inr, add_div]
  simp [c.coord_gen, add_div, -Fintype.sum_sum_type, (p.ra_pos j).ne']

end

def vectorGrid : R3 ≃L[ℝ] Grid := PiLp.continuousLinearEquiv 2 _ _

lemma grid_norm (x : R3) : ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le x)

/-- Threshold for a camera level. -/
def threshold (l : ℝ) := l / 4096 - 0.1

lemma threshold_bounds {l} (h : l ∈ levels) :
    -0.3 ≤ threshold l ∧ threshold l ≤ 0.2 := by
  unfold threshold
  constructor
  · linarith only [h.1]
  · linarith only [h.2]

variable [Scale] [k : Params] {i : ℕ}

/-- Cutoff as a function on the palette grid. -/
def veil (i) (m : Grid → ℝ) (l : ℝ) (x : Grid) :=
  Real.smoothTransition (fee 700.01 i • (threshold (l + (bills i).tick) - m x))

def layer (i : ℕ) (m : Grid → ℝ) : Layer where
  mark x := m x.ofLp
  zone l := {x | m x.ofLp ≤ threshold l}
  cut l x := veil i m l x.ofLp

abbrev veilRadius (i) := (fee 700.02 i)⁻¹ * (fee 500 i)⁻¹

variable {b : Shade} {m : Grid → ℝ}

lemma veil_mem (l x) : (layer i m).cut l x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma veil_support (l) :
    Function.support ((layer i m).cut l) ⊆ (layer i m).zone (l + (bills i).tick) := by
  intro x hx
  change m x.ofLp ≤ _
  by_contra! large
  exact hx (Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (scalePower_pos _ _).le (sub_nonpos.mpr large.le)))

abbrev Shade.charge (b : Shade) (i : ℕ) : ℝ :=
  match b with
  | .core => fee 700.1 i
  | .edge => fee 813 i

abbrev stop (i) := fee 700.04 i

section
variable [Separated k] [Funded i]

lemma Shade.unit_bound (b : Shade) (v : Grid) (hv : ‖v‖ ≤ 1) :
    ‖(b.size.raw i).symm v‖ ≤ veilRadius i / (36 / b.charge i) := by
  have c : 0 < b.charge i := by cases b <;> bank []
  refine (pi_norm_le_iff_of_nonneg (by bank [c])).mpr fun j => ?_
  have vj := (norm_le_pi_norm v j).trans hv
  rw [Shade.fall]
  cases b with
  | core => bank [vj]
  | edge => simp only [Shade.rate]; split <;> bank [vj]

variable [(bills i).Ready] (c : Camera (bills i))

lemma disp_fine (z) {v} (hv : ‖v‖ ≤ stop i) :
    Fine i (displacement c z v).1.ofLp :=
  ⟨(grid_norm _).trans ((disp_space ..).trans (by bank [hv])),
    by rw [disp_z]; bank [PiLp.norm_apply_le v.1 2, norm_fst_le v, hv]⟩

end

namespace Pigment

variable (h : Pigment i (b.size.raw i) m)
include h

lemma ok : (layer i m).Ok where
  smooth := h.smooth.comp vectorGrid.contDiff
  low hl _ hx := le_trans hx (threshold_bounds hl).1
  high hl _ hx := le_trans hx ((threshold_bounds hl).2.trans (by norm_num))

lemma cut_smooth (l) : ContDiff ℝ ∞ ((layer i m).cut l) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub h.ok.smooth).const_smul _)

variable [Separated k] [Funded i]

lemma veil_dye (l) :
    Dye (b.size.raw i) (veilRadius i) (veil i m l) 36 := by
  constructor
  intro k x
  have j := h.jets k x
  refine (jetAt_smoothTransition _).comp'
    ((contDiffAt_const.sub j.smooth).const_smul _) ?_
  rw [jetSeminorm_const_smul _ (contDiffAt_const.sub j.smooth)]
  rw [jetSeminorm_const_sub j.smooth]
  have t := j.taper (s := veilRadius i) (by bank []) (by bank [])
  exact (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans (by bank [])

lemma slope (l x) :
    ‖fderiv ℝ ((layer i m).cut l) x‖ ≤ b.charge i := by
  have c : 0 < b.charge i := by cases b <;> bank []
  have r : 0 < 36 / b.charge i := by bank [c]
  have j := (h.veil_dye l).pull (k := 1) (x := x) 0 vectorGrid.toContinuousLinearMap
    (by bank []) r (fun v hv => b.unit_bound _ ((grid_norm v).trans hv.le))
  simp only [zero_add] at j
  exact (j.fderiv_le r le_rfl).trans (by bank [c])

lemma margin {l x} (hx : x ∈ (layer i m).zone l) :
    ∀ y ∈ Metric.closedBall x (fee 814 i)⁻¹, (layer i m).cut l y = 1 := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  change m x.ofLp ≤ _ at hx
  have u : Fine i (y.ofLp - x.ofLp) :=
    .of_norm ((grid_norm (y - x)).trans (by bank [hy]))
  apply Real.smoothTransition.one_of_one_le
  apply (div_le_iff₀' (by bank [])).mp
  have t := (le_abs_self _).trans (h.steady u)
  have room : 1 / fee 700.01 i + (fee 700.5 i)⁻¹ ≤ (bills i).tick / 4096 := by bank []
  unfold threshold at hx ⊢
  linarith only [hx, t, room]

variable [(bills i).Ready] (c : Camera (bills i))

lemma aperture (l) :
    Aperture c (stop i) (blank ((layer i m).cut l)) 36 := by
  intro z x _ k v _
  exact (h.veil_dye l).pull x.1.ofLp (vectorGrid.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ..).comp (displacement c z))) (by bank []) (by bank []) fun w hw =>
      ((disp_fine c z (v := w) (by bank [hw])).normal b).trans (by bank [])

lemma nest :
    (layer i m).toNest.Ok c ∧
      ∀ l, Super c 400 (blank ((layer i m).cut l)) (fee 878.3 i) := by
  have charge : b.charge i ≤ fee 814.5 i := by cases b <;> bank []
  have aux l := Lab.mask c _ (h.cut_smooth l)
    (fun _ _ hx k v hv => (h.aperture c l _ _ hx k v hv).weaken (by bank []))
    (fun x => (abs_of_nonneg (veil_mem l x).1).trans_le
      ((veil_mem l x).2.trans (by bank [])))
    (fun x => (h.slope l x).trans charge)
  refine ⟨{
    mono := ?_
    closed := fun _ => isClosed_le h.ok.smooth.continuous continuous_const
    margin := fun _ _ hx _ hy => veil_support _ (ne_zero_of_eq_one (h.margin hx _ hy))
    mem := fun _ => veil_mem _
    one := fun _ _ hx => mem_of_superset (Metric.closedBall_mem_nhds _ (by bank []))
      (fun _ hy => h.margin hx _ hy)
    supp := fun _ => veil_support _
    ultra := fun _ => (aux _).1
    grad := fun _ => (aux _).2.1
    }, fun l => (aux l).2.2⟩
  intro l r le x hx
  have lt : threshold l ≤ threshold r := by unfold threshold; gcongr
  exact le_trans hx lt

end Pigment
end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
