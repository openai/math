module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Compare.Sheet
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac

/-!
# Comparison for smooth kernels

For far integrals in graph variables we evaluate functions of the state
value: position, inverse matrix, Jacobian, physical impulse. Here are
their bounds through two derivatives **in the state argument** (no
control on physical derivatives of the solution is used).

These bounds give comparison for the integrands through first variation (secants).
The weights controlling the kernels need only be integrable provided we
can keep using the same weight when the physical arguments vary on the
inverse-depth scale.

This is the calculation around the far kernel estimate in Paper I's
comparison of induced velocities.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer.Compare

open Analysis.AsymptoticField _root_.MeasureTheory Set
open scoped Topology ContDiff FastVector

section
/-! ## State derivatives -/

lemma Sheet.Fits.c {s : Sheet} (hf : s.Fits) :
    s.fr.c s.t = s.R ^ (0.05 : ℝ) := by
  rw [Frame.c, hf.frame]
  rfl

private def increment (s : Sheet) (u z : GS) : R3 :=
  (s.R⁻¹ * (s.fr.c s.t)⁻¹ * GS.s (u - z)) • ez

private lemma shift {s : Sheet} (hf : s.Fits) (x : R3) (u z : GS) :
    s.fr.flat s.t x z = s.fr.flat s.t x u + s.fr.ax s.t (increment s u z) := by
  simp only [Frame.flat, Frame.k, hf.frame, Bool.false_eq_true, ↓reduceIte]
  rw [increment, map_sub, Chart.ax, smul_apply, map_smul, vertScale_ez,
    smul_smul, smul_smul]
  rw [sub_add, ← sub_smul, mul_assoc s.R⁻¹, mul_inv_cancel_left₀ hf.pos.ne']
  congr 2
  ring

variable [Scale]

namespace Background

variable {s : RepresentativeSequence Sheet} (hs : Background s)
include hs

lemma invDepth : (depth s)⁻¹ ≼ 1 := by growth [hs.deep]

lemma c_factor : (fun i => ((s i).fr.c (s i).t)⁻¹) ≺ 1 := by
  have h : Ev i, (s i).fr.c (s i).t = depth s i ^ (0.05 : ℝ) :=
    hs.fit.mono fun _ hf => hf.c
  growth [hs.deep, hs.Rpos, h]

private lemma increment_high (u : RepresentativeSequence GS) :
    HAt (.upto 2) 2 1 (fun i => increment (s i) (u i)) u (depth s)⁻¹ := by
  have h : Jet2 1 (fun i z => u i - z) u 1 :=
    ⟨(HAt.const u).sub .id, by simp only [sub_self]; exact Growth.zero⟩
  have c : (fun i => (s i).R⁻¹ * ((s i).fr.c (s i).t)⁻¹) ≼ (depth s)⁻¹ := by
    growth [hs.c_factor]
  exact ((((GJetAt.const c).mul (h.map_const GS.s)).smul
    (.const (Growth.const ez))).weaken (by growth)).toHAt

section Shift

variable {x : RepresentativeSequence R3} (hx : Valid s x) (u : RepresentativeSequence GS) (hu : u ≼ 1)
include hx

/-- Transfer a jet estimate in chart axes to the shifted label.
The axes increment only costs `1/R` (we don't need the extra factor
`R^(-0.05)` here), so high-only estimates gain that factor. -/
private lemma transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : RepresentativeSequence (R3 → E)) (r B : RepresentativeSequence ℝ)
      (hr : (1 : RepresentativeSequence ℝ) ≼ r) (hb : B ≼ 1)
    (hf : Ev i, 0 ≤ r i ∧ ∀ k, ∀ y ∈ (s i).fr.dom,
      JetBoundAt k 2 (r i) (fun z => f i (y + (s i).fr.ax (s i).t z)) 0 (B i)) :
    let g (i : ℕ) (z : GS) := f i ((s i).fr.flat (s i).t (x i) z)
    Jet2 1 g u 1 ∧ HAt (.upto 2) 2 1 g u (depth s)⁻¹ := by
  intro g
  let y (i : ℕ) := (s i).fr.flat (s i).t (x i) (u i)
  let obs (i : ℕ) (z : R3) := f i (y i + (s i).fr.ax (s i).t z)
  let inc (i : ℕ) := increment (s i) (u i)
  have ho : Jet2 1 obs (fun i => inc i (u i)) 1 := by
    refine GJetAt.of_jetNorm (fun k _ => ⟨r, B, hr, hb, ?_⟩)
    have hx := hx.flat
    internal i
    rw [abs_of_nonneg hf.1]
    simp only [inc, increment, sub_self, map_zero, mul_zero, zero_smul]
    exact hf.2 _ _ (hx _)
  have e : Ev i, g i =ᶠ[𝓝 (u i)] fun z => obs i (inc i z) :=
    hs.fit.mono fun _ h => Filter.Eventually.of_forall fun z =>
      congrArg _ (shift h _ _ z)
  have hi : HAt (.upto 2) 2 1 inc u (depth s)⁻¹ := hs.increment_high u
  have hh := ho.rescale hs.invDepth
  rw [mul_one] at hh
  exact ⟨(ho.comp (hi.weaken hs.invDepth)).congr e, (hh.comp hi).congr e⟩

private lemma place_high :
    HAt (.upto 2) 2 1 (fun i => (s i).place (x i)) u (depth s)⁻¹ := by
  refine (hs.transfer hx u (fun i => (s i).fr.F (s i).t)
    (fun i => (s i).K⁻¹) _ (by growth [hs.cheap, hs.Kone]) hs.cheap ?_).2
  exact hs.fit.mono fun _ hf =>
    ⟨inv_nonneg.mpr (zero_le_one.trans hf.bounds.one),
      fun _ _ hy => hf.bounds.gev _ hf.time _ hy _⟩

lemma axes_jet :
    Jet2 1 (fun i => (s i).axes (x i)) u 1 := by
  refine (hs.transfer hx u (fun i => (s i).fr.L (s i).t)
    (fun i => (4 * (s i).K)⁻¹) (fun i => 4 * (s i).K ^ 2)
    (by growth [hs.cheap, hs.Kone]) (by growth [hs.cheap]) ?_).1
  refine hs.fit.mono fun i hf => ⟨?_, fun _ _ hy => hf.bounds.jet_L hf.time hy _⟩
  have := hf.bounds.one
  positivity

private lemma axes_inv_jet :
    Jet2 1 (fun i z => ((s i).axes (x i) z).inverse) u 1 := by
  refine (hs.transfer hx u (fun i y => ((s i).fr.L (s i).t y).inverse)
    (fun i => (4 * (s i).K)⁻¹) (fun i => 160 * (s i).K ^ 4)
    (by growth [hs.cheap, hs.Kone]) (by growth [hs.cheap]) ?_).1
  refine hs.fit.mono fun i hf => ⟨?_, fun _ _ hy => hf.bounds.jet_inverse_L hf.time hy _⟩
  have := hf.bounds.one
  positivity

include hu

lemma place_gap :
    (fun i => (s i).place (x i) (u i) - (s i).fr.F (s i).t (x i)) ≼ (depth s)⁻¹ := by
  have h := HAt.lipschitz_segment (x := 0) (y := u)
    (fun z _ => hs.place_high hx z)
    one_mem_two unit_nonzero
  rw [sub_zero, div_one] at h
  refine (h.trans (by growth [hu])).congr ?_
  exact holds_of_all fun i => by simp [Sheet.place, Frame.flat]

lemma offset_jet :
    Jet2 1 (fun i => (s i).offset (x i)) u 1 := by
  have h : Jet2 1 (fun i z => (s i).place (x i) z - (s i).fr.F (s i).t (x i)) u (depth s)⁻¹ :=
    ⟨(hs.place_high hx u).sub (.const _), hs.place_gap hx u hu⟩
  exact ((GJetAt.const (Growth.refl (depth s))).smul h).weaken (by growth)

lemma imp_jet :
    Jet2 1 (fun i => (s i).imp (x i)) u (depth s ^ 2)⁻¹ := by
  have h := (hs.axes_inv_jet hx u).map_const (transpCLM ℝ)
  have m : Jet2 1 (fun _ z => GS.m z) u 1 :=
    (GJetAt.id hu (Growth.refl 1)).map_const GS.m
  refine ((GJetAt.const (Growth.refl (depth s ^ 2)⁻¹)).smul (h.clm_apply m)).weaken
    ?_
  growth

end Shift

section Jacobian

variable (u : RepresentativeSequence GS) (hu : u ≼ 1)
include hu

lemma jac_jet : Jet2 1 (fun i => (s i).jac) u 1 ∧ (Ev i, 0 < (s i).jac (u i)) := by
  have hj : Jet2 1 (fun _ z => GS.j z 2) u 1 :=
    ((GJetAt.id hu (Growth.refl 1)).map_const GS.j).map_const (EuclideanSpace.proj 2)
  have small : Ev i, |((s i).fr.c (s i).t)⁻¹ * GS.j (u i) 2| ≤ 1 / 2 := by
    growth [hs.c_factor, hj.value]
  have denom : Ev i, 1 / 2 ≤ 1 + ((s i).fr.c (s i).t)⁻¹ * GS.j (u i) 2 :=
    small.mono fun _ h => (by norm_num : (1 : ℝ) / 2 ≤ 1 + -(1 / 2)).trans
      (add_le_add le_rfl (abs_le.mp h).1)
  refine ⟨?_, denom.mono fun _ h => inv_pos.mpr (lt_of_lt_of_le (by norm_num) h)⟩
  have h := GJetAt.one.add (((GJetAt.const hs.c_factor.growth).mul hj).weaken (by growth))
  exact (h.inv unit_nonzero (by growth [denom])).weaken (by growth)

end Jacobian
end Background

/-! ## Integrals -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kernel at observation point `o`. Its jet estimate should hold with the
same weight even if the argument changes on scale `1/R`. -/
structure Tame (s : RepresentativeSequence Sheet) (o : RepresentativeSequence R3)
    (k : RepresentativeSequence (R3 → R3 →L[ℝ] E))
    (w : RepresentativeSequence (R3 → ℝ)) (B : RepresentativeSequence ℝ) : Prop where
  continuous : Ev i, Continuous (k i)
  int : Ev i, IntegrableOn (w i) (s i).cell volume
  nonneg : Ev i, ∀ y ∈ (s i).cell, 0 ≤ w i y
  mass : (fun i => ∫ y in (s i).cell, w i y) ≼ 1
  jet (y : RepresentativeSequence R3) (hy : Ev i, y i ∈ (s i).cell)
      (z : RepresentativeSequence R3) (hz : z - (o - y) ≼ (depth s)⁻¹) :
    Jet2 (depth s)⁻¹ k z (fun i => B i * w i (y i))

/-- Physical integrand at an observation point perturbed by `v/R`. -/
def integrand (s : Sheet) (o : R3) (k : R3 → R3 →L[ℝ] E)
    (m : R3 → R3) (v : R3) (y : R3) : E :=
  k (o + s.R⁻¹ • v - y) (m y)

private def pulled (s : Sheet) (o : R3) (k : R3 → R3 →L[ℝ] E)
    (a : Sample) (v : R3) (x : R3) : E :=
  |s.jac (a.g x)| • integrand s o k a.m v (s.place x (a.g x))

/-- `pulled`, as a function of the state and observation displacement. -/
private def expression (s : Sheet) (o : R3) (k : R3 → R3 →L[ℝ] E)
    (x : R3) (z : GS × R3) : E :=
  s.jac z.1 • k (o + s.R⁻¹ • z.2 - s.place x z.1) (s.imp x z.1)

omit [Scale] in
private lemma integrable {s : Sheet} {m : R3 → R3}
    {k : R3 → R3 →L[ℝ] E} (hm : Continuous m) (hk : Continuous k) (o v : R3) :
    IntegrableOn (integrand s o k m v) s.cell volume := by
  apply continuous_integrableOn_perBox
  exact (hk.comp (continuous_const.sub continuous_id)).clm_apply hm

variable {s : RepresentativeSequence Sheet} {o : RepresentativeSequence R3}
  {k : RepresentativeSequence (R3 → R3 →L[ℝ] E)}
  {w : RepresentativeSequence (R3 → ℝ)} {B : RepresentativeSequence ℝ}

private lemma Tame.mass_on (hk : Tame s o k w B) {D : RepresentativeSequence (Set R3)}
    (hm : Ev i, MeasurableSet (D i)) (hd : Ev i, D i ⊆ (s i).cell) :
    (fun i => ∫ y in D i, w i y) ≼ 1 := by
  apply hk.mass.mono
  have hi := hk.int
  have hn := hk.nonneg
  internal i
  have hs : MeasurableSet (s i).cell := measurableSet_perBox _
  rw [Real.norm_of_nonneg (setIntegral_nonneg hm (fun y hy => hn y (hd hy))),
    Real.norm_of_nonneg (setIntegral_nonneg hs hn)]
  exact setIntegral_mono_set hi ((ae_restrict_mem hs).mono hn) hd.eventuallyLE


private lemma expression_jet (hs : Background s) (hk : Tame s o k w B)
    {x : RepresentativeSequence R3} (hx' : Ev i, x i ∈ (s i).region)
    (z : RepresentativeSequence (GS × R3)) (hz : z ≼ 1) :
    Jet2 1 (fun i => expression (s i) (o i) (k i) (x i)) z
      (fun i => B i / (s i).R ^ 2 * w i ((s i).fr.F (s i).t (x i))) := by
  let u i := (z i).1
  let v i := (z i).2
  let y i := (s i).fr.F (s i).t (x i)
  have hu : u ≼ 1 := by growth [hz]
  have hv : v ≼ 1 := by growth [hz]
  have hx := hs.valid hx'
  have hy : Ev i, y i ∈ (s i).cell := by
    have hx := hx.dom
    have hs := hs.fit
    internal i
    exact hs.fits.mem_box_F hs.time hx
  have harg :
      (fun i => o i + (s i).R⁻¹ • v i - (s i).place (x i) (u i)) - (o - y) ≼ (depth s)⁻¹ := by
    have hv' := (Growth.refl (depth s)⁻¹).smul hv
    rw [mul_one] at hv'
    apply (hv'.sub (hs.place_gap hx u hu)).congr
    refine holds_of_all fun i => ?_
    simp only [y, depth, Pi.sub_apply, Pi.inv_apply]
    abel
  have id_jet : Jet2 1 (fun _ p => p) z 1 := GJetAt.id hz (Growth.refl _)
  have observation := (GJetAt.const (Growth.refl (depth s)⁻¹)).smul id_jet.snd
  rw [mul_one] at observation
  have first := id_jet.fst.toHAt
  have kernel := (hk.jet _ hy _ harg).comp (x := z)
    (((HAt.const o).add observation.toHAt).sub ((hs.place_high hx u).comp first))
  exact (((hs.jac_jet u hu).1.comp first).smul
    (kernel.clm_apply ((hs.imp_jet hx u hu).comp first))).weaken (by growth)

namespace Compared

variable {a : Bool → Bool → RepresentativeSequence Sample}
  {Δ h : RepresentativeSequence ℝ} {v : Bool → Bool → RepresentativeSequence R3}
  (hc : Compared s a Δ h) (hk : Tame s o k w B) (hv : Grid Δ h v 1)
include hc hk hv

private lemma pulled_grid (x : RepresentativeSequence R3) (hx : Ev i, x i ∈ (s i).region) :
    Grid Δ h (fun j b i => pulled (s i) (o i) (k i) (a j b i) (v j b i) (x i))
      (fun i => B i / (s i).R ^ 2 * w i ((s i).fr.F (s i).t (x i))) := by
  have hg := hc.state x hx
  apply ((hg.prod hv).map hc.allowance hc.step (expression_jet hc.toBackground hk hx)).congr
  simp only [holds_all_fin]
  intro j b
  have hj := (hc.jac_jet _ (hg.size j b)).2
  have ha := hc.ok
  internal i
  simp only [pulled, integrand, expression, abs_of_pos hj, (ha j b).impulse _ hx]

/-- Change variables in the core integral for each fluid and parameter;
use the flat change of variables also, to bound mass of the common weight. -/
private lemma core :
    Grid Δ h
      (fun j b i => ∫ y in (s i).core, integrand (s i) (o i) (k i) (a j b i).m (v j b i) y)
      (B / depth s ^ 2) := by
  have hs := hc.fit
  have ha := hc.ok
  have pulled_bound : Grid Δ h
      (fun j b i => ∫ x in (s i).labels, pulled (s i) (o i) (k i) (a j b i) (v j b i) x)
      (B / depth s ^ 2) := by
    refine Grid.setIntegral (w := fun i x => w i ((s i).fr.F (s i).t x))
      (hs.mono fun _ hf => hf.chg.md) ?_ ?_ ?_ ?_ ?_
    · have hi := hk.int
      internal i
      simpa only [abs_one, one_smul] using hs.chg.integrable (hi.mono_set hs.sub)
    · have hn := hk.nonneg
      internal i
      exact fun x hx => hn _ (hs.sub (hs.chg.mapsTo hx))
    · have hm := hk.mass_on (hs.mono fun _ hf => hf.chg.mc) (hs.mono fun _ hf => hf.sub)
      apply hm.congr
      internal i
      simpa only [abs_one, one_smul] using hs.chg.integral (w i)
    · have hk' := hk.continuous
      internal i
      intro j b
      exact (ha j b).chg.integrable ((integrable (ha j b).reg.continuous hk' _ _).mono_set hs.sub)
    · exact fun x hx => hc.pulled_grid hk hv x (hx.mono fun _ h => h.1)
  apply pulled_bound.congr
  internal i
  exact fun j b => ((ha j b).chg.integral _).symm

/-- The main comparison estimate: values, secants, fluid differences of
values and of secants. Integrate impulse against a smooth kernel and gain
R⁻² from undoing the core impulse normalization. We allow perturbed
observation points (may vary with scenario). -/
lemma weak :
    Grid Δ h
      (fun j b i => ∫ y in (s i).cell, integrand (s i) (o i) (k i) (a j b i).m (v j b i) y)
      (B / depth s ^ 2) := by
  have ha := hc.ok
  have hs := hc.fit
  have hk' := hk.continuous
  let D i := (s i).cell \ (s i).core
  -- On the exterior each scenario separately pays for the mixed comparison.
  have he : Grid Δ h
      (fun j b i => ∫ y in D i, integrand (s i) (o i) (k i) (a j b i).m (v j b i) y)
      (B / depth s ^ 2) := by
    have hm : Ev i, MeasurableSet (D i) :=
      hs.mono fun _ h => (measurableSet_perBox _).diff h.chg.mc
    refine Grid.setIntegral hm (hk.int.mono fun _ h => h.mono_set sdiff_subset)
      (hk.nonneg.mono fun _ h y hy => h y hy.1)
      (hk.mass_on hm (holds_of_all fun _ => sdiff_subset)) ?_ ?_
    · internal i
      exact fun j b => (integrable (ha j b).reg.continuous hk' _ _).mono_set sdiff_subset

    intro y hy
    refine Grid.of_small hc.allowance hc.step fun j b => ?_
    have hz : (fun i => o i + (s i).R⁻¹ • v j b i - y i) - (o - y) ≼ (depth s)⁻¹ := by
      have h := (Growth.refl (depth s)⁻¹).smul (hv.size j b)
      rw [mul_one] at h
      exact h.congr (holds_of_all fun _ => by simp)
    refine ((hk.jet y (hy.mono fun _ h => h.1) _ hz).value.mul_bound (hc.exterior y hy j b)
      (holds_of_all fun _ => ContinuousLinearMap.le_opNorm _ _)).trans (by growth)

  apply (he.add (hc.core hk hv)).congr
  internal i
  intro j b
  exact eq_sub_iff_add_eq.mp (setIntegral_sdiff hs.chg.mc
    (integrable (ha j b).reg.continuous hk' _ _) hs.sub)

end Compared
end

/-!
## The far kernel comparison

Paper I, far part of the induced velocity. For far velocity we get the
rate R⁻²; for normalized velocity or the gradient of velocity, R⁻¹.
That will give plenty of gain for the bootstrap.
-/

/-- The far velocity obtained from the vorticity. -/
def Sample.far (a : Sample) (s : Sheet) (r : ℝ) : R3 → R3 :=
  biotSavart s.L a.ω - biotSavart r a.ω

/-! ### A radial weight for the kernel -/

open Arena

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Radial

variable [Scale] {s : RepresentativeSequence Sheet} {r : RepresentativeSequence ℝ}

private lemma split_power (hr : Split s r) {o y z : RepresentativeSequence R3}
    (hz : z - (o - y) ≼ (depth s)⁻¹) {C t : ℝ} {B : RepresentativeSequence ℝ}
    (ht : (t = 0 ∧ B = 1) ∨ (t = 0 - 1 ∧ B = depth s)) (hR : Ev i, 0 < depth s i) :
    (fun i => 2 * C * (max ‖z i‖ (r i / 4)) ^ (t - ((3 : ℕ) : ℝ))) ≼
      (fun i => B i * weight (r i) (o i) (y i)) := by
  have hd : Ev i, dist (o i) (y i) ≤ ‖z i‖ + ‖(z - (o - y)) i‖ :=
    holds_of_all fun i => by
      simpa only [dist_eq_norm, Pi.sub_apply, sub_sub_cancel] using
        norm_sub_le (z i) (z i - (o i - y i))
  have hp := hr.interval.mono fun _ h => h.1
  have hmax : (fun i => max (dist (o i) (y i)) (r i)) ≼ (fun i => max ‖z i‖ (r i / 4)) := by
    growth [hz, hd, hp, hr.lower]
  unfold weight
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast
  · growth [hp, hmax]
  · growth [hp, hmax, hr.lower, hR]

private lemma tame [RieszTheory] (hs : Background s) (hr : Split s r)
    {o : RepresentativeSequence R3} (ho : Ev i, ‖o i‖ ≤ (s i).L / 10)
    {t C : ℝ} {K : ℝ → R3 → R3 →L[ℝ] E} (hk : RieszBound t C K) {B : RepresentativeSequence ℝ}
    (ht : (t = 0 ∧ B = 1) ∨ (t = 0 - 1 ∧ B = depth s)) :
    Tame s o (fun i => kernelTail K (s i).L (r i)) (fun i => weight (r i) (o i)) B := by
  have hint := (hr.interval.and ho).mono fun _ h => weight_integral h.1.1 h.1.2 h.2
  constructor
  · exact holds_of_all fun _ => (hk.tail_smooth ..).continuous
  · exact hint.mono fun _ h => h.1
  · exact holds_of_all fun _ y _ => weight_nonneg _ _ y
  · unfold Sheet.cell
    growth [hint.mono fun _ h => h.2, hr.log]
  intro y _ z hz
  have hint := hr.interval
  refine GJetAt.of_jetNorm (fun k _ => ⟨(fun i => max ‖z i‖ (r i / 4) / C), _, ?_,
    split_power (C := C) hr hz ht hs.Rpos, ?_⟩)
  · growth [hr.lower, hint, show Ev _, 0 < C from holds_of_all fun _ => hk.pos]
  · internal i [hint]
    have := hk.pos
    rw [abs_of_nonneg (by positivity)]
    exact hk.tail_jetNorm (.inr hint.2) _ _

end Radial

/-! ### Kernel identities -/

private lemma kconv_eq {t C : ℝ} {K : ℝ → R3 → R3 →L[ℝ] E} (hk : RieszBound t C K)
    {s : Sheet} (hs : s.Fits) {r : ℝ} (hr : 0 < r) (hL : r ≤ s.L) (m : R3 → R3)
    (x : R3) (u : GS) (hx : s.fr.flat s.t x u ∈ s.fr.dom) :
    (∫ y in s.cell, integrand s (s.fr.F s.t x) (kernelTail K s.L r) m (s.offset x u) y) =
      kconv (kernelTail K s.L r) m (s.place x u) := by
  simp only [integrand, ← hs.place_eq]
  exact restrictCell hk hr hL m (hs.fits.small _ hs.time _ hx)

private lemma beta_eq {s : Sheet} (hs : s.Fits) (v : R3 → R3) (x : R3) (u : GS) :
    s.fr.beta s.t (s.fr.flat s.t x u) v =
      (s.R • v (s.place x u), (fderiv ℝ v (s.place x u)).comp (s.axes x u)) := by
  dsimp only [Frame.beta, Frame.b, Sheet.axes, Sheet.place]
  rw [hs.frame, ite_eq_right (by decide), inv_inv, s.fr.col_graph hs.frame hs.pos.ne',
    ContinuousLinearMap.comp_smul]
  rw [Prod.smul_mk, smul_inv_smul₀ hs.pos.ne']

variable [KernelTheory]

namespace Sample.On

variable {s : Sheet} {a : Sample} (ha : a.On s) (hs : s.Fits) {r : ℝ} (hr : 0 < r)
include ha hs hr

private lemma far_eq : a.far s r = kconv (kernelTail lerayKernel s.L r) a.m := by
  rw [Sample.far, ← ha.identity, biotSavart_tail_curl ha.reg
    (.inl hs.fits.pos) hr, add_sub_cancel_left]

lemma far_smooth : ContDiff ℝ ∞ (a.far s r) := by
  rw [ha.far_eq hs hr]
  exact (lerayKernel_bound.fderiv_tail_conv ha.reg.continuous (.inl hs.fits.pos) hr).1

private lemma far_deriv : fderiv ℝ (a.far s r) =
    kconv (kernelTail (fun L => kd (lerayKernel L)) s.L r) a.m := by
  rw [ha.far_eq hs hr]
  exact (lerayKernel_bound.fderiv_tail_conv ha.reg.continuous (.inl hs.fits.pos) hr).2

end Sample.On

/-! ### Estimates at observation points -/

namespace Compared

variable [Scale]
variable {s : RepresentativeSequence Sheet}
  {a : Bool → Bool → RepresentativeSequence Sample} {r Δ h : RepresentativeSequence ℝ}
    (hc : Compared s a Δ h) (hr : Split s r)
    {x : RepresentativeSequence R3} (hx : Valid s x)
    {u : Bool → Bool → RepresentativeSequence GS} (hu : Grid Δ h u 1)
include hc hr hx hu


private lemma kconv_grid {t C : ℝ} {K : ℝ → R3 → R3 →L[ℝ] E}
    (hk : RieszBound t C K) {B : RepresentativeSequence ℝ}
    (ht : (t = 0 ∧ B = 1) ∨ (t = 0 - 1 ∧ B = depth s)) :
    Grid Δ h (fun j b i => kconv (kernelTail K (s i).L (r i)) (a j b i).m
      ((s i).place (x i) (u j b i))) (B / depth s ^ 2) := by
  have hv := hu.map hc.allowance hc.step (hc.offset_jet hx)
  have hs := hc.fit
  have ho : Ev i, ‖(s i).fr.F (s i).t (x i)‖ ≤ (s i).L / 10 := by
    have hx := hx.dom
    internal i
    exact hs.fits.small _ hs.time _ hx
  apply (hc.weak (tame hc.toBackground hr ho hk ht) hv).congr
  have hx := hx.flat
  have hr := hr.interval
  internal i
  exact fun _ _ => kconv_eq hk hs hr.1 hr.2 _ _ _ (hx _)

/-- Comparison of far velocities, in normalization of the local theory. -/
lemma far_beta :
    Grid Δ h (fun j b i =>
      (s i).fr.beta (s i).t ((s i).fr.flat (s i).t (x i) (u j b i)) ((a j b i).far (s i) (r i)))
      (depth s)⁻¹ := by
  have vel := hc.kconv_grid hr hx hu lerayKernel_bound (.inl ⟨rfl, rfl⟩)
  have der := hc.kconv_grid (E := Mat 3 3) hr hx hu lerayKernel_bound.kd (.inr ⟨rfl, rfl⟩)
  -- `beta` also inserts the axes matrix; use Grid calculus at unit size.
  let B := (depth s)⁻¹
  let f i (z : Mat 3 3 × Mat 3 3) := (B i • z.1).comp z.2
  have hf (z : RepresentativeSequence (Mat 3 3 × Mat 3 3)) (hz : z ≼ 1) : Jet2 1 f z B := by
    have id : Jet2 1 (fun _ y => y) z 1 := GJetAt.id hz (Growth.refl _)
    refine (((GJetAt.const (Growth.refl B)).smul id.fst).clm_comp id.snd).weaken ?_
    growth
  have hv := (vel.smul (depth s)).weaken (B := B) (by growth)
  have hd := (der.smul B⁻¹).weaken (B := 1) (by growth)
  have hax := hu.map hc.allowance hc.step (fun z _ => hc.axes_jet hx z)
  have hsnd := (hd.prod hax).map hc.allowance hc.step hf
  apply (hv.prod hsnd).congr
  have hb : Ev i, B i ≠ 0 := by growth [hc.Rpos]
  have ha := hc.ok
  have hr := hr.interval
  have hs := hc.fit
  internal i
  intro j b
  rw [beta_eq hs, (ha j b).far_deriv hs hr.1, (ha j b).far_eq hs hr.1]
  simp only [f, Pi.inv_apply, smul_inv_smul₀ hb, depth]

end Compared
end VorticityPreparation.VortexLayer.Compare

end

end OAI.MathematicalPhysics.NavierStokes
