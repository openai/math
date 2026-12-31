module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.KernelTruncationAndCalibration
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Windows
import OAI.Analysis.AsymptoticField.SpatialIntegral.Change
import OAI.Analysis.AsymptoticField.Trapezoid
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Physical realization

Assemble the pointwise comparison via change of variables, including
compensation on the tiniest shells. Telescope the truncation radius
through the (possibly hyperfinitely many) far and near shells.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open Asymptotic.Wind Geo Filter Function
open scoped Topology Asymptotic.Hyper

/-! ## Cell integration
Integrate a periodic source as an offset grid. Includes exact restriction
of cell widths if tails are zero. -/

namespace Cell

open Function

variable {Y : Type} {Y₀} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- Generic grid evaluation, with a desired factor `d`.
The answer's ray sampled at the nodes should equal
`(a * n/d) • f(longitude)`, with `a` the vertical Jacobian.
-/
theorem period_grid {f : 𝓡 → Y} (hf : NearlyInternal f) (p : Periodic f 1)
    {n : Hyper ℕ} (hn : n.Poly) (ne : n.colNat ≠ 0)
    (x : 𝓡) {a h t d : 𝓡}
    (w : h * a + h * a = n.colNat⁻¹) (pt : 0 ≤ t) (th : t ≤ h) (nd : d ≠ 0)
    {ray : 𝓡 → 𝓡 → Y}
    (hz : ∀ z τ, n.colNat * z ∈ cInt → |τ| ≤ h → t < |τ| → f (x + z + τ * a) = 0)
    (e : ∀ z τ, n.colNat * z ∈ cInt → |τ| ≤ t →
      ray τ z = (a * n.colNat / d) • f (x + z + τ * a)) :
    intervalIntegral 0 1 f = d • intervalIntegral (-t) t (fun τ => Lens.grid n (ray τ)) := by
  let g := Trapezoid.grid (x - h * a) n.colNat⁻¹ 0 n.colNat f
  have ng : NearlyInternal g := by unfold g Trapezoid.grid; fun_prop
  let F τ := g (h * a + τ * a)
  have ni : NearlyInternal F := ng.after
    ((NearlyInternalOn.const _).add (NearlyInternalOn.id.mul (.const _)))
  have mean : a • intervalIntegral (-h) h F = intervalIntegral 0 1 f := by
    unfold F
    rw [intervalIntegral_affine (ng.mono (subset_univ _)), neg_mul, add_neg_cancel, w]
    unfold g
    rw [Trapezoid.mean (zero_mem _) hn.colNat_mem hn.colNat_nonneg hf, zero_mul, add_zero,
      mul_inv_cancel₀ ne, intervalIntegral_period hf p]

  let node τ (i : 𝓡) := f (x + i / n.colNat + τ * a)
  have node_ni τ : NearlyInternalOn (node τ) (irange 0 (n.colNat - 1)) :=
    hf.after (((NearlyInternalOn.const _).add
      (NearlyInternalOn.id.div (.const _) (fun _ _ => ne))).add (.const _))
  have read τ : F τ = isum 0 (n.colNat - 1) (node τ) := by
    refine isum_congr (fun i _ => congrArg f ?_)
    rw [← add_assoc, add_right_comm _ _ (h * a), sub_add_cancel, div_eq_mul_inv]
  have int {i : 𝓡} (hi : i ∈ cInt) : n.colNat * (i / n.colNat) ∈ cInt := by
    rwa [mul_div_cancel₀ _ ne]

  have trim : intervalIntegral (-h) h F = intervalIntegral (-t) t F := by
    have h₁ := neg_le_neg th
    have h₂ := neg_le_self pt
    refine (ni.mono (subset_univ _)).intervalIntegral_eq_of_support ordConnected_Icc
      (left_mem_Icc.mpr (h₁.trans (h₂.trans th))) (right_mem_Icc.mpr (h₁.trans (h₂.trans th)))
      ⟨h₁, h₂.trans th⟩ ⟨h₁.trans h₂, th⟩ fun τ hτ nz => ⟨hτ, abs_le.mp (le_of_not_gt ?_)⟩
    intro gt
    apply nz
    rw [read, ← isum_zero (E := Y) 0 (n.colNat - 1)]
    exact isum_congr (fun i hi => hz _ _ (int hi.1) (abs_le.mpr hτ) gt)

  have grid τ (ht : τ ∈ uIcc (-t) t) : Lens.grid n (ray τ) = (a / d) • F τ := by
    rw [uIcc_of_le (neg_le_self pt)] at ht
    have scalar : a / d = n.colNat⁻¹ * (a * n.colNat / d) := by
      rw [← mul_div_assoc, mul_comm a, ← mul_assoc, inv_mul_cancel₀ ne, one_mul]
    rw [read, scalar, mul_smul, ← isum_smul (node_ni τ),
      ← Hyper.sum_range_eq_isum hn ((NearlyInternalOn.const _).smul (node_ni τ))]
    refine congrArg (n.colNat⁻¹ • ·) (Hyper.sum_congr hn.card_range ?_)
    exact fun _ hk => e _ τ (int (hn.mono (Hyper.mem_range.mp hk).le).colNat_mem) (abs_le.mpr ht)
  rw [← mean, trim, intervalIntegral_congr grid,
    intervalIntegral_smul (ni.mono (subset_univ _)), smul_smul,
    mul_div_cancel₀ _ nd]

section

variable {g : AsymptoticVector3 → Y}

def slice (g : AsymptoticVector3 → Y) (z : 𝓡) := spaceIntegral fun y => g (mk3 y z)

omit [ModelVectorSpace Y Y₀] in
theorem slice_periodic (hp : Periodic g (asymptoticUnitVec 2)) : Periodic (slice g) 1 := by
  intro z
  refine congrArg spaceIntegral (funext fun y => ?_)
  rw [← mk3_add_asymptoticUnitVec_two, hp]

end

end Cell

namespace Lens

open Cell Function

variable {s : Single} {P : Profile} (hp : P.Good) {a : Hyper ℕ} (fit : s.fits a)
  {j : Lens} {bro : Bool} (hj : j.RealFit P bro a)

def step (j : Lens) (s : Single) (a : Hyper ℕ) := j.rho s a * (s.len a)⁻¹

def volume (j : Lens) (s : Single) (a : Hyper ℕ) :=
  (j.step s a * s.len j.b / j.factor s) * j.r ^ 2

theorem make_source (j : Lens) (s a p z τ h) :
    mk3 (hor p + j.r • h) (p 2 + z + τ * j.step s a) = j.source s a p z τ h := by
  apply ext_hor
  · rw [hor_mk3, hor_source]
  · change p 2 + z + τ * _ = p 2 + (z + j.step s a * τ)
    rw [add_assoc, mul_comm]

include hp fit hj

theorem width :
    j.half s a * j.step s a + j.half s a * j.step s a = (s.len j.b)⁻¹ := by
  rw [← add_mul, half, ← add_div, add_halves, step,
    ← mul_assoc, div_mul_cancel₀ _ (hj.rho_pos hp fit).ne']
  have hc := fit.sub j.b
  rw [s.len_split fit hj.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ (s.len_pos hc).ne', one_mul]

theorem spool_grid
    {g : AsymptoticVector3 → AsymptoticVector3} (ng : NearlyInternal g)
      (per : Periodic g (asymptoticUnitVec 2)) (tg : InTube g (4 / 5))
    (p : AsymptoticVector3) (span : P.span bro ≤ j.half s a)
    {ray : 𝓡 → 𝓡 → AsymptoticVector3}
    (restrict : ∀ z τ, s.len j.b * z ∈ cInt → |τ| ≤ j.half s a →
      P.span bro < |τ| → ∀ h, g (j.source s a p z τ h) = 0)
    (sample : ∀ z τ, s.len j.b * z ∈ cInt → |τ| ≤ P.span bro →
      ray τ z = spaceIntegral (fun h => j.volume s a • g (j.source s a p z τ h))) :
    spoolIntegral g = j.factor s • intervalIntegral (-(P.span bro)) (P.span bro)
      (fun τ => grid (s.m.ipow j.b) (ray τ)) := by
  have hb := fit.mono hj.le
  have tube : InTube g 1 := tg.mono (by tiny_linarith)
  have slice_ni : NearlyInternal (slice g) := tube.ni_slice ng
  refine period_grid slice_ni (slice_periodic per) hb.poly
    (s.len_pos hb).ne' (p 2) (width hp fit hj) (hp.span_pos bro).le span
    (norm_ne_zero_iff.mp ((hj.toFits.norm_factor hp fit).symm ▸ one_ne_zero)) ?_ ?_
  · intro z τ hz ht he
    have zero y : g (mk3 y (p 2 + z + τ * j.step s a)) = 0 := by
      have := restrict z τ hz ht he (j.r⁻¹ • (y - hor p))
      rwa [← make_source, smul_inv_smul₀ hj.pos.ne', add_sub_cancel] at this
    simp [slice, zero]
  · intro z τ hz ht
    rw [sample z τ hz ht, slice, spaceIntegral_dilate (tube.spaceable_slice ng _) (hor p) hj.pos]
    simp only [make_source]
    rfl

end Lens

/-! ## Physical observation -/

namespace Memory.Photo

variable {M : Memory}

variable (w : M.Photo)

theorem scalar {j : Lens} {bro : Bool} (hj : j.RealFit M.P bro w.a) :
    j.volume M.s w.a * w.base ^ 3 = w.rad j ^ 3 := by
  let c := w.a - j.b
  have hc := w.fit.sub j.b
  have hb := w.fit.mono hj.le
  have len := M.s.len_split w.fit hj.le
  have size := M.s.size_split w.fit hj.le
  have e : (M.s.len c)⁻¹ = M.s.size c ^ 3 * M.s.wid c ^ 2 :=
    inv_eq_of_mul_eq_one_left (M.s.det_pow hc)
  rw [Lens.volume, Lens.step, Lens.factor, rad, H, len, size,
    mul_inv, mul_assoc, mul_assoc, mul_assoc,
    inv_mul_cancel₀ (M.s.len_pos hb).ne', mul_one, e,
    div_div_eq_mul_div, div_eq_mul_inv, ← inv_pow,
    mul_pow, mul_pow, mul_pow, pow_succ' (j.rho ..) 2]
  nth_rw 3 [Lens.rho]
  rw [mul_pow, mul_pow]
  simp only [c, a]
  ring

def cut (F : AsymptoticVector3 → AsymptoticVector3) (src : Bool) (q : AsymptoticVector3) :=
  aperture q • F (w.Y src q)

def mass (F : AsymptoticVector3 → AsymptoticVector3) (src : Bool) (q : AsymptoticVector3) :=
  w.base ^ 3 • w.cut F src q

section
variable {F : AsymptoticVector3 → AsymptoticVector3}

theorem cut_ni (n : NearlyInternal F) (src) : NearlyInternal (w.cut F src) :=
  aperture_ni.smul (n.after (w.chart.reg src).ni)

theorem cut_per (src) : Periodic (w.cut F src) (asymptoticUnitVec 2) := by
  intro q
  have h := aperture_periodic 1 q
  rw [shift_asymptoticUnitVec, one_smul] at h
  rw [cut, cut, h, w.chart.periodic]

theorem cut_tube (src) : InTube (w.cut F src) (4 / 5) :=
  fun _ h => aperture_mem (left_ne_zero_of_smul h)

theorem cut_push (n : NearlyInternal F) (h : Function.support F ⊆ Chart.image w.Y (77 / 100)) :
    Chart.push w.Y (w.cut F) = F := by
  funext x
  have per b k := periodic_cInt_smul (w.cut_ni n b) (w.cut_per b) (k := k)
  by_cases hz : F x = 0
  · by_cases hx : x ∈ Chart.image w.Y (17 / 20)
    · obtain ⟨i, q, hq, rfl⟩ := Chart.mem_image_iff.mp hx
      rw [w.chart.push_at per i hq, cut, hz, smul_zero]
    · rw [Chart.push_zero hx, hz]
  · obtain ⟨i, q, hq, rfl⟩ := Chart.mem_image_iff.mp (h hz)
    rw [w.chart.push_at per i (tube_mono (by tiny_linarith) hq),
      cut, aperture_one hq, one_smul]

theorem spool (n : NearlyInternal F) (h : Function.support F ⊆ Chart.image w.Y (77 / 100)) :
    spaceIntegral F = ∑ src, spoolIntegral (w.mass F src) := by
  refine (congrArg spaceIntegral (w.cut_push n h).symm).trans ?_
  rw [w.chart.integral_push (w.cut_ni n) w.cut_per w.cut_tube]
  refine Finset.sum_congr rfl fun src _ => congrArg spoolIntegral (funext fun q => ?_)
  rw [mass]
  by_cases he : w.cut F src q = 0
  · rw [he, smul_zero, smul_zero]
  · rw [w.det src (edge_obs (src_obs (w.cut_tube src he))), abs_of_pos (pow_pos w.pos _)]
end

/-- Source data and an observation. -/
structure Probe where
  f : Bool → AsymptoticVector3 → AsymptoticVector3
  g : AsymptoticVector3 → AsymptoticVector3
  reg : Regular g
  supp : Function.support g ⊆ Chart.image w.Y (3 / 4)
  eqn (i) (p) : p ∈ tube (17 / 20) → g (w.Y i p) = f i p
  obs : Bool
  p : AsymptoticVector3
  hp : p ∈ tube (17 / 20)
  act : M.Actual

namespace Probe
variable {w} (u : Probe w)

def x := w.Y u.obs u.p
def low (r : 𝓡) := Trunc.low r u.g u.x
def d (sub0 : Bool) : AsymptoticVector3 := if sub0 then u.g u.x else 0

theorem value : u.g u.x = u.f u.obs u.p := u.eqn _ _ u.hp

theorem bounded : BoundedSupport u.g := by
  refine ⟨1, fun y hy => ?_⟩
  by_contra ne
  obtain ⟨i, q, _, rfl⟩ := mem_iUnion.mp (u.supp ne)
  exact hy.not_ge (w.normY ..)

def integrand (bro sub0 : Bool) (j : Lens) (y : AsymptoticVector3) :=
  w.annular bro j (u.x - y) *ᵥ (u.g y - u.d sub0)

/-- Compensation is only needed on tiny shells. -/
def Comp (w : M.Photo) (bro sub0 : Bool) (j : Lens) : Prop :=
  sub0 = true → bro ≠ true ∧ ‖w.rad j‖ < ‖M.s.wid w.a‖

section
variable {bro sub0 : Bool} {j : Lens} (hj : j.RealFit M.P bro w.a)
  (c : Comp w bro sub0 j)
include hj c

theorem cover : Function.support (u.integrand bro sub0 j) ⊆ Chart.image w.Y (77 / 100) := by
  intro y hy
  change w.annular bro j (u.x - y) *ᵥ _ ≠ 0 at hy
  by_cases hz : u.g y ≠ 0
  · obtain ⟨b, p, hp, rfl⟩ := Chart.mem_image_iff.mp (u.supp hz)
    exact Chart.mem_image _ _ (tube_mono (by tiny_linarith) hp)
  have hv : u.d sub0 ≠ 0 :=
    fun e => hy (by rw [not_not.mp hz, e, sub_zero, Matrix.mulVec_zero])
  rw [d] at hv
  split at hv
  next hc =>
    have ne : w.annular bro j (u.x - y) ≠ 0 := fun e => hy (by rw [e, Matrix.zero_mulVec])
    have small := (norm_mono_cmag (w.support hj ne)).trans_lt (c hc).2
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.mp (u.supp hv)
    rw [norm_sub_rev, ← e] at small
    obtain ⟨q, he, lt⟩ := w.lift (tube_mono (by tiny_linarith) hp) small
    refine Chart.mem_image_iff.mpr ⟨i, q, strip_near hp lt (by tiny_linarith) ?_, he⟩
    rw [show (77 : 𝓡) / 100 - 3 / 4 = 1 / 50 by tiny_linarith, norm_div, norm_one,
      norm_ofNat_col, div_one]
  · contradiction

omit hj c in
theorem cut_eq (src q) :
    w.cut (u.integrand bro sub0 j) src q =
      w.physical bro u.obs src j u.p q *ᵥ (u.f src q - u.d sub0) := by
  rw [cut, integrand, x, physical, Matrix.smul_mulVec]
  by_cases h : aperture q = 0
  · rw [h, zero_smul, zero_smul]
  · rw [u.eqn src q (src_obs (aperture_mem h))]

omit c in
theorem mass_zero (src z τ h) (hz : M.s.len j.b * z ∈ cInt) (ht : |τ| ≤ j.half M.s w.a)
    (out : bro = true ∨ u.obs = src → ¬ |τ| ≤ M.P.span bro) :
    w.mass (u.integrand bro sub0 j) src (j.source M.s w.a u.p z τ h) = 0 := by
  have ep : w.physical bro u.obs src j u.p (j.source M.s w.a u.p z τ h) = 0 := by
    by_contra ne
    obtain ⟨a, b, _⟩ := w.physical_restrict hj u.hp hz ht rfl ne
    exact out a b
  rw [mass, u.cut_eq, ep, Matrix.zero_mulVec, smul_zero]

omit c in
theorem ni : NearlyInternal (u.integrand bro sub0 j) :=
  ((Trunc.regular_ann (w.rad_pos hj) (w.next_pos hj)).ni.after
    ((NearlyInternalOn.const _).sub NearlyInternalOn.id)).mulVec (u.reg.ni.sub (.const _))

theorem sample (src z τ) (hz : M.s.len j.b * z ∈ cInt) (ht : |τ| ≤ M.P.span bro)
    (ho : bro = true ∨ u.obs = src) :
    M.ray Mask.clear w.v bro u.obs src sub0 j (u.f src) u.p τ z =
      spaceIntegral fun h => j.volume M.s w.a •
        w.mass (u.integrand bro sub0 j) src (j.source M.s w.a u.p z τ h) := by
  have d_eq : u.d sub0 = if sub0 then u.f src u.p else 0 := by
    rw [d, u.value]
    split
    next h => rw [ho.resolve_left (c h).1]
    · rfl
  refine congrArg spaceIntegral (funext fun h => ?_)
  rw [mass, u.cut_eq, smul_smul, w.scalar hj, ← Matrix.smul_mulVec, d_eq,
    w.physical_eq hj u.hp hz (ht.trans (w.span_fits hj)) rfl u.act ho]
  rfl

theorem room (src) :
    spoolIntegral (w.mass (u.integrand bro sub0 j) src) =
      if bro = true ∨ u.obs = src then
        M.shell Mask.clear w.v bro u.obs src sub0 j (u.f src) u.p else 0 := by
  have n : NearlyInternal (w.mass (u.integrand bro sub0 j) src) :=
    (NearlyInternalOn.const _).smul (w.cut_ni (u.ni hj) src)
  have ask := @Lens.spool_grid _ _ _ w.prop _ w.fit _ _ hj _ n
    (fun q => by rw [mass, mass, w.cut_per])
    (fun q h => w.cut_tube src (right_ne_zero_of_smul h)) u.p (w.span_fits hj)
  have z0 (z τ) hz ht (gt : M.P.span bro < |τ|) (h) :=
    u.mass_zero (sub0 := sub0) hj src z τ h hz ht (fun _ => gt.not_ge)
  split
  next ho =>
    exact ask z0 (fun z τ hz ht => u.sample hj c src z τ hz ht ho)
  next ho =>
    rw [ask (ray := fun _ _ => 0) z0]
    · simp [Lens.grid, Hyper.sum_zero (w.fit.mono hj.le).poly.card_range]
    · intro z τ hz ht
      have h0 h := u.mass_zero (sub0 := sub0) hj src z τ h hz
        (ht.trans (w.span_fits hj)) (fun e => (ho e).elim)
      simp [h0]

theorem change_scale :
    u.low (w.rad j * M.ratio bro) - u.low (w.rad j) =
      ∑ src, if bro = true ∨ u.obs = src then
        M.shell Mask.clear w.v bro u.obs src sub0 j (u.f src) u.p else 0 := by
  calc
    _ = spaceIntegral (u.integrand bro sub0 j) :=
      Trunc.low_sub u.reg u.bounded (w.next_pos hj) (w.next_le hj) u.x (u.d sub0)
    _ = _ := (w.spool (u.ni hj) (u.cover hj c)).trans
      (Finset.sum_congr rfl fun src _ => u.room hj c src)

end

/-! ## Telescoping -/

theorem broad :
    M.broad Mask.clear w.v u.f u.obs u.p = u.low (stage w 0) := by
  have j := Lens.real_broad M.P w.a
  have z : u.low (w.rad (Lens.broad M.P w.a)) = 0 := by
    refine Trunc.low_zero (w.rad_pos j) fun y hy => ?_
    obtain ⟨src, q, _, rfl⟩ := mem_iUnion.mp (u.supp hy)
    exact w.diam_broad ..
  have h := u.change_scale (sub0 := false) j (by simp [Comp])
  rw [stage_broad, z, sub_zero] at h
  simpa [Memory.broad] using h.symm

theorem step {sub0 : Bool} {j : Lens} (hj : j.RealFit M.P false w.a)
    (c : Comp w false sub0 j) {i} (he : w.rad j = stage w i) :
    M.shell Mask.clear w.v false u.obs u.obs sub0 j (u.f u.obs) u.p =
      u.low (stage w (i + 1)) - u.low (stage w i) := by
  have h := u.change_scale hj c
  rw [he, w.stage_succ i] at h
  simpa using h.symm

theorem low_ni : NearlyInternalOn (fun i => u.low (stage w i)) {i | M.s.fits i} :=
  (Trunc.low_ni u.reg u.bounded u.x).comp (w.stage_ni.mono (subset_univ _))
    (fun _ hi => w.stage_pos hi)

theorem far :
    M.far Mask.clear w.v u.f u.obs u.p = u.low (stage w w.a) - u.low (stage w 0) := by
  have na : NearlyInternalOn (fun i => w.a - i) {i | i ≤ w.a} := by ni_hyper
  have n : NearlyInternalOn (fun i => -u.low (stage w (w.a - i))) {i | i ≤ w.a} :=
    (u.low_ni.comp na (fun _ _ => w.fit.sub _)).neg
  have t := Hyper.sum_range_sub w.fit.small.poly n
  rw [neg_sub_neg, tsub_self, tsub_zero] at t
  rw [Memory.far, ← t]
  refine Hyper.sum_congr w.fit.small.poly.card_range (fun i hi => ?_)
  have ar (i a : Hyper ℕ) (h : i < a) : i + 1 ≤ a ∧ a - (i + 1) + 1 = a - i := by
    transfer k [h]; omega
  obtain ⟨hb, e⟩ := ar i w.a (Hyper.mem_range.mp hi)
  rw [farSeq, showLevel_clear, one_smul,
    u.step (Lens.real_far w.prop hb) (by simp [Comp]) (w.stage_far _),
    e, neg_sub_neg]

theorem near {st n} (hs : M.s.fits st) (hn : M.s.fits n) (sub0 : Bool)
    (small : sub0 = true → ‖M.s.wid st‖ < 1) :
    M.near Mask.clear w.v u.f u.obs u.p sub0 st n =
      u.low (stage w (w.a + (st + n))) - u.low (stage w (w.a + st)) := by
  have na : NearlyInternalOn (fun i => w.a + (st + i)) {i | i ≤ n} := by ni_hyper
  have low : NearlyInternalOn (fun i => u.low (stage w (w.a + (st + i)))) {i | i ≤ n} :=
    u.low_ni.comp na (fun _ hi => w.fit.add (hs.add (hn.mono hi)))
  have t := Hyper.sum_range_sub hn.small.poly low
  rw [add_zero] at t
  rw [Memory.near, ← t]
  refine Hyper.sum_congr hn.small.poly.card_range (fun i hi => ?_)
  have f := hs.add (hn.mono (Hyper.mem_range.mp hi).le)
  rw [← add_assoc st, ← add_assoc w.a]
  rw [nearSeq]
  refine u.step (Lens.real_near w.good f _) (fun h => ⟨by simp, ?_⟩)
    (w.stage_near _)
  rw [w.stage_near, stage, norm_mul, norm_mul, w.Hslow, w.prop.R_norm, one_mul, one_mul,
    M.s.wid_add, norm_mul]
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr (M.s.wid_pos w.fit).ne')
    ((M.s.norm_wid_anti le_self_add).trans_lt (small h)))

variable {stride : Hyper ℕ} (hs : M.Steps stride)
include hs

theorem part (n : ℕ) :
    M.part stride Mask.clear w.v n u.f u.obs u.p =
      u.g u.x + u.low (stage w (w.a + (stride + n * stride))) := by
  rw [Memory.part, u.broad, u.far,
    u.near M.s.fits_zero hs.fits false (by simp),
    u.near hs.fits (hs.fits.natMul _) true (fun _ => hs.small),
    zero_add, add_zero, u.value]
  abel

theorem projection [NearlyInternal.ColKernelTheory] :
    M.project stride Mask.clear w.v u.f u.obs u.p = NearlyInternal.cLeray u.g (w.Y u.obs u.p) := by
  rw [project, funext (u.part hs)]
  exact ((Trunc.converge u.reg u.bounded u.x).comp (w.radii hs)).limUnder_eq

end Probe
end Memory.Photo

namespace Memory

variable [NearlyInternal.ColKernelTheory]
variable {M : Memory}

theorem Photo.realizes (w : M.Photo) (act : M.Actual)
    {stride} (hs : M.Steps stride) (e : EvalParams) :
    (M.scene stride w.base Mask.clear w.v).Realizes e w.Y where
  chart := w.chart
  bound b p _ := (w.normY b p).trans e.one_lt.le
  jac b _ hp := w.jac b (Photo.edge_obs hp)
  inv b _ hp := by rw [← w.jac b (Photo.edge_obs hp)]; exact w.axis.inv ..
  gate := showLevel_clear _
  project := by
    intro f _ _ g hg supp eqn obs p hp
    let u : w.Probe := ⟨f, g, hg, supp, eqn, obs, p, hp, act⟩
    exact u.projection hs

/-- Physical realization of synthetic projection for every sighting. -/
public theorem Actual.realizes (act : M.Actual)
    {stride} {base : 𝓡} (hs : M.Steps stride) (pos : 0 < base) (hb : ‖base‖ = 1)
    (e : EvalParams) {v : Visit} (ni : NearlyInternal v.angle) (fit : M.s.fits v.depth)
    {l θ δ} (see : v.Sighting M.s l θ δ) :
    (M.scene stride base Mask.clear v).Realizes e (M.b.sight M.s base l θ δ v.time) :=
  Photo.realizes ⟨act.toCalibration, v, l, θ, δ, base, pos, hb, fit, ni, see⟩ act hs e

end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
