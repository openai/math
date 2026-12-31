module

public import OAI.AlgebraicGeometry.Langlands.Betti.KBase
public import OAI.AlgebraicGeometry.Langlands.Betti.Criterion
public import OAI.AlgebraicGeometry.Langlands.Betti.Cusp.Radial

/-!
The cusp Kähler form as sum of pullbacks from punctured lines.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set
open scoped ComplexOrder ContDiff

namespace Cusp
open Blade

variable {m l : ℕ} {z : V m}

lemma fderiv_coord {p : V m → V l} (hp : Plot p z) (i : Fin l) (v) :
    fderiv ℂ (fun z => p z i) z v = (fderiv ℂ p z v) i := by
  let L : V l →L[ℂ] ℂ := .proj i
  change fderiv ℂ (L ∘ p) z v = _
  rw [(L.hasFDerivAt.comp z hp.analyticAt.differentiableAt.hasFDerivAt).fderiv]
  rfl

lemma fderiv_coord_congr {p : V m → V l} (hp : Plot p z) (i : Fin l)
    {g : V m → ℂ} (h : (fun z => p z i) =ᶠ[𝓝 z] g) (v) :
    (fderiv ℂ p z v) i = fderiv ℂ g z v := by
  rw [← fderiv_coord hp, h.fderiv_eq]

abbrev punctured : Set (V 1) := {x | x 0 ≠ 0}

def lineRaw : Raw punctured :=
  Raw.pull Subtype.val (Raw.chart fun z =>
    (density (z 0) : ℂ) • vol (0 : Fin 1))

lemma regular_line (x) : lineRaw.Regular x := by
  have h : ContDiffAt ℝ ∞ (fun z : V 1 => (density (z 0) : ℂ)) x.val :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((density_cd x.property).comp (f := fun y : V 1 => y 0) x.val (by fun_prop))
  exact (Raw.regular_chart (h.smul contDiffAt_const)).pull holo_val.holoAt

def lineVolume : Form punctured := lineRaw.form regular_line

lemma ev_lineVolume {p : V m → punctured} (hp : Plot p z) :
    lineVolume.ev p z = (density ((p z).val 0) : ℂ) •
      cPull (fderiv ℂ (Subtype.val ∘ p) z) (vol 0) := by
  rw [lineVolume, Raw.form_ev _ _ hp]
  change pull (fderiv ℝ (Subtype.val ∘ p) z) (_ • vol 0) = _
  rw [(holo_val.plot hp).analyticAt.differentiableAt.fderiv_restrictScalars ℝ, map_smul]
  rfl

lemma mixed_line :
    lineVolume ∈ Form.band _ (fun p q => p = 1 ∧ q = 1) := by
  intro _ p z hp
  rw [ev_lineVolume hp]
  exact Submodule.smul_mem _ _ (pull_mem_band (tile_mem 0 0) _)

lemma real_line : Form.cc lineVolume = lineVolume := by
  apply Form.ext
  intro _ p z hp
  rw [Form.ev_cc, ev_lineVolume hp, cc_smul, Complex.conj_ofReal, cPull, ← pull_cc, cc_vol]

lemma closed_line : Form.d lineVolume = 0 := by
  have : PureDim punctured 1 := .of_opens 1 (isOpen_ne_fun (continuous_apply _) continuous_const)
  have hg : lineVolume ∈ Form.grade _ 2 := Form.band_mono (by intros; omega) mixed_line
  exact Form.grade_eq_zero 1 (Form.d_mem_grade hg) (by decide)
end Cusp

namespace CuspData
open Cusp Blade

variable {U X : Type} [TopologicalSpace U] [PlotSpace U]
  [TopologicalSpace X] [PlotSpace X]
  {n : ℕ} {f : U → X} {ι : Type} {g : ι → U → ℂ} (h : CuspData n f g)
  {m : ℕ} {p : V m → U} {z : V m}

lemma holo_line (i) : Holo (fun u => (⟨fun _ => g i u, h.ne i u⟩ : punctured)) :=
  holo_subtype_iff.mpr (holo_pi.mpr fun _ => h.holo i)

def summand (i : ι) : Form U := Form.pull (h.holo_line i) lineVolume

lemma ev_summand (hp : Plot p z) (i) :
    (h.summand i).ev p z = (density (g i (p z)) : ℂ) •
      cPull (fderiv ℂ (fun z (_ : Fin 1) => g i (p z)) z) (vol 0) := by
  rw [summand, Form.ev_pull _ _ hp]
  exact ev_lineVolume ((h.holo_line i).plot hp)

lemma diag_summand (hp : Plot p z) (i) (v) :
    diag v ((h.summand i).ev p z) =
      (↑(density (g i (p z)) * ‖fderiv ℂ (g i ∘ p) z v‖ ^ 2) : ℂ) := by
  have hp' : Plot (fun z (_ : Fin 1) => g i (p z)) z := (h.holo_line i).plot hp
  rw [h.ev_summand hp, map_smul, diag_pull, diag_vol, ← fderiv_coord hp', Complex.ofReal_mul]
  rfl

include h in
lemma patch_coords (x : X) :
    ∃ b : Patch X n, x ∈ b.target ∧ ∃ k : Fin n → ι,
      ∀ᶠ y in 𝓝 x, ∀ u, f u = y → ∀ j, b.symm y j = g (k j) u := by
  obtain ⟨_,⟨e,hx,he⟩,k,hk⟩ := h.coords x
  exact ⟨e.flip,hx,k,by
    filter_upwards [he,hk] with y he' hk'
    exact fun u hu j => (congrFun he'.symm j).trans (hk' u hu j)⟩

include h in
lemma deriv_ne (hp : IsoAt p z) {v} (hv : v ≠ 0) :
    ∃ i, fderiv ℂ (g i ∘ p) z v ≠ 0 := by
  obtain ⟨b,hx,k,hk⟩ := h.patch_coords (f (p z))
  have hp' : IsoAt (f ∘ p) z := h.iso.isoAt.comp hp
  have hi : IsoAt (b.symm ∘ f ∘ p) z := (b.flip.isoAt hx).comp (f := f ∘ p) hp'
  by_contra! hn
  apply hv
  apply hi.bijective.1
  rw [map_zero]
  funext j
  change _ = 0
  refine (fderiv_coord_congr (plot_iff.mpr hi.holoAt) j ?_ v).trans (hn (k j))
  exact (hp'.holoAt.continuousAt.eventually hk).mono fun _ hw => hw _ rfl j

variable [Fintype ι]

def metric : Form U := ∑ i, h.summand i

lemma diag_metric (hp : Plot p z) (v) :
    diag v (h.metric.ev p z) =
      (↑(∑ i, density (g i (p z)) * ‖fderiv ℂ (g i ∘ p) z v‖ ^ 2) : ℂ) := by
  simp [metric, Form.ev_sum, h.diag_summand hp]

lemma kaehler : Form.Kaehler h.metric where
  closed := by
    rw [metric, map_sum]
    exact Finset.sum_eq_zero fun _ _ => by rw [summand, ← Form.pull_d, closed_line, map_zero]
  real := by
    rw [metric, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [summand, ← Form.pull_cc, real_line]
  mixed := Submodule.sum_mem _ fun _ _ => Form.pull_mem_band _ mixed_line
  pos e _ hz v hv := by
    obtain ⟨i,hi⟩ := h.deriv_ne (e.isoAt hz) hv
    rw [h.diag_metric (e.plot hz), Complex.zero_lt_real]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (density_pos (h.ne j _)).le (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (density_pos (h.ne i _)) (pow_pos (norm_pos_iff.mpr hi) _)⟩

lemma sum_norm_sq_le (v : V m) : (∑ j, ‖v j‖ ^ 2) ≤ (m : ℝ) * ‖v‖ ^ 2 := by
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2)

/-- Uniform estimate in normalized coordinates. -/
lemma derivative_le {e : Patch U m} (he : Form.Normal h.metric e z) (i) (v) :
    density (g i (e z)) * ‖fderiv ℂ (g i ∘ e) z v‖ ^ 2 ≤ (m : ℝ) * ‖v‖ ^ 2 := by
  have eqn := h.diag_metric he.plot v
  rw [he.eq, diag_euclid, Complex.ofReal_inj] at eqn
  refine le_trans ?_ (sum_norm_sq_le v)
  rw [eqn]
  exact Finset.single_le_sum (f := fun j => density (g j (e z)) * ‖fderiv ℂ (g j ∘ e) z v‖ ^ 2)
    (fun j _ => mul_nonneg (density_pos (h.ne j _)).le (sq_nonneg _)) (Finset.mem_univ i)

end CuspData
end OAI.AlgebraicGeometry.Langlands.Betti
