module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Starting packets and the spectral stress (V.D2–3)

The spectrum belongs to each long propagation chart. Momentum in the
spectrum is **normalized** by the large frequency. The measure for
integrals of spectrum is dξ/(2π)³, regardless of torus volume convention.

`start` is the launch amplitude's scalar symbol (the square root with
sign); its square is the initial spectrum. Normalization for density
wave synthesis: the frozen circular contraction induces the negative
of `shine`, and `shine` on transported data is (approximately) the
gas stress.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render
open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Hamiltonian used to transport the spectrum -/

namespace Chart

variable (c : Chart)

/-- Hamiltonian in natural time, true coordinates, before extension.
Thus the natural time frequency of the wave is `-root`. -/
@[expose] def root (g : Tensor) (j : ℤ) (y : V 4) (ξ : V 3) : ℝ :=
  Bichar.ham (EAlg.mat (g (c.phys j y))) (c.B⁻¹ • ξ) - c.tau (y 0) * (sp y ⬝ᵥ ξ)

/-- Spatial-torus Hamiltonian for propagation in compressed time,
extended periodically also in time. -/
@[expose] def ham (g : Tensor) (j : ℤ) (t : ℝ) (z : PS 3) : ℝ :=
  let y := Cyl.wrap (tx t z.1)
  c.D * c.cut (1/2) (3/4) y * c.root g j y z.2

end Chart

/-! ## Spectra -/

namespace D

@[expose] section

/-- The cutoff used when reading a chart's waves on the cylinder.
Includes damping (the square root of density attenuation). -/
def lamp (c : Chart) (y : V 4) : ℝ :=
  c.cut 0 (1/10) y * c.damp (y 0)

/-- A spectrum symbol per chart, before cutoff. -/
abbrev Spectrum := ℤ → ℝ → PS 3 → ℝ

/-- Stress carried by a spectrum. -/
def shine (c : Chart) (g : Tensor) (q : Spectrum) : Tensor := fun x =>
  ∑ j ∈ c.rowsAt x,
    let y := c.coords j x
    ((lamp c y)^2 * (c.rho y)^2 / (2 * Real.pi)^3) •
      ∫ ξ, q j (y 0) (sp y, ξ) • EAlg.dualTen (Gas.bare (EAlg.mat (g x)) (c.B⁻¹ • ξ))

def panel (u ξ : V 3) : ℝ :=
  Cyl.spotMask u / rad u / (rad ξ)^2

/-- Launch amplitude symbol. -/
def start (c : Chart) (j : ℤ) : Launch →ₗ[ℝ] (PS 3 → ℝ) :=
  LinearMap.pi fun z =>
    let u := c.B • Cyl.wrap z.1
    (Real.sqrt ((2 * Real.pi)^3 * c.B / Gas.mass) * panel u z.2) •
      ((LinearMap.proj z.2 : (V 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
        (LinearMap.proj (Cyl.dy j u) : Launch →ₗ[ℝ] (V 3 → ℝ)))

theorem start_apply (c : Chart) (j : ℤ) (F : Launch) (z : PS 3) :
    start c j F z =
    let u := c.B • Cyl.wrap z.1
    Real.sqrt ((2 * Real.pi)^3 * c.B / Gas.mass) *
      (Cyl.spotMask u / rad u / (rad z.2)^2) * F (Cyl.dy j u) z.2 := rfl

attribute [irreducible] start

end

theorem per_start (c : Chart) (j : ℤ) (F : Launch) (ξ : V 3) :
    TPer (fun x => start c j F (x, ξ)) := by
  intro x k
  simp only [start_apply, Cyl.wrap_grid]

theorem start_scroll (c : Chart) (j k : ℤ) (F : Launch) :
    start c j (scroll k F) = start c (j+k) F := by
  funext z
  simp only [start_apply, scroll, dilate_apply, Cyl.dy, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    mul_smul, smul_comm ((2:ℝ)^j) ((2:ℝ)^k)]

section Support

variable {c : Chart}

private def paint (F : Launch) (z : PS 3) : ℝ :=
  panel z.1 z.2 * F z.1 z.2

private theorem spot_paint {F : Launch} {z : PS 3} (h : paint F z ≠ 0) :
    z.1 ∈ Cyl.spotBand := by
  refine Cyl.support_spotMask ?_
  change Cyl.spotMask z.1 ≠ 0
  intro he
  exact h (by simp [paint, panel, he])

private theorem short_paint (hb : 1 ≤ c.B) (F : Launch) (ξ) :
    Cyl.Short (fun x => paint F (c.B • x, ξ)) := by
  intro x hx
  have h : ‖c.B • x‖ < 1 / 4 :=
    (Cyl.spotBand_region (spot_paint hx)).2
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hb)] at h
  exact (le_mul_of_one_le_left (norm_nonneg x) hb).trans h.le

private def stain (c : Chart) (z z' : PS 3) : PS 3 :=
  (c.B • (Cyl.wrap z.1 + (z'.1 - z.1)), z'.2)

private theorem stain_self (c : Chart) (z : PS 3) :
    stain c z z = (c.B • Cyl.wrap z.1, z.2) := by simp [stain]

private theorem start_ev (hb : 1 ≤ c.B) (j : ℤ) (F : Launch) (z : PS 3) :
    start c j F =ᶠ[𝓝 z] fun z' =>
      Real.sqrt ((2 * Real.pi)^3 * c.B / Gas.mass) * paint (scroll j F) (stain c z z') := by
  obtain ⟨k, hk⟩ := Cyl.exists_wrap_grid z.1
  have h : ‖z.1 + grid k‖ < 3/4 := by
    rw [hk]
    exact (Cyl.norm_wrap _).trans_lt (by norm_num)
  filter_upwards [((continuous_fst.add continuous_const).norm.continuousAt
    (x := z)).eventually (gt_mem_nhds h)] with z' hz'
  unfold stain
  rw [← hk, show z.1 + grid k + (z'.1 - z.1) = z'.1 + grid k by abel]
  change ‖z'.1 + grid k‖ < _ at hz'
  have he := (short_paint hb (scroll j F) z'.2).wrap_eq hz'
  rw [Cyl.wrapFun, Cyl.wrap_grid] at he
  rw [← he]
  simp only [start_apply]
  rw [mul_assoc]
  rfl

private def press : Set (PS 3) :=
  Cyl.spotBand ×ˢ {ξ | rad ξ ∈ Icc (3/4) (5/4)}

private theorem compact_press : IsCompact press := by
  refine Cyl.isCompact_spotBand.prod ?_
  refine (isCompact_closedBall (0 : V 3) (5/4)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) ?_
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_rad _).trans hξ.2

private theorem press_paint {F : Launch} {z : PS 3}
    (hF : ∀ x, Gas.Profile 1 (F x))
    (h : paint F z ≠ 0) : z ∈ press := by
  refine ⟨spot_paint h, Set.Ioo_subset_Icc_self (Gas.chi_support ?_)⟩
  intro he
  apply h
  rw [paint, hF z.1 z.2, he, pow_one, zero_mul, mul_zero]

private theorem press_start (hb : 1 ≤ c.B) {F : Launch} {j : ℤ} {z : PS 3}
    (hF : ∀ x, Gas.Profile 1 (F x)) (h : z ∈ tsupport (start c j F)) :
    stain c z z ∈ press := by
  by_contra hn
  have hc : ContinuousAt (stain c z) z :=
    ((continuousAt_const.add (continuousAt_fst.sub continuousAt_const)).const_smul
      c.B).prodMk continuousAt_snd
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
  filter_upwards [start_ev hb j F z, hc.eventually
    (compact_press.isClosed.isOpen_compl.mem_nhds hn)] with w hw hn
  have he : paint (scroll j F) (stain c z w) = 0 := by
    by_contra hne
    exact hn (press_paint (fun _ => hF _) hne)
  rw [hw, he, mul_zero]
  rfl

theorem support_start (hb : 1 ≤ c.B) {F : Launch} {j : ℤ} {z : PS 3}
    (hF : ∀ x, Gas.Profile 1 (F x)) (h : z ∈ tsupport (start c j F)) :
    rad (c.B • Cyl.wrap z.1) ∈ Icc (1/64) (1/8) ∧ rad z.2 ∈ Icc (3/4) (5/4) := by
  have hm := press_start hb hF h
  rw [stain_self] at hm
  exact ⟨Cyl.mem_spotBand.mp hm.1, hm.2⟩

end Support

section Regularity
open scoped Ultra.Grow

variable {b : Budget} {A : Hy ℝ} {F : Hy Launch}

private theorem jet_panel {z : Hy (PS 3)} (hz : Ev (z ∈ press)) :
    AllJetAt b 1 (fun w => panel w.1 w.2) z := by
  refine AllJetAt.of_compact compact_press ?_ hz
  intro w hw
  have hu := (Cyl.spotBand_region hw.1).1
  have hv : 0 < rad w.2 := lt_of_lt_of_le (by norm_num) hw.2.1
  refine ContDiffAt.div ?_ ?_ (pow_ne_zero 2 hv.ne')
  · exact (Cyl.mask_spotMask.smooth.contDiffAt.div (contDiffAt_rad hu)
      (rad_pos_iff.mpr hu).ne').comp w contDiffAt_fst
  · exact ((contDiffAt_rad (rad_pos_iff.mp hv)).comp w contDiffAt_snd).pow 2

private theorem jet_paint
    (hF : ∀ k : ℕ, ∃ r : Hy ℝ, r ≲[b] A ∧ Ev (Gas.PhaseBall 1 k F r))
    (j : Hy ℤ) {z : Hy (PS 3)} (hz : Ev (z ∈ press)) :
    AllJetAt b A (paint (scroll j F)) z := by
  have h : AllJetAt b A (Function.uncurry (scroll j F)) z := by
    intro k
    obtain ⟨r, hr, hf⟩ := hF k
    refine JetAt.of_bound (B := 64 ^ k * r) (by ugrow [hr]) ?_
    filter_upwards [hf, hz] with i f hw
    have hu := (Cyl.spotBand_region hw.1).1
    have g := f.scroll j
    refine ⟨g.isPhase.contDiffAt hu, ?_⟩
    refine (Gas.local_le_pnorm (p := z.2) g.isPhase hu).trans ?_
    refine mul_le_mul ?_ (g.bound hu) Gas.pnorm_nonneg (by positivity)
    apply pow_le_pow_left₀ (le_sup_of_le_left zero_le_one)
    refine max_le (by norm_num) ((inv_le_inv₀ (rad_pos_iff.mpr hu)
      (by norm_num : (0:ℝ) < 1/64)).mpr (Cyl.mem_spotBand.mp hw.1).1 |>.trans (by norm_num))
  exact ((jet_panel hz).mul h).mono (by ugrow [])

private theorem jet_disp (z : Hy (PS 3)) :
    AllJetAt b 1 (fun w => w - z) z := by
  have h : AllJetAt b 1 (fun w => w) (-z + z) := by
    rw [show (-z + z : Hy (PS 3)) = (0 : Hy (PS 3)) from funext fun _ => neg_add_cancel z]
    exact AllJetAt.id (by ugrow [])
  refine (AllJetAt.comp_add_left (-z) h).congr ?_
  exact .of_forall <| Eventually.of_forall fun w => by dsimp only; rw [sub_eq_add_neg, add_comm]

variable {c : Hy Chart}

private theorem jet_disp_stain (hB : c.B ≲[b] 1) (z : Hy (PS 3)) :
    AllJetAt b 1 (fun w => stain c z w - stain c z z) z := by
  have h := jet_disp (b := b) z
  refine (((h.fst.const_smul hB).mono (by ugrow [])).prodMk h.snd).congr ?_
  refine .of_forall <| Eventually.of_forall fun w => ?_
  dsimp only
  rw [stain_self, stain]
  simp [smul_add, Prod.mk_sub_mk]

/-- Symbol bounds for launch amplitude, with any requested loss budget. -/
theorem jet_start (hb : Ev (1 ≤ c.B)) (hB : c.B ≲[b] 1)
    (hF : ∀ k : ℕ, ∃ r : Hy ℝ, r ≲[b] A ∧ Ev (Gas.PhaseBall 1 k F r))
    (j : Hy ℤ) (z : Hy (PS 3)) : AllJetAt b A (start c j F) z := by
  by_cases h : Ev (z ∈ tsupport (start c j F))
  · have hp : Ev (stain c z z ∈ press) := by
      obtain ⟨_, -, hf⟩ := hF 0
      filter_upwards [hb, hf, h] with i hi fi hi'
      exact press_start hi fi.isPhase.profile hi'
    have ha := AllJetAt.comp_centered (f := stain c z) (jet_paint hF j hp)
      (jet_disp_stain hB z)
    have hm : Real.sqrt ((2 * Real.pi)^3 * c.B / Gas.mass) ≲[b] 1 := by ugrow [hB]
    refine ((ha.const_smul hm).mono (by ugrow [])).congr ?_
    exact hb.mono fun hi => start_ev hi _ _ _
  · refine AllJetAt.zero.congr ?_
    exact (ev_not.mpr h).mono notMem_tsupport_iff_eventuallyEq.mp

end Regularity

end D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
