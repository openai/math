module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.Firm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Guide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Obtaining a timelike anchor (Ai2.2)

Displace the approximate paths by the guide construction from Id3.1,
using the end gap as the prescribed endpoint variation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.Anchor

set_option autoImplicit false
open Filter Set Topology
open scoped Matrix.Norms.Elementwise
open SmoothBranching.Extensions
open Crease.Guide

-- Stability of the 'defect o(d)' condition under metric error o(d).

private theorem defect_limit {α : Type} {l : Filter α}
    {A B : α → Mat 4 4} {v : α → V 4} {v₀ : V 4} {d e : α → ℝ}
    (hd : ∀ᶠ i in l, 0 < d i)
    (he : Tendsto (fun i => e i / d i) l (𝓝 0))
    (hb : Tendsto (fun i => bil (B i) (v i) (v i) / d i) l (𝓝 0))
    (hv : Tendsto v l (𝓝 v₀))
    (h : ∀ᶠ i in l, ‖A i - B i‖ ≤ e i) :
    Tendsto (fun i => (d i)⁻¹ * bil (A i) (v i) (v i)) l (𝓝 0) := by
  have h₁ : Tendsto (fun i => (d i)⁻¹ • (A i - B i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hd, h] with i hi he
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hi.le), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right he hi.le
  have h₂ := (h₁.bil hv hv).add hb
  simpa only [zero_bil, zero_add, smul_bil, sub_bil, mul_sub, div_eq_inv_mul,
    sub_add_cancel] using h₂

private theorem window_one (g : V 4 → Mat 4 4) (a : ℝ) :
    Coord.window g a 1 = fun y => g (tx (a + y 0) (sp y)) := by
  funext y
  have h := map_add (txCLE 3) (a, 0) (y 0, sp y)
  rw [Prod.mk_add_mk, zero_add] at h
  simp only [txCLE_apply, tx_sp] at h
  rw [Coord.window, one_pow, inv_one, one_smul, h]

private noncomputable def W : Mat 4 4 := Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1)

private theorem cost (A : Mat 4 4) (b : ℝ) (v : V 3) :
    bil (A + b • W) (tx 1 v) (tx 1 v) = bil A (tx 1 v) (tx 1 v) + b := by
  rw [add_bil, smul_bil]
  simp [bil, W, Matrix.vecMulVec_mulVec]

section

variable {P : ℝ} {K : Set (V 3)} {g₀ : V 4 → Mat 4 4} {pin : ℝ → V 3}
    {proto : ℕ → V 4 → Mat 4 4} {δ : ℕ → ℝ → ℝ}
    {p : ℕ × ℤ → ℝ → V 3} {d : ℕ × ℤ → ℝ} {w : V 3}
    (h : PinGap P K g₀ pin proto δ p d w)
    (g : ℕ → V 4 → Mat 4 4)
    (ht : ∀ t ∈ Icc 0 P, TendsCAt 1 deep
      (fun i y => g i.1 (tx (i.2 * P + y 0) (sp y))) g₀ (tx t (pin t)))
    (he : ∀ᶠ i in deepTime, ∀ x ∈ K,
      ‖g i.1 (tx i.2 x) - proto i.1 (tx i.2 x)‖ ≤ δ i.1 i.2)
include h ht he

-- In each cycle arrange an extra constant timelike margin.

private theorem arcs_extra
    (b : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (b n))
    (hb : ∀ᶠ i in deepTime, b i.1 i.2 ≤ |δ i.1 i.2|) :
    ∃ q, ArcFamily P K pin (fun n z => g n z + b n (z 0) • W) q ∧
      ∀ᶠ i in deep, q i 0 = p i 0 := by
  -- Apply the displacement construction, prescribing displacement
  -- to hit the next seam exactly.
  have pos : ∀ᶠ i in deep, 0 < d i := h.small.eventually self_mem_nhdsWithin
  let f (i : ℕ × ℤ) (t : ℝ) := b i.1 (i.2 * P + t)
  choose u hu hu' using fun i =>
    isCompact_Icc.exists_isMaxOn (f := f i) (nonempty_Icc.mpr h.pos.le)
      ((hc _).comp (continuous_const.add continuous_id)).continuousOn
  let e (i : ℕ × ℤ) := |δ i.1 (i.2 * P + u i)|
  have ed : Tendsto (fun i => (d i)⁻¹ * e i) deep (𝓝 0) := by
    intro s hs
    suffices h : ∀ᶠ i in deep, ∀ t ∈ Icc 0 P,
        |δ i.1 (i.2 * P + t) / d i| ∈ s by
      change ∀ᶠ i in deep, (d i)⁻¹ * e i ∈ s
      filter_upwards [h, pos] with i hi hp
      simpa only [abs_div, abs_of_pos hp, ← div_eq_inv_mul, e] using hi _ (hu i)
    refine isCompact_Icc.eventually_forall_within fun t ht => ?_
    exact (h.slack t ht).abs.eventually (by rwa [abs_zero])
  have es : Tendsto e deep (𝓝 0) := by
    have := (h.small.mono_right nhdsWithin_le_nhds).mul ed
    rw [zero_mul] at this
    exact this.congr' (pos.mono fun i hi => mul_inv_cancel_left₀ hi.ne' _)
  have dom : ∀ᶠ i in deep, ∀ t ∈ Icc 0 P, f i t ≤ e i := by
    filter_upwards [(eventually_deepTime h.pos).mp hb] with i hi t ht
    exact (hu' i ht).trans (hi _ (hu i))
  let shift (i : ℕ × ℤ) := (d i)⁻¹ • (p (i.1, i.2 + 1) 0 - p i P)
  have test : Test deep 0 P K g₀ (fun t => (pin t, deriv pin t))
      (fun i z => g i.1 z + e i • W) (fun i => i.2 * P) (fun _ => 1) p d shift w := by
    have cts : Continuous (fun t => (pin t, deriv pin t)) :=
      h.cd_pin.continuous.prodMk ((h.cd_pin.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)
    refine ⟨h.pos, cts.continuousOn, h.loc, h.null, h.lorentz, ?_, h.cd, h.tends, ?_, h.small,
      h.gap, h.gain⟩
    · intro t hx
      have := ((ht t hx).prodMk (tendsCAt_const es)).andThen
        (ContDiffAt.tendsCAt (f₀ := fun z => z.1 + z.2 • W)
          (contDiffAt_fst.add (contDiffAt_snd.smul contDiffAt_const)))
      simpa only [window_one, zero_smul, add_zero] using this
    intro t ht
    simp only [energy, window_one, tx_zero, sp_tx, cost, mul_add]
    rw [show 𝓝 (0 : ℝ) = 𝓝 (0 + 0 : ℝ) by rw [add_zero]]
    refine Tendsto.add ?_ (ed.comp tendsto_fst)
    refine defect_limit (v₀ := vel pin t) (tendsto_fst.eventually pos) (h.slack t ht)
      (h.almost t ht) ?_ ?_
    · exact ((txCLE 3).continuous.tendsto _).comp
        (tendsto_const_nhds.prodMk_nhds (h.tends t ht).snd_nhds)
    filter_upwards [((tendsto_deepTime_prod h.pos t).mono_left
        (prod_mono le_rfl nhdsWithin_le_nhds)).eventually he,
      (h.tends t ht).fst_nhds.eventually (mem_interior_iff_mem_nhds.mp (h.loc t ht))]
      with z hz hk
    exact hz _ hk
  obtain ⟨q, tends, good⟩ := test.arc
  refine ⟨q, ⟨h.pos, h.periodic_pin, fun ε hε => ?_, ?_⟩, good.mono fun _ hz => hz.1⟩
  · refine isCompact_Icc.eventually_forall_within fun t ht => ?_
    exact ((tends t ht).fst_nhds.dist (h.cd_pin.continuous.continuousWithinAt.tendsto.comp
      tendsto_snd)).eventually (gt_mem_nhds (by rwa [dist_self]))
  filter_upwards [(eventually_deeper.mp good).1, (eventually_deeper.mp pos).1,
    (eventually_deeper.mp dom).1] with n hg hp hd
  intro k
  refine ⟨?_, fun t ht => ?_⟩
  · rw [(hg k).2.1, (hg (k + 1)).1]
    simp only [shift, smul_inv_smul₀ (hp k).ne', add_sub_cancel]
  obtain ⟨h₁, h₂, h₃⟩ := (hg k).2.2 t ht
  rw [energy, cost] at h₃
  refine ⟨h₁, h₂, ?_⟩
  rw [cost, tx_zero]
  exact lt_of_le_of_lt (add_le_add (le_refl _) (hd k _ ht)) h₃

/-- With seam positions prescribed exactly (used for pin selection in Ao1). -/
public theorem PinGap.arcs :
    ∃ q, ArcFamily P K pin g q ∧ ∀ᶠ i in deep, q i 0 = p i 0 := by
  simpa only [zero_smul, add_zero] using arcs_extra h g ht he (fun _ _ => 0)
    (fun _ => continuous_const) (Eventually.of_forall fun _ => abs_nonneg _)

end

public theorem make : AnchorAPI where
  arcs hd g ht he := by
    obtain ⟨_, _, _, h⟩ := hd
    obtain ⟨_, hg, _⟩ := h.arcs g ht he
    exact ⟨_, hg⟩

public theorem makeFirm : FirmAPI where
  firm hd g ht he c hc hb := by
    let b n t := c n / (1 + |t|)
    obtain ⟨_, _, _, hp⟩ := hd
    obtain ⟨_, hz, _⟩ := arcs_extra hp g ht he b
      (fun _ => continuous_const.div (continuous_const.add continuous_id.abs)
        (fun _ => (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne'))
      (hb.mono fun _ hi => le_trans hi (le_abs_self _))
    obtain ⟨a, ha, h⟩ := Arcs.anchored ⟨_, hz⟩
    refine ⟨hc, a, ha, ?_⟩
    filter_upwards [h] with i hi
    refine ⟨hi.1, fun t => ?_⟩
    obtain ⟨v, hv, h⟩ := hi.2 t
    rw [cost, tx_zero] at h
    refine ⟨v, hv, ?_⟩
    rw [neg_div]
    exact lt_neg_iff_add_neg.mpr h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Expansion.Anchor.make SmoothBranching.Expansion.Anchor.makeFirm

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.Anchor
