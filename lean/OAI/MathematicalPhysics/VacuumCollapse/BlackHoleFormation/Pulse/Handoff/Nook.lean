module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Far
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Props
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM.Expansion

/-!
# An AF corner of the past wing
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set Filter Kerr AP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Ultra ADM

/-- A small open cone beyond every compact set. -/
def nook : Filter (V 4) :=
  comap x (𝓝[>] 0) ⊓ 𝓟 {z | z 0 * x z ∈ Ioo 0.997 1.003}

lemma nook_x : Tendsto x nook (𝓝[>] 0) :=
  tendsto_iff_comap.mpr inf_le_left

lemma nook_product : ∀ᶠ z in nook, z 0 * x z ∈ Ioo 0.997 1.003 :=
  mem_of_superset (mem_inf_of_right (mem_principal_self _)) (Subset.refl _)

lemma nook_v : Tendsto (fun z => z 0) nook atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h : Tendsto (fun z => b * x z) nook (𝓝 (b * 0)) :=
    tendsto_const_nhds.mul (nook_x.mono_right nhdsWithin_le_nhds)
  filter_upwards [h.eventually (gt_mem_nhds (by rw [mul_zero]; norm_num : b * 0 < 0.997)),
    nook_x.eventually self_mem_nhdsWithin, nook_product] with z hb hx hp
  exact le_of_lt ((mul_lt_mul_iff_left₀ (show 0 < x z from hx)).mp (hb.trans hp.1))

lemma eventually_pastZone (A : ℝ) (hA : 0 < A) (T : ℝ) :
    ∀ᶠ z in nook, z ∈ pastZone A T := by
  have h := (tendsto_mul_vShift.comp nook_x).add
    (tendsto_const_nhds (x := T) |>.mul (nook_x.mono_right nhdsWithin_le_nhds))
  filter_upwards [nook_v.eventually (eventually_gt_atTop (5.2 * A)),
    nook_x.eventually self_mem_nhdsWithin, nook_product,
    h.eventually (lt_mem_nhds (by rw [mul_zero]; norm_num : 1.003 < 2 + T * 0))] with z hv hx hp h
  have hx : 0 < x z := hx
  change 1.003 < x z * vShift (x z) + T * x z at h
  refine ⟨hv, hx, ?_, (mul_lt_mul_iff_left₀ hx).mp ?_⟩
  · linarith only [hp.2, mul_pos hA hx]
  · rw [cTime]; linarith only [h, hp.2]

lemma nook_open {P : V 4 → Prop} (h : ∀ᶠ z in nook, P z) :
    ∀ᶠ z in nook, ∀ᶠ y in 𝓝 z, P y := by
  obtain ⟨_, ⟨s, hs, hs'⟩, _, hp, e⟩ := mem_inf_iff.mp h
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝 t, u ∈ s := by
    filter_upwards [eventually_eventually_nhdsWithin.2 hs, self_mem_nhdsWithin] with t ht hpos
    exact (nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hpos)) ▸ ht
  filter_upwards [nook_x.eventually hd, nook_product] with z hx hz
  filter_upwards [continuous_x.continuousAt.eventually hx,
    ((continuous_apply 0).mul continuous_x).continuousAt.eventually (isOpen_Ioo.mem_nhds hz)]
    with y hy hy'
  exact show y ∈ {z | P z} from e.symm ▸ ⟨hs' hy, hp hy'⟩

private lemma nook_zoom {r : Hy ℝ} (hr : Near atTop r) {z₀} (hz₀ : z₀ ∈ patch)
    {z : Hy (V 4)} (hz : Near (𝓝 z₀) z) : Near nook (zoom r z) := by
  obtain ⟨⟨hp, h2⟩, ht⟩ := patch_bounds hz₀
  have Xn := hz.map_nhds continuous_x.continuousAt
  have p := hr.ev (eventually_gt_atTop 0)
  have R : Near (𝓝 0) (r⁻¹ * x z) :=
    zero_mul (x z₀) ▸ (hr.map tendsto_inv_atTop_zero).mul Xn
  have e : Ev (r⁻¹ * x z = x (zoom r z)) := by
    filter_upwards [Xn.ev (gt_mem_nhds h2), R.ev (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))]
      with i h h' using (x_zoom h h').symm
  apply tendsto_inf.2
  constructor
  · apply tendsto_comap_iff.2
    suffices Near (𝓝[>] 0) (r⁻¹ * x z) from (this.congr e).tendsto
    exact R.within (by
      filter_upwards [p, Xn.ev_pos hp] with i p x using mul_pos (inv_pos.mpr p) x)
  · apply tendsto_principal.2
    filter_upwards [p, e, ((hz.apply 0).mul Xn).open isOpen_Ioo ht] with i p e h
    change zoom r z 0 * x (zoom r z) ∈ Ioo 0.997 1.003
    rwa [zoom_time, ← e, mul_mul_mul_comm, mul_inv_cancel₀ p.ne', one_mul]

/-- The expansion, with control of all derivatives and actual smoothness
on a small conical neighborhood of the spatial end. -/
structure FitsBundle (E : Expansion) (c : Charge) (g : V 4 → Mat 4 4) : Prop where
  charge : c.Smooth
  fits (j : ℕ) : E.Fits j c g
  cd : ∀ᶠ z in nook, ContDiffAt ℝ ∞ g z

variable {E : Expansion} {c d : Charge} {g h : V 4 → Mat 4 4}

lemma fits_congr {j : ℕ} (hf : E.Fits j c g) (he : g =ᶠ[nook] h) : E.Fits j c h :=
  hf.congr fun _ hr _ hz₀ _ hz => (nook_zoom hr hz₀ hz).ev (nook_open he.symm)

lemma FitsBundle.congr (f : FitsBundle E c g) (hc : ∀ q, q ≠ 0 → c q = d q)
    (he : g =ᶠ[nook] h) : FitsBundle E d h where
  charge := fun q hq =>
    (f.charge q hq).congr_of_eventuallyEq
      ((eventually_ne_nhds hq).mono fun p hp => (hc p hp).symm)
  fits j := by
    have := fits_congr (f.fits j) he
    rwa [Expansion.Fits, E.ext hc] at this
  cd := by
    filter_upwards [f.cd, nook_open he.symm] with z hc hz using hc.congr_of_eventuallyEq hz

lemma FitsBundle.smooth (f : FitsBundle E c g) :
    ∀ᶠ z in comap x (𝓝[>] 0) ⊓ comap (fun z : V 4 => z 0 * x z) (𝓝 1), ContDiffAt ℝ ∞ g z := by
  apply f.cd.filter_mono
  unfold nook
  refine inf_le_inf le_rfl (le_principal_iff.mpr ?_)
  exact ⟨_, Ioo_mem_nhds (by norm_num : (0.997 : ℝ) < 1) (by norm_num : (1 : ℝ) < 1.003), Subset.refl _⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
