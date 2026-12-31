module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Attraction on existing sheets

The Wedge estimate of the persistence theorem is useful independently, as soon as we
have a sheet tracked in corrected coordinates and suitable decay in each model.
This file provides the interface. Also elementary consequences such as convergence
of a ray back to the sheet in unlimited time.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

open scoped RealArith

open Bichar Ultra Filter Set
open scoped Topology FastInstances

class WedgeAPI : Prop where
  fixed {g : Met} {h : Sheet} {P σ : ℝ} :
    h.Valid g → h.Periodic g P → |σ| = 1 → h.Strict g σ 1 →
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Wedge g Corr.unit h σ 1 T ε
  strict {σ : ℝ} {g : Hy Met} {c : Hy Corr} {h : Hy Sheet} :
    |σ| = 1 →
    Ev (h.Valid g) →
    Ev (∃ P, h.Periodic g P) →
    (∀ τ : Hy ℝ, ∃ g₀ h₀ U P₀, TracksWindow g c h τ g₀ h₀ U ∧
      h₀.Periodic g₀ P₀ ∧ h₀.Strict g₀ σ 1) →
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ 1 T ε)
  pin {σ : ℝ} {g : Hy Met} {c : Hy Corr} {h : Hy Sheet} {q : Hy (ℝ → V 3)} :
    |σ| = 1 →
    Ev (h.Valid g) →
    Ev (∃ P, h.Periodic g P) →
    Ev (h.Orbit g q) →
    (∀ τ : Hy ℝ, ∃ g₀ h₀ U P₀ q₀, TracksWindow g c h τ g₀ h₀ U ∧
      h₀.Periodic g₀ P₀ ∧ h₀.PinRates g₀ σ 2 q₀ ∧ Follows q τ q₀) →
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge g c h σ (pinWeight q) T ε)

/-! ## Normed momentum, through a correction -/

def momentum (p : V 3) : V 3 := (rad p)⁻¹ • p

lemma momentum_rad {p : V 3} (hp : p ≠ 0) : rad (momentum p) = 1 := by
  have hr := rad_pos_iff.mpr hp
  rw [momentum, rad_smul, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']

lemma momentum_scale {r : ℝ} (hr : 0 < r) (p : V 3) :
    momentum (r • p) = momentum p := by
  rw [momentum, rad_smul, abs_of_pos hr, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one, momentum]

lemma momentum_eq {p : V 3} (hp : rad p = 1) : momentum p = p := by
  rw [momentum, hp, inv_one, one_smul]

lemma normed_twice (e : Phase) : normed (normed e) = normed e := by
  refine Prod.ext rfl (show momentum (momentum e.2) = _ from ?_)
  change _ = momentum e.2
  by_cases he : e.2 = 0
  · simp only [he, momentum, smul_zero]
  exact momentum_eq (momentum_rad he)

/-- Whenever the base is near a point of weak comparison,
dressing makes infinitesimal difference to normalized momentum. -/
lemma momentum_common {U : Set (V 4)} {c : Hy Corr}
    (hc : TendsCorr uf (fun _ => c) Corr.unit U)
    {z₀ : V 4} (hz₀ : z₀ ∈ U) {z : Hy (V 4)} (hz : Near (𝓝 z₀) z) (p : Hy (V 3)) :
    ∃ v, Near (𝓝 v) (momentum p) ∧ Near (𝓝 v) (momentum (c.fwd z p)) := by
  have hreg := ev_prod_iff.mp (hc.eventually_regular z₀ hz₀) z hz
  have hf : Ev (c.Fiber z) := hreg.mono fun hr => hr.self_of_nhds.1
  by_cases hp : Ev (p = 0)
  · have hn : Near (𝓝 (momentum 0)) (momentum 0) := tendsto_const_nhds
    refine ⟨_, near_change hn (hp.mono fun h => congrArg momentum h.symm), near_change hn ?_⟩
    filter_upwards [hp, hf] with i hp hf
    rw [hp]
    exact congrArg momentum (by simpa only [zero_smul] using (hf.smul le_rfl 0).symm)
  have hp' := ev_not.mpr hp
  obtain ⟨v, hv, hn⟩ := near_angle (x := momentum p) (hp'.mono fun h => momentum_rad h)
  have hv0 : 0 < rad v := hv.symm ▸ zero_lt_one
  have hn' : Near (𝓝 v) (c.fwd z (momentum p)) :=
    tends_prod_iff.mp (hc.value z₀ hz₀ _ (rad_pos_iff.mp hv0)) (z, momentum p)
      (hz.tendsto.prodMk_nhds hn.tendsto)
  have hm : Near (𝓝 v) (momentum (c.fwd z (momentum p))) := by
    rw [← momentum_eq hv]
    exact ((continuous_rad.continuousAt.tendsto.comp hn'.tendsto).inv₀ hv0.ne').smul hn'.tendsto
  refine ⟨v, hn, near_change hm ?_⟩
  filter_upwards [hp', hf] with i hp hf
  have hr := inv_pos.mpr (rad_pos_iff.mpr hp)
  rw [show momentum p = (rad p)⁻¹ • p from rfl, hf.smul hr.le, momentum_scale hr]

lemma near_sub_zero {X : Type*} [NormedAddCommGroup X] {x₀ : X} {x y : Hy X}
    (hy : Near (𝓝 x₀) y) :
    Near (𝓝 (0 : X)) (x-y) ↔ Near (𝓝 x₀) x := by
  constructor
  · intro h
    simpa only [sub_add_cancel, zero_add] using! h.tendsto.add hy.tendsto
  · intro h
    simpa only [sub_self] using! h.tendsto.sub hy.tendsto

lemma near_norm_zero {X : Type*} [NormedAddCommGroup X] {x : Hy X} :
    Near (𝓝 (0:ℝ)) ‖x‖ ↔ Near (𝓝 (0:X)) x := by
  unfold Near
  rw [tendsto_iff_dist_tendsto_zero (a := (0:X))]
  simp only [dist_zero_right]

lemma common_limit_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    {z v : X} {x y : Hy X} (hx : Near (𝓝 v) x) (hy : Near (𝓝 v) y) :
    Near (𝓝 z) x ↔ Near (𝓝 z) y :=
  ⟨fun h => tendsto_nhds_unique hx.tendsto h.tendsto ▸ hy,
    fun h => tendsto_nhds_unique hy.tendsto h.tendsto ▸ hx⟩

variable {g : Hy Met} {c : Hy Corr} {h : Hy Sheet}

lemma TracksWindow.drift_iff {τ : Hy ℝ} {G : Met} {H : Sheet} {U : Set (V 4)}
    (hw : TracksWindow g c h τ G H U) (e : Hy Phase) :
    Near (𝓝 (0:ℝ)) (h.drift c τ e) ↔
    Near (𝓝 0) (h.defect τ (normed e)) := by
  obtain ⟨x, hx, hn⟩ := near_angle (x := angle e.1) (Ev.of_forall fun {_} => rad_angle _)
  have ho := hw.ordinary.near hx (s := 0) tendsto_const_nhds hn
  have hd := hw.tracks.near hx (s := 0) tendsto_const_nhds hn
  simp only [zero_add] at ho hd
  unfold drift defect
  rw [near_norm_zero]
  refine (near_sub_zero hd).trans (Iff.trans ?_ (near_sub_zero ho).symm)
  by_cases hr : Near (𝓝 (H.r 0 x)) (rad e.1)
  swap
  · exact iff_of_false (fun h => hr h.tendsto.fst_nhds) (fun h => hr h.tendsto.fst_nhds)
  have hb : Near (𝓝 (H.phase 0 x).1) e.1 := by
    rw [phase_fst, angle_eq hx]
    simpa only [rad_smul_angle] using! hr.tendsto.smul hn.tendsto
  have hz : Near (𝓝 (H.pt 0 x)) (tx 0 e.1) :=
    (txCLE 3).continuous.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hb.tendsto)
  obtain ⟨_, hv, hw⟩ := momentum_common hw.weak.corr (hw.inside 0 _ hx) hz e.2
  simp only [Corr.shift, Bichar.shift, tx_translate, zero_add] at hw
  exact common_limit_iff (hr.tendsto.prodMk_nhds hw.tendsto) (hr.tendsto.prodMk_nhds hv.tendsto)

def TracksWindowFamily (g : Hy Met) (c : Hy Corr) (h : Hy Sheet) : Prop :=
  ∀ τ : Hy ℝ, ∃ G H U, TracksWindow g c h τ G H U

lemma TracksWindowFamily.drift_iff (hf : TracksWindowFamily g c h)
    (s : Hy ℝ) (e : Hy Phase) :
    Near (𝓝 (0:ℝ)) (h.drift c s e) ↔
    Near (𝓝 0) (h.defect s (normed e)) :=
  let ⟨_, _, _, hw⟩ := hf s
  hw.drift_iff e

/-! ## Long-time bound -/

def InWedge (h : Sheet) (c : Corr) (w : Weight) (s : ℝ) (e : Phase) (d : ℝ) : Prop :=
  h.drift c s e ≤ d * w s (angle e.1)

structure ConeEstimate (g : Met) (c : Corr) (h : Sheet) (σ : ℝ)
    (w : Weight) (T ε : ℝ) : Prop where
  lives {s e} : h.InWedge c w s e ε → ∀ t, 0 ≤ σ * (t-s) → Lives g s e t
  contracts {s e d} : d ∈ Icc 0 ε → h.InWedge c w s e d →
    ∀ t, T ≤ σ * (t-s) → h.InWedge c w t (pRay g s e t) (d/2)

variable {σ T ε : ℝ}

lemma Wedge.estimate {G : Met} {C : Corr} {H : Sheet} {w : Weight}
    (hw : Wedge G C H σ w T ε) :
    ConeEstimate G C H σ w T ε :=
  ⟨hw.lives, hw.contracts⟩

theorem uniform_cone [RayAPI] (hσ : |σ| = 1) (hT : 0 < T) (hε : 0 ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d, (d ∈ Icc 0 ε ∧ ∃ L : ℝ, 0 < L ∧
      ∀ {g c h w}, ConeEstimate g c h σ w T ε →
        ∀ s e, h.InWedge c w s e ε →
          ∀ t, L ≤ σ * (t-s) → h.InWedge c w t (pRay g s e t) d) ∧ d < δ := by
  apply exists_of_half (r := id) _ _ hδ
  · exact ⟨ε/2, ⟨by positivity, half_le_self hε⟩, T, hT,
      fun hw s e he => hw.contracts ⟨hε,le_rfl⟩ he⟩
  rintro d ⟨hd, L, hL, hb⟩
  have hd' : d/2 ∈ Icc 0 ε := ⟨by rarith [hd.1], (half_le_self hd.1).trans hd.2⟩
  refine ⟨d/2, ⟨hd', L+T, by positivity, ?_⟩, le_rfl⟩
  intro g c h w hw s e he t ht
  let u := s + σ * L
  have hu : σ * (u-s) = L := span_mv hσ s L
  have hcomp := RayAPI.comp (hw.lives he u (hL.le.trans hu.ge))
    (hw.lives he t ((add_pos hL hT).le.trans ht))
  rw [← hcomp.1]
  exact hw.contracts hd (hb hw _ _ he u hu.ge) t (by rarith [hu, ht])

def WeightBound (w : Weight) : Prop :=
  ∀ s x, rad x = 1 → w s x ≤ 2

lemma weightBound_one : WeightBound 1 :=
  fun _ _ _ => show (1:ℝ) ≤ 2 by norm_num

lemma weightBound_pin {q : ℝ → V 3} (hq : ∀ s, rad (q s) = 1) :
    WeightBound (pinWeight q) :=
  fun s _ hx => dist_sphere hx (hq s)

theorem uniform_drift [RayAPI] (hσ : |σ| = 1) (hT : 0 < T) (hε : 0 ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ {g c h w}, ConeEstimate g c h σ w T ε → WeightBound w →
      ∀ s e, h.InWedge c w s e ε →
        ∀ t, L ≤ σ * (t-s) → h.drift c t (pRay g s e t) < δ := by
  obtain ⟨d, ⟨hd, L, _, hb⟩, hd'⟩ := uniform_cone hσ hT hε (half_pos hδ)
  refine ⟨L, fun hw hb' s e he t ht => ?_⟩
  apply lt_of_le_of_lt (hb hw s e he t ht)
  exact (mul_le_mul_of_nonneg_left (hb' t _ (rad_angle _)) hd.1).trans_lt
    (by rarith [hd'])

variable {w : Hy Weight} {s t : Hy ℝ} {e : Hy Phase}

lemma unlimited_drift [RayAPI] (hσ : |σ| = 1) (hT : 0 < T) (hε : 0 ≤ ε)
    (hw : Ev (Wedge g c h σ w T ε)) (hb : Ev (WeightBound w))
    (he : Ev (h.InWedge c w s e ε))
    (ht : Near atTop (σ * (t-s))) :
    Near (𝓝 (0:ℝ)) (h.drift c t (pRay g s e t)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨L, hl⟩ := uniform_drift hσ hT hε hδ
  filter_upwards [hw, hb, he, near_atTop.mp ht L] with i hw hb he ht
  rw [Real.dist_0_eq_abs, abs_of_nonneg (show 0 ≤ h.drift c t _ from norm_nonneg _)]
  exact hl hw.estimate hb s e he t ht

lemma TracksWindowFamily.unlimited [RayAPI] (hf : TracksWindowFamily g c h)
    (hσ : |σ| = 1) (hT : 0 < T) (hε : 0 ≤ ε)
    (hw : Ev (Wedge g c h σ w T ε)) (hb : Ev (WeightBound w))
    (he : Ev (h.InWedge c w s e ε))
    (ht : Near atTop (σ * (t-s))) :
    Near (𝓝 0) (h.defect t (pRay g s e t)) := by
  have hn := (hf.drift_iff ..).mp (unlimited_drift hσ hT hε hw hb he ht)
  simpa only [pRay, normed_twice] using hn

lemma TracksWindowFamily.tube (hf : TracksWindowFamily g c h) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Ev (∀ s e, ‖h.defect s (normed e)‖ ≤ δ → h.drift c s e ≤ ε) := by
  apply underspill (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))
  intro δ hd
  refine ev_forall.mpr fun s => ev_forall.mpr fun e => ev_imp.mpr fun he => ?_
  have hn := near_norm_zero.mp
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) he
      (hd.tendsto.mono_right nhdsWithin_le_nhds))
  exact ((hf.drift_iff s e).mpr hn).ev (ge_mem_nhds hε)

lemma Raw.corrected_unit {H : Sheet} {G : Met} (hv : H.Raw G) :
    H.corrected Corr.unit = H := by
  apply Sheet.ext
  funext ⟨s,x⟩
  exact Prod.ext rfl (momentum_eq (hv.unit s x))

lemma Raw.drift_unit {H : Sheet} {G : Met} (hv : H.Raw G) (s : ℝ) (e : Phase) :
    H.drift Corr.unit s e = ‖H.defect s (normed e)‖ := by
  rw [drift, hv.corrected_unit]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
