module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEnds

/-!
# Geodesic theory interface

Work under the contract class `[GeoAPI]`. It has a subset `GeoCore` of its fields broken out
for staging the proof; downstream users need only assume `[GeoAPI]`.

## Usage

Suppose `g : Lor M`, `U : Set M`, `hg : g.Regular 2 U`, `p : Tangent M`, `hp : p.base ∈ U`.

* `hg.geoOn_flow p` is `g.GeoOn (g.flow U p) (g.life U p)`.
* `g.flow_zero U p`, `hg.isOpen_life p`, `hg.isOpen_lives`
* For `ht : g.Lives U p t`, see namespace `Lives`, e.g. `ht.pos_mem`,
  `ht.hasVelAt_pos hg`, `ht.flow_add hg ...`.
  With `ht : t ∈ g.life U p` change its type first for dot notation.
* `hg.exists_normal hp ...` gives arbitrarily small totally normal opens.

See also:

* `Lor.Geo.Defs` (`Lives.of_mem`, `Lives.mono`, `GaussAPI`)
* `Lor.Geo.Path` (geodesics as causal or timelike paths)
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set Filter
open scoped Topology Matrix ContDiff

class GeoCore : Prop where
  good_geoEvolution {M : Mfd 4} {g : Lor M} {U : Set M}
      (hg : g.Regular 2 U) : (g.geoEvolution U).Good

  continuousOn {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ}
      (h : g.GeoOn γ I) : ContinuousOn γ I

  congr {M : Mfd 4} {g : Lor M} {γ δ : ℝ → Tangent M} {I : Set ℝ}
      (h : g.GeoOn γ I) (he : EqOn δ γ I) : g.GeoOn δ I

  congr_metric {M : Mfd 4} {g f : Lor M} {γ : ℝ → Tangent M} {I : Set ℝ}
      (h : g.GeoOn γ I) (he : ∀ t ∈ I, g.mat =ᶠ[𝓝 (γ t).base] f.mat) : f.GeoOn γ I

  affine {M : Mfd 4} {g : Lor M} {γ : ℝ → Tangent M} {I J : Set ℝ}
      (h : g.GeoOn γ I) {a b : ℝ} (hm : MapsTo (fun t => a + b * t) J I) :
      g.GeoOn (fun t => b • γ (a + b * t)) J

  geoOn_const {M : Mfd 4} (g : Lor M) (x : M) (I : Set ℝ) : g.GeoOn (fun _ => ⟨x, 0⟩) I

  geoOn_flat_iff (g : Lor (flat 4)) {γ : ℝ → Tangent (flat 4)} {I : Set ℝ} :
      g.GeoOn γ I ↔ ∀ t ∈ I,
        HasDerivWithinAt (fun s => ((γ s).base : V 4)) (γ t).vec I t ∧
        HasDerivWithinAt (fun s => (γ s).vec)
          (-Coord.christApply g.mat (γ t).base (γ t).vec (γ t).vec) I t

  geoOn {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W : Set N} {f : M → N}
      (he : g.LocalIso h 1 U W f) (hg : g.Regular 2 U) (hh : h.Regular 2 W)
      {γ : ℝ → Tangent M} {I : Set ℝ} (hγ : g.GeoOn γ I)
      (hU : MapsTo (fun t => (γ t).base) I U) :
      h.GeoOn (fun t => tangentMap M N f (γ t)) I

  cdAt_flow {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t) {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞) :
      CdAt (M.TM hg.reg₂ ×ᵐ line) (M.TM hg.reg₂) k
        (Function.uncurry (g.flow U)) (p, t)

  cdAt_pos {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t) {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞) :
      CdAt (M.TM hg.reg₂ ×ᵐ line) M k (Function.uncurry (g.pos U)) (p, t)

  cdAt_exp {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M}
      (ht : g.Lives U p 1) {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞) :
      CdAt (M.TM hg.reg₂) M k (g.exp U) p

  cdAt_path {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t) {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞) :
      CdAt line M k (g.pos U p) t

export GeoCore (geoOn_const geoOn_flat_iff)

namespace Regular
export GeoCore (good_geoEvolution)
end Regular

namespace GeoOn
export GeoCore (continuousOn congr congr_metric affine)
end GeoOn

namespace LocalIso
export GeoCore (geoOn)
end LocalIso

namespace Lives
export GeoCore (cdAt_flow cdAt_pos cdAt_exp cdAt_path)
end Lives

class GeoAPI : Prop extends GeoCore where
  normSq_flow {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t) (hg : g.Regular 2 U) :
      g.normSq (g.flow U p t) = g.normSq p

  flow_time_iff {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t) (hg : g.Regular 2 U) :
      g.Time (g.flow U p t) ↔ g.Time p

  flow_causal_iff {M : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {t : ℝ}
      (ht : g.Lives U p t) (hg : g.Regular 2 U) :
      g.IsCausal (g.flow U p t) ↔ g.IsCausal p

  jac_exp_zero {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
      {x : M} (hx : x ∈ U) (a b : V 4) :
      jac (M.TM hg.reg₂) M (g.exp U) ⟨x, 0⟩ *ᵥ (vprod _ _ (a, b)) = a + b

  exists_normal {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
      {x : M} (hx : x ∈ U) {W : Set M} (hW : W ∈ 𝓝 x) :
      ∃ Ω : Set M, g.Normal Ω ∧ x ∈ Ω ∧ Ω ⊆ U ∩ W

  cdAt_log_of_regular {M : Mfd 4} {g : Lor M} {U : Set M} (hN : g.Normal U)
      {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞)
      {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
      CdAt (M ×ᵐ M) (M.TM hg.reg₂) k (Function.uncurry (g.log U)) (x, y)

namespace Lives
export GeoAPI (normSq_flow flow_time_iff flow_causal_iff)
end Lives

namespace Regular
export GeoAPI (jac_exp_zero exists_normal)
end Regular

namespace Normal
export GeoAPI (cdAt_log_of_regular)
end Normal

variable {M N : Mfd 4} {g : Lor M} {g' : Lor N} {U W : Set M} {U' : Set N}
variable {γ : ℝ → Tangent M} {I J : Set ℝ} {p : Tangent M} {s t : ℝ} {x y : M}

section Core
variable [GeoCore]

/-! ## Basic flow properties -/

lemma Regular.lives_zero (hg : g.Regular 2 U) (hp : p.base ∈ U) : g.Lives U p 0 :=
  hg.good_geoEvolution.lives_refl hp

lemma Regular.geoOn_flow (hg : g.Regular 2 U) (p : Tangent M) :
    g.GeoOn (g.flow U p) (g.life U p) := (hg.good_geoEvolution.sol_flow 0 p).1

lemma Regular.isOpen_lives (hg : g.Regular 2 U) :
    IsOpen {z : Tangent M × ℝ | g.Lives U z.1 z.2} :=
  hg.good_geoEvolution.isOpen_flowSet.preimage ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

lemma Regular.isOpen_life (hg : g.Regular 2 U) (p : Tangent M) :
    IsOpen (g.life U p) := hg.good_geoEvolution.isOpen_life 0 p

lemma Lives.eventually (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    ∀ᶠ z in 𝓝 (p, t), g.Lives U z.1 z.2 := hg.isOpen_lives.mem_nhds ht

lemma Lives.eventually_time (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    ∀ᶠ s in 𝓝 t, g.Lives U p s := (hg.isOpen_life p).mem_nhds ht

lemma Lives.eventually_phase (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    ∀ᶠ q in 𝓝 p, g.Lives U q t :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (ht.eventually hg)

lemma Lives.cdAt_flow_one (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    CdAt (M.TM hg.reg₂ ×ᵐ line) (M.TM hg.reg₂) 1 (Function.uncurry (g.flow U)) (p, t) :=
  ht.cdAt_flow hg le_rfl (by decide)

lemma Lives.cdAt_flow_infty (ht : g.Lives U p t) (hg : g.Regular ∞ U) :
    CdAt (M.TM hg.reg₂ ×ᵐ line) (M.TM hg.reg₂) ∞ (Function.uncurry (g.flow U)) (p, t) :=
  ht.cdAt_flow hg (by decide) le_rfl

lemma Lives.continuousAt_flow (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    ContinuousAt (Function.uncurry (g.flow U)) (p, t) :=
  (continuousWithinAt_univ ..).mp (ht.cdAt_flow_one hg).1

lemma Lives.cdAt_pos_one (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    CdAt (M.TM hg.reg₂ ×ᵐ line) M 1 (Function.uncurry (g.pos U)) (p, t) :=
  ht.cdAt_pos hg le_rfl (by decide)

lemma Lives.cdAt_pos_infty (ht : g.Lives U p t) (hg : g.Regular ∞ U) :
    CdAt (M.TM hg.reg₂ ×ᵐ line) M ∞ (Function.uncurry (g.pos U)) (p, t) :=
  ht.cdAt_pos hg (by decide) le_rfl

lemma Lives.continuousAt_pos (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    ContinuousAt (Function.uncurry (g.pos U)) (p, t) :=
  (continuousWithinAt_univ ..).mp (ht.cdAt_pos_one hg).1

lemma Lives.cdAt_exp_one (ht : g.Lives U p 1) (hg : g.Regular 2 U) :
    CdAt (M.TM hg.reg₂) M 1 (g.exp U) p :=
  ht.cdAt_exp hg le_rfl (by decide)

lemma Lives.cdAt_exp_infty (ht : g.Lives U p 1) (hg : g.Regular ∞ U) :
    CdAt (M.TM hg.reg₂) M ∞ (g.exp U) p :=
  ht.cdAt_exp hg (by decide) le_rfl

lemma Lives.continuousAt_exp (ht : g.Lives U p 1) (hg : g.Regular 2 U) :
    ContinuousAt (g.exp U) p :=
  (continuousWithinAt_univ ..).mp (ht.cdAt_exp_one hg).1

lemma Lives.cdAt_path_one (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    CdAt line M 1 (g.pos U p) t :=
  ht.cdAt_path hg le_rfl (by decide)

lemma Lives.cdAt_path_infty (ht : g.Lives U p t) (hg : g.Regular ∞ U) :
    CdAt line M ∞ (g.pos U p) t :=
  ht.cdAt_path hg (by decide) le_rfl

lemma Lives.continuousAt_path (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    ContinuousAt (g.pos U p) t :=
  (continuousWithinAt_univ ..).mp (ht.cdAt_path_one hg).1

lemma Lives.hasVelAt_pos (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    HasVelAt M (g.pos U p) (g.flow U p t).vec t := by
  have hm : g.life U p ∈ 𝓝 t := (hg.isOpen_life p).mem_nhds ht
  obtain ⟨hc, hd⟩ := (hg.geoOn_flow p).hasVelWithinAt ht
  refine ⟨(hc.continuousAt hm).continuousWithinAt, (hd.hasFDerivAt ?_).hasFDerivWithinAt⟩
  have he := line.mem t
  apply ((line.chart t).continuousAt_symm ((line.chart t).map_source he)).preimage_mem_nhds
  rwa [(line.chart t).left_inv he]

/-! ## Uniqueness -/

lemma GeoOn.flow_eq (h : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hU : MapsTo (fun r => (γ r).base) I U) (ht : uIcc 0 t ⊆ I) (h0 : γ 0 = p) :
    g.flow U p t = γ t := by
  subst p
  exact hg.good_geoEvolution.eq_of_sol isPreconnected_uIcc (γ := γ)
    ⟨h.mono ht, hU.mono_left ht⟩ left_mem_uIcc right_mem_uIcc

lemma GeoOn.unique {δ : ℝ → Tangent M} (hγ : g.GeoOn γ I) (hδ : g.GeoOn δ I)
    (hg : g.Regular 2 U) (hU : MapsTo (fun r => (γ r).base) I U)
    (hU' : MapsTo (fun r => (δ r).base) I U) (hI : I.OrdConnected)
    (ht : t ∈ I) (he : γ t = δ t) : EqOn γ δ I :=
  hg.good_geoEvolution.unique hI.isPreconnected ⟨hγ, hU⟩ ⟨hδ, hU'⟩ ht he

lemma Lives.flow_mono (ht : g.Lives U p t) (hg : g.Regular 2 W) (hU : U ⊆ W) :
    g.flow W p t = g.flow U p t := by
  obtain ⟨γ, hγ, hm, h0, he⟩ := ht.exists_geo
  exact (hγ.flow_eq hg (hm.mono_right hU) Subset.rfl h0).trans he

lemma Lives.pos_mono (ht : g.Lives U p t) (hg : g.Regular 2 W) (hU : U ⊆ W) :
    g.pos W p t = g.pos U p t :=
  congrArg Tangent.base (ht.flow_mono hg hU)

lemma Lives.restrict (ht : g.Lives U p t) (hg : g.Regular 2 U)
    (hm : MapsTo (g.pos U p) (uIcc 0 t) W) : g.Lives W p t :=
  lives_iff.mpr ⟨_, (hg.geoOn_flow p).mono ht.uIcc_subset, hm, flow_zero ..⟩

lemma Regular.lives_subset_iff (hg : g.Regular 2 U) (hW : W ⊆ U) :
    g.Lives W p t ↔ g.Lives U p t ∧ MapsTo (g.pos U p) (uIcc 0 t) W := by
  refine ⟨?_, fun ⟨ht, hm⟩ => ht.restrict hg hm⟩
  intro ht
  refine ⟨ht.mono hW, ?_⟩
  intro s hs
  rw [(ht.of_mem hs).pos_mono hg hW]
  exact (ht.of_mem hs).pos_mem

lemma geoEvolution_congr {f : Lor M} (hU : IsOpen U) (he : EqOn g.mat f.mat U) :
    g.geoEvolution U = f.geoEvolution U := by
  unfold geoEvolution
  refine congrArg (Evolution.mk _) ?_
  funext γ I
  apply propext
  have hloc : ∀ x ∈ U, g.mat =ᶠ[𝓝 x] f.mat :=
    fun _ hx => eventually_of_mem (hU.mem_nhds hx) fun _ hy => he hy
  exact ⟨fun ⟨h, hm⟩ => ⟨h.congr_metric (fun _ ht => hloc _ (hm ht)), hm⟩,
    fun ⟨h, hm⟩ => ⟨h.congr_metric (fun _ ht => (hloc _ (hm ht)).symm), hm⟩⟩

lemma lives_congr {f : Lor M} (hU : IsOpen U) (he : EqOn g.mat f.mat U) :
    g.Lives U p t ↔ f.Lives U p t := by
  unfold Lives
  rw [geoEvolution_congr hU he]

lemma flow_congr {f : Lor M} (hU : IsOpen U) (he : EqOn g.mat f.mat U) :
    g.flow U = f.flow U := by
  unfold flow
  rw [geoEvolution_congr hU he]

/-! ## Time translation -/

lemma GeoOn.shift (h : g.GeoOn γ I) (s : ℝ) (hm : MapsTo (fun r => s + r) J I) :
    g.GeoOn (fun r => γ (s + r)) J := by
  simpa only [one_mul, one_smul] using h.affine (a := s) (b := 1) (J := J) (by simpa only [one_mul])

omit [GeoCore] in
private lemma shift_maps (hst : uIcc s t ⊆ I) :
    MapsTo (fun r => s + r) (uIcc 0 (t - s)) I := by
  rwa [mapsTo_iff_image_subset, image_const_add_uIcc, add_zero, add_sub_cancel]

lemma GeoOn.lives (h : g.GeoOn γ I)
    (hU : MapsTo (fun r => (γ r).base) I U) (hst : uIcc s t ⊆ I) :
    g.Lives U (γ s) (t - s) :=
  lives_iff.mpr ⟨_, h.shift s (shift_maps hst), fun _ hr => hU (shift_maps hst hr),
    congrArg γ (add_zero _)⟩

lemma GeoOn.flow_sub (h : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hU : MapsTo (fun r => (γ r).base) I U) (hst : uIcc s t ⊆ I) :
    g.flow U (γ s) (t - s) = γ t := by
  have e := (h.shift s (shift_maps hst)).flow_eq hg (fun _ hr => hU (shift_maps hst hr))
    Subset.rfl (congrArg γ (add_zero _))
  simpa only [add_sub_cancel] using e

omit [GeoCore] in
lemma mapsTo_pos : MapsTo (g.pos U p) (g.life U p) U := fun _ ht => Lives.pos_mem ht

lemma Lives.sub (hs : g.Lives U p s) (hg : g.Regular 2 U) (ht : g.Lives U p t) :
    g.Lives U (g.flow U p s) (t - s) :=
  (hg.geoOn_flow p).lives mapsTo_pos ((g.life_ordConnected U p).uIcc_subset hs ht)

lemma Lives.flow_sub (hs : g.Lives U p s) (hg : g.Regular 2 U) (ht : g.Lives U p t) :
    g.flow U (g.flow U p s) (t - s) = g.flow U p t :=
  (hg.geoOn_flow p).flow_sub hg mapsTo_pos ((g.life_ordConnected U p).uIcc_subset hs ht)

lemma Lives.back (hs : g.Lives U p s) (hg : g.Regular 2 U) :
    g.Lives U (g.flow U p s) (-s) := by
  simpa only [zero_sub] using hs.sub hg hs.zero

lemma Lives.flow_back (hs : g.Lives U p s) (hg : g.Regular 2 U) :
    g.flow U (g.flow U p s) (-s) = p := by
  simpa only [zero_sub, flow_zero] using hs.flow_sub hg hs.zero

lemma Lives.add (hs : g.Lives U p s) (hg : g.Regular 2 U)
    (ht : g.Lives U (g.flow U p s) t) : g.Lives U p (s + t) := by
  have h := (hs.back hg).sub hg ht
  rwa [hs.flow_back hg, sub_neg_eq_add, add_comm] at h

lemma Lives.add_iff (hs : g.Lives U p s) (hg : g.Regular 2 U) :
    g.Lives U p (s + t) ↔ g.Lives U (g.flow U p s) t := by
  refine ⟨fun h => ?_, hs.add hg⟩
  simpa only [add_sub_cancel_left] using hs.sub hg h

lemma Lives.flow_add (hs : g.Lives U p s) (hg : g.Regular 2 U)
    (ht : g.Lives U (g.flow U p s) t) :
    g.flow U p (s + t) = g.flow U (g.flow U p s) t := by
  simpa only [add_sub_cancel_left] using (hs.flow_sub hg (hs.add hg ht)).symm

/-! ## Rescaling -/

variable {a : ℝ}

lemma GeoOn.scale (h : g.GeoOn γ I) (a : ℝ) (hm : MapsTo (fun r => a * r) J I) :
    g.GeoOn (fun r => a • γ (a * r)) J := by
  simpa only [zero_add] using h.affine (a := 0) (b := a) (J := J) (by simpa only [zero_add])

omit [GeoCore] in
private lemma scale_maps (ht : uIcc 0 (a * t) ⊆ I) :
    MapsTo (fun r => a * r) (uIcc 0 t) I := by
  rwa [mapsTo_iff_image_subset, image_const_mul_uIcc, mul_zero]

lemma Lives.smul (ht : g.Lives U p (a * t)) : g.Lives U (a • p) t := by
  obtain ⟨γ, hγ, hm, rfl⟩ := lives_iff.mp ht
  exact lives_iff.mpr ⟨_, hγ.scale a (scale_maps Subset.rfl),
    fun _ hr => hm (scale_maps Subset.rfl hr), by rw [mul_zero]⟩

lemma Regular.lives_smul (hg : g.Regular 2 U) :
    g.Lives U (a • p) t ↔ g.Lives U p (a * t) := by
  refine ⟨fun ht => ?_, fun ht => ht.smul⟩
  by_cases ha : a = 0
  · rw [ha, zero_mul]
    exact hg.lives_zero ht.base_mem
  have h : g.Lives U (a • p) (a⁻¹ * (a * t)) := by rwa [inv_mul_cancel_left₀ ha]
  have h' := h.smul
  rwa [← mul_smul, inv_mul_cancel₀ ha, one_smul] at h'

lemma Lives.flow_smul (ht : g.Lives U p (a * t)) (hg : g.Regular 2 U) :
    g.flow U (a • p) t = a • g.flow U p (a * t) :=
  ((hg.geoOn_flow p).scale a (scale_maps ht.uIcc_subset)).flow_eq hg
    (fun _ hr => mapsTo_pos (scale_maps ht.uIcc_subset hr)) Subset.rfl
    (by rw [mul_zero, flow_zero])

lemma Lives.smul_one (ht : g.Lives U p t) : g.Lives U (t • p) 1 :=
  (show g.Lives U p (t * 1) from (mul_one t).symm ▸ ht).smul

lemma Lives.exp_smul (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    g.exp U (t • p) = g.pos U p t := by
  have h : g.Lives U p (t * 1) := by rwa [mul_one]
  rw [exp, pos, h.flow_smul hg, mul_one]
  rfl

lemma Regular.lives_neg (hg : g.Regular 2 U) :
    g.Lives U (-p) t ↔ g.Lives U p (-t) := by
  rw [Tangent.neg_eq_smul, hg.lives_smul, neg_one_mul]

lemma Lives.flow_neg (ht : g.Lives U p (-t)) (hg : g.Regular 2 U) :
    g.flow U (-p) t = -g.flow U p (-t) := by
  rw [Tangent.neg_eq_smul, Tangent.neg_eq_smul]
  have h : g.Lives U p (-1 * t) := by rwa [neg_one_mul]
  simpa only [neg_one_mul] using h.flow_smul hg

/-! ## Stationary solutions -/

lemma lives_zero_vec (g : Lor M) (hx : x ∈ U) (t : ℝ) : g.Lives U ⟨x, 0⟩ t :=
  lives_iff.mpr ⟨_, g.geoOn_const x _, fun _ _ => hx, rfl⟩

lemma Regular.flow_zero_vec (hg : g.Regular 2 U) (hx : x ∈ U) (t : ℝ) :
    g.flow U ⟨x, 0⟩ t = ⟨x, 0⟩ :=
  (g.geoOn_const x _).flow_eq hg (fun _ _ => hx) Subset.rfl rfl

lemma Regular.exp_zero (hg : g.Regular 2 U) (hx : x ∈ U) : g.exp U ⟨x, 0⟩ = x :=
  congrArg Tangent.base (hg.flow_zero_vec hx 1)

lemma Lives.flow_vec_ne_zero (ht : g.Lives U p t) (hg : g.Regular 2 U) (hv : p.vec ≠ 0) :
    (g.flow U p t).vec ≠ 0 := by
  intro he
  have h : g.flow U p t = ⟨g.pos U p t, 0⟩ := Tangent.ext rfl he
  apply hv
  rw [← ht.flow_back hg, h, hg.flow_zero_vec ht.pos_mem]

/-! ## Local isometries -/

variable {f : M → N}

lemma LocalIso.lives (he : g.LocalIso g' 1 U U' f) (hg : g.Regular 2 U)
    (hg' : g'.Regular 2 U') (ht : g.Lives U p t) :
    g'.Lives U' (tangentMap M N f p) t := by
  obtain ⟨_, hγ, hm, rfl⟩ := lives_iff.mp ht
  exact lives_iff.mpr ⟨_, he.geoOn hg hg' hγ hm, fun _ hr => he.mapsTo (hm hr), rfl⟩

lemma LocalIso.map_flow (he : g.LocalIso g' 1 U U' f) (hg : g.Regular 2 U)
    (hg' : g'.Regular 2 U') (ht : g.Lives U p t) :
    tangentMap M N f (g.flow U p t) = g'.flow U' (tangentMap M N f p) t :=
  ((he.geoOn hg hg' (hg.geoOn_flow p) mapsTo_pos).flow_eq hg'
    (fun _ hr => he.mapsTo (mapsTo_pos hr)) ht.uIcc_subset
    (congrArg (tangentMap M N f) (g.flow_zero U p))).symm

lemma LocalIso.map_pos (he : g.LocalIso g' 1 U U' f) (hg : g.Regular 2 U)
    (hg' : g'.Regular 2 U') (ht : g.Lives U p t) :
    f (g.pos U p t) = g'.pos U' (tangentMap M N f p) t :=
  congrArg Tangent.base (he.map_flow hg hg' ht)

lemma LocalIso.map_exp (he : g.LocalIso g' 1 U U' f) (hg : g.Regular 2 U)
    (hg' : g'.Regular 2 U') (ht : g.Lives U p 1) :
    f (g.exp U p) = g'.exp U' (tangentMap M N f p) :=
  he.map_pos hg hg' ht

/-! ## Logarithm properties -/

omit [GeoCore] in
lemma Normal.continuousAt_log (h : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    ContinuousAt (Function.uncurry (g.log U)) (x, y) :=
  (continuousWithinAt_univ ..).mp (h.cdAt_log hx hy).1

lemma Normal.log_self (h : g.Normal U) (hx : x ∈ U) : g.log U x x = ⟨x, 0⟩ := by
  have e := h.log_exp (g.lives_zero_vec hx 1)
  rwa [h.toRegular.exp_zero hx] at e

lemma Normal.log_pos (h : g.Normal U) (ht : g.Lives U p t) :
    g.log U p.base (g.pos U p t) = t • p := by
  rw [← ht.exp_smul h.toRegular]
  exact h.log_exp ht.smul_one

lemma GeoOn.log (hγ : g.GeoOn γ I) (h : g.Normal U)
    (hU : MapsTo (fun r => (γ r).base) I U) (hst : uIcc s t ⊆ I) :
    g.log U (γ s).base (γ t).base = (t - s) • γ s := by
  rw [← hγ.flow_sub h.toRegular hU hst]
  exact h.log_pos (hγ.lives hU hst)

lemma Normal.log_swap (h : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    g.log U y x = -g.flow U (g.log U x y) 1 := by
  have ht := h.lives_log hx hy
  have hb : (g.flow U (g.log U x y) 1).base = y := h.exp_log hx hy
  have e := h.log_pos (ht.back h.toRegular)
  rw [hb, pos, ht.flow_back h.toRegular, log_base] at e
  exact e.trans (Tangent.neg_eq_smul _).symm

lemma Normal.injOn_pos (h : g.Normal U) (hv : p.vec ≠ 0) :
    InjOn (g.pos U p) (g.life U p) := by
  intro s hs t ht he
  have he' : s • p = t • p := by rw [← h.log_pos hs, ← h.log_pos ht, he]
  have he'' : s • p.vec = t • p.vec := congrArg Tangent.vec he'
  exact smul_left_injective ℝ hv he''

/-- Two-point form of the exponential as partial homeomorphism. -/
def Normal.expHomeomorph (h : g.Normal U) :
    OpenPartialHomeomorph (Tangent M) (M × M) where
  toFun v := (v.base, g.exp U v)
  invFun := Function.uncurry (g.log U)
  source := {v | g.Lives U v 1}
  target := U ×ˢ U
  map_source' _ hv := ⟨Lives.base_mem hv, Lives.pos_mem hv⟩
  map_target' _ hxy := h.lives_log hxy.1 hxy.2
  left_inv' _ hv := h.log_exp hv
  right_inv' _ hxy := Prod.ext rfl (h.exp_log hxy.1 hxy.2)
  open_source := isOpen_iff_mem_nhds.mpr fun _ hv => Lives.eventually_phase hv h.toRegular
  open_target := h.isOpen.prod h.isOpen
  continuousOn_toFun _ hv :=
    (Tangent.continuous_base.continuousAt.prodMk
      (Lives.continuousAt_exp hv h.toRegular)).continuousWithinAt
  continuousOn_invFun _ hxy := (h.continuousAt_log hxy.1 hxy.2).continuousWithinAt

end Core

variable [GeoAPI]

lemma Lives.locally_injOn_pos (ht : g.Lives U p t) (hg : g.Regular 2 U) (hv : p.vec ≠ 0) :
    ∃ I ∈ 𝓝 t, InjOn (g.pos U p) I := by
  obtain ⟨Ω, h, hx, hΩ⟩ := hg.exists_normal ht.pos_mem univ_mem
  let q := g.flow U p t
  have h0 : g.Lives Ω q 0 := h.toRegular.lives_zero hx
  have hs : Ω ⊆ U := fun _ hz => (hΩ hz).1
  refine ⟨(fun s => s - t) ⁻¹' g.life Ω q, ?_, ?_⟩
  · apply (continuousAt_id.sub continuousAt_const).preimage_mem_nhds
    simpa only [Pi.sub_apply, id_eq, sub_self] using (h.toRegular.isOpen_life q).mem_nhds h0
  · have e (s) (hs' : g.Lives Ω q (s - t)) :
        g.pos U p s = g.pos Ω q (s - t) := by
      rw [← hs'.pos_mono hg hs]
      simpa only [add_sub_cancel] using congrArg Tangent.base (ht.flow_add hg (hs'.mono hs))
    intro r hr s hs' he
    rw [e r hr, e s hs'] at he
    exact sub_left_inj.mp (h.injOn_pos (ht.flow_vec_ne_zero hg hv) hr hs' he)

/-! ## Conservation laws -/

lemma Lives.time (ht : g.Lives U p t) (hg : g.Regular 2 U) (hp : g.Time p) :
    g.Time (g.flow U p t) :=
  (ht.flow_time_iff hg).mpr hp

lemma Lives.isCausal (ht : g.Lives U p t) (hg : g.Regular 2 U) (hp : g.IsCausal p) :
    g.IsCausal (g.flow U p t) :=
  (ht.flow_causal_iff hg).mpr hp

lemma Lives.unitTime (ht : g.Lives U p t) (hg : g.Regular 2 U) (hp : g.UnitTime p) :
    g.UnitTime (g.flow U p t) :=
  ⟨ht.time hg hp.1, (ht.normSq_flow hg).trans hp.2⟩

lemma GeoOn.time (h : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hU : MapsTo (fun r => (γ r).base) I U) (hst : uIcc s t ⊆ I)
    (hs : g.Time (γ s)) : g.Time (γ t) := by
  rw [← h.flow_sub hg hU hst]
  exact (h.lives hU hst).time hg hs

lemma GeoOn.isCausal (h : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hU : MapsTo (fun r => (γ r).base) I U) (hst : uIcc s t ⊆ I)
    (hs : g.IsCausal (γ s)) : g.IsCausal (γ t) := by
  rw [← h.flow_sub hg hU hst]
  exact (h.lives hU hst).isCausal hg hs

lemma GeoOn.normSq (h : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hU : MapsTo (fun r => (γ r).base) I U) (hst : uIcc s t ⊆ I) :
    g.normSq (γ t) = g.normSq (γ s) := by
  rw [← h.flow_sub hg hU hst]
  exact (h.lives hU hst).normSq_flow hg

/-! ## Endpoints -/

omit [GeoAPI] in
private lemma exists_limit_smul {l : Filter ℝ} {f : ℝ → ℝ} {q : Tangent M}
    (hp : p.vec ≠ 0) (hbase : q.base = p.base)
    (h : Tendsto (fun t => f t • p) l (𝓝 q)) :
    ∃ b, Tendsto f l (𝓝 b) := by
  let e := M.chart p.base
  have hv : Tangent.coord M e p ≠ 0 := by
    intro hz
    have hz' : p = (0 : ℝ) • p := by
      apply (Tangent.chart M p.base).injOn (Tangent.mem_chart p) (Tangent.mem_chart ((0 : ℝ) • p))
      change vprod _ _ (e p.base, Tangent.coord M e p) =
        vprod _ _ (e p.base, Tangent.coord M e ((0 : ℝ) • p))
      rw [Tangent.coord_smul, zero_smul, hz]
    apply hp
    rw [hz', Tangent.smul_vec, zero_smul]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have he : q.base ∈ e.source := hbase.symm ▸ M.mem p.base
  have hvlim := ((Tangent.tendsto_iff _ he).mp h).2
  simp only [Function.comp_def, Tangent.coord_smul] at hvlim
  have hlim := (tendsto_pi_nhds.mp hvlim i).div_const (Tangent.coord M e p i)
  exact ⟨_, hlim.congr (fun _ => mul_div_cancel_right₀ _ hi)⟩

omit [GeoAPI] in
private lemma exists_tail {l : Filter ℝ}
    (hI : I.OrdConnected) (hne : I.Nonempty) (hl : l = upperEnd I ∨ l = lowerEnd I)
    {P : ℝ → Prop} (h : ∀ᶠ t in l, P t) :
    ∃ J ∈ l, J ⊆ I ∧ J.OrdConnected ∧ ∀ t ∈ J, P t := by
  rcases hl with rfl | rfl
  · obtain ⟨a, ha, hp⟩ := (eventually_upperEnd hne).mp h
    exact ⟨I ∩ Ici a, inter_mem (upperEnd_mem I) (upperEnd_ge ha), inter_subset_left,
      hI.inter ordConnected_Ici, fun t ht => hp t ht.1 ht.2⟩
  · obtain ⟨a, ha, hp⟩ := (eventually_lowerEnd hne).mp h
    exact ⟨I ∩ Iic a, inter_mem (lowerEnd_mem I) (lowerEnd_ge ha), inter_subset_left,
      hI.inter ordConnected_Iic, fun t ht => hp t ht.1 ht.2⟩

/-- An endpoint within the regular region implies finite parameter and extendibility through
that endpoint with nonzero velocity, provided the geodesic is nonstationary. -/
lemma GeoOn.endpoint
    (hγ : g.GeoOn γ I) (hg : g.Regular 2 U)
    (hU : MapsTo (fun t => (γ t).base) I U) (hI : I.OrdConnected)
    (hs : s ∈ I) (hv : (γ s).vec ≠ 0)
    (hx : x ∈ U) {l : Filter ℝ}
    (hl : l = upperEnd I ∨ l = lowerEnd I) (hlim : Tendsto (fun t => (γ t).base) l (𝓝 x)) :
    ∃ b, Tendsto id l (𝓝 b) ∧ g.Lives U (γ s) (b - s) ∧ g.pos U (γ s) (b - s) = x := by
  -- Work in a tail interval inside a normal neighborhood of the endpoint.
  obtain ⟨Ω, hN, hxΩ, hsub⟩ := hg.exists_normal hx univ_mem
  have hΩ : Ω ⊆ U := fun _ hy => (hsub hy).1
  have hne : I.Nonempty := ⟨s, hs⟩
  have : l.NeBot := by
    rcases hl with rfl | rfl
    · exact upperEnd_neBot hne
    · exact lowerEnd_neBot hne
  obtain ⟨J, hJ, hJI, hJc, hmap⟩ :=
    exists_tail hI hne hl (hlim.eventually (hN.isOpen.mem_nhds hxΩ))
  obtain ⟨a, ha⟩ := Filter.nonempty_of_mem hJ
  have haΩ : (γ a).base ∈ Ω := hmap _ ha
  -- Taking the log based at a fixed tail point recovers the time parameter times a
  -- fixed nonzero vector. As the log converges, the time difference tends to some d.
  have hlog : Tendsto (fun t => (t - a) • γ a) l (𝓝 (g.log Ω (γ a).base x)) := by
    refine ((hN.continuousAt_log haΩ hxΩ).tendsto.comp (tendsto_const_nhds.prodMk_nhds hlim)).congr' ?_
    filter_upwards [hJ] with t ht
    exact (hγ.mono hJI).log hN (fun _ hr => hmap _ hr) (hJc.uIcc_subset ha ht)
  have h_lives := hγ.lives hU (hI.uIcc_subset hs (hJI ha))
  have h_eq := hγ.flow_sub hg hU (hI.uIcc_subset hs (hJI ha))
  have hav : (γ a).vec ≠ 0 := by
    rw [← h_eq]
    exact h_lives.flow_vec_ne_zero hg hv
  obtain ⟨d, hd⟩ := exists_limit_smul hav (log_base ..) hlog
  have he : g.log Ω (γ a).base x = d • γ a :=
    tendsto_nhds_unique hlog (hd.smul tendsto_const_nhds)
  -- Flowing that tail point for duration d works in Ω since d • γ a is a log.
  have hl' := hN.lives_log haΩ hxΩ
  have hp := hN.exp_log haΩ hxΩ
  rw [he, hN.toRegular.lives_smul, mul_one] at hl'
  rw [he, hl'.exp_smul hN.toRegular, ← hl'.pos_mono hg hΩ] at hp
  have hlU := hl'.mono hΩ
  rw [← h_eq] at hp hlU
  refine ⟨d + a, (hd.add_const a).congr (fun t => sub_add_cancel t a), ?_⟩
  rw [show d + a - s = a - s + d by abel]
  rw [pos, h_lives.flow_add hg hlU]
  exact ⟨h_lives.add hg hlU, hp⟩

lemma Regular.endpoint (hg : g.Regular 2 U) (hv : p.vec ≠ 0)
    (hI : I.OrdConnected) (hne : I.Nonempty) (hs : I ⊆ g.life U p)
    {l : Filter ℝ} (hl : l = upperEnd I ∨ l = lowerEnd I)
    (hx : x ∈ U) (hlim : Tendsto (g.pos U p) l (𝓝 x)) :
    ∃ b, Tendsto id l (𝓝 b) ∧ g.Lives U p b ∧ g.pos U p b = x := by
  obtain ⟨t, ht⟩ := hne
  have ht' : g.Lives U p t := hs ht
  obtain ⟨b, hb, hlives, he⟩ :=
    ((hg.geoOn_flow p).mono hs).endpoint hg (mapsTo_pos.mono_left hs) hI ht
      (ht'.flow_vec_ne_zero hg hv) hx hl hlim
  have hb' : g.Lives U p b := by
    simpa only [add_sub_cancel] using ht'.add hg hlives
  refine ⟨b, hb, hb', ?_⟩
  rwa [pos, ← ht'.flow_sub hg hb']

lemma Regular.no_endpoint (hg : g.Regular 2 U) (hp : p.base ∈ U) (hv : p.vec ≠ 0)
    {l : Filter ℝ} (hl : l = upperEnd (g.life U p) ∨ l = lowerEnd (g.life U p))
    (hx : x ∈ U) : ¬Tendsto (g.pos U p) l (𝓝 x) := by
  intro hlim
  have hne : (g.life U p).Nonempty := ⟨_, hg.lives_zero hp⟩
  obtain ⟨b, hb, hb', _⟩ := hg.endpoint hv (g.life_ordConnected U p) hne Subset.rfl hl hx hlim
  obtain ⟨r, s, ⟨hr, hs⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((hg.isOpen_life p).mem_nhds hb')
  rcases hl with rfl | rfl
  · have := upperEnd_neBot hne
    obtain ⟨t, hbt, hts⟩ := exists_between hs
    exact hbt.not_ge (ge_of_tendsto hb (upperEnd_ge (hsub ⟨hr.trans hbt, hts⟩)))
  · have := lowerEnd_neBot hne
    obtain ⟨t, hrt, htb⟩ := exists_between hr
    exact htb.not_ge (le_of_tendsto hb (lowerEnd_ge (hsub ⟨hrt, htb.trans hs⟩)))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
