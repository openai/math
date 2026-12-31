module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Beat covectors (Cd4.3)

For a private beat testing a passage on a ray (momentum `p`), pick probe
momenta normalized by setting null pairing with the tested ray velocity
to 1. This file proves that differences of two normalized probe momenta
from any two open caps fill an open set. In particular they separate
homogeneous symbols in three variables.

Rather than choosing affine paraboloid coordinates, use the normalization
itself as a smooth map from open subsets of momentum space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Set Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

@[expose] public def skyRate (G : Mat 4 4) (p q : V 3) : ℝ :=
  wav G q ⬝ᵥ tang G p

@[expose] public def sky (G : Mat 4 4) (p q : V 3) : V 3 :=
  (skyRate G p q)⁻¹ • q

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Difference submersion via different normal directions. -/
private lemma diff_submersion {s : E → ℝ} {x y : E}
    (hx : ContDiffAt ℝ 1 s x) (hy : ContDiffAt ℝ 1 s y)
    (hx' : s x ≠ 0) (hy' : s y ≠ 0)
    (hk : ∃ v, fderiv ℝ s x v = 0 ∧ fderiv ℝ s y v ≠ 0) :
    let f := fun z => (s z)⁻¹ • z
    map (fun z => f z.1 - f z.2) (𝓝 (x, y)) = 𝓝 (f x - f y) := by
  intro f
  have hf (z) (hs : ContDiffAt ℝ 1 s z) (hn : s z ≠ 0) :
      HasStrictFDerivAt f (fderiv ℝ f z) z :=
    ((hs.inv hn).smul contDiffAt_id).hasStrictFDerivAt one_ne_zero
  refine (((hf _ hx hx').comp (f := Prod.fst) (x, y) hasStrictFDerivAt_fst).sub
    ((hf _ hy hy').comp (f := Prod.snd) (x, y) hasStrictFDerivAt_snd)).map_nhds_eq_of_surj ?_
  have pull (z v) (hs : ContDiffAt ℝ 1 s z) (hn : s z ≠ 0)
      (hv : fderiv ℝ s z v = 0) : fderiv ℝ f z (s z • v) = v := by
    have h := ((hs.differentiableAt one_ne_zero).hasFDerivAt.smul
      (hf _ hs hn).hasFDerivAt).congr_of_eventuallyEq (f₁ := id)
        ((hs.continuousAt.eventually_ne hn).mono fun _ hw => (smul_inv_smul₀ hw _).symm)
    have hh := DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v
    rw [map_smul]
    simpa [hv] using hh
  obtain ⟨v, hxv, hyv⟩ := hk
  apply LinearMap.range_eq_top.mpr
  intro w
  let u := (fderiv ℝ s y w / fderiv ℝ s y v) • v
  refine ⟨(s x • u, s y • (u - w)), ?_⟩
  change fderiv ℝ f x (s x • u) - fderiv ℝ f y (s y • (u - w)) = w
  rw [pull x u hx hx', pull y (u - w) hy hy', sub_sub_cancel]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hyv, sub_self]
  · rw [map_smul, hxv, smul_zero]

end

variable {G : Mat 4 4} {p q x y : V 3} {r : ℝ}

public lemma skyRate_smul (G : Mat 4 4) (p q : V 3) (hr : 0 ≤ r) :
    skyRate G p (r • q) = r * skyRate G p q := by
  have e : tx 0 (r • q) = r • tx 0 q := by rw [← tx_smul, mul_zero]
  unfold skyRate wav ham
  rw [e, minSpeed_smul_covector _ _ _ hr, ← mul_neg, tx_smul, smul_dotProduct, smul_eq_mul]

public lemma sky_smul (G : Mat 4 4) (p q : V 3) (hr : 0 < r) :
    sky G p (r • q) = sky G p q := by
  rw [sky, skyRate_smul _ _ _ hr.le, mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne', sky]

public lemma skyRate_sky (hq : 0 < skyRate G p q) :
    skyRate G p (sky G p q) = 1 := by
  rw [sky, skyRate_smul _ _ _ (inv_nonneg.mpr hq.le), inv_mul_cancel₀ hq.ne']

public lemma skyRate_ne (hq : 0 < skyRate G p q) : q ≠ 0 := by
  rintro rfl
  simpa [hq.ne'] using skyRate_smul G p 0 (r := 0) le_rfl

local notation "τ" => (Pi.single (0 : Fin 4) (1 : ℝ))

variable (g : Sliced G)
include g

private lemma rate_eq (hp : p ≠ 0) (q : V 3) :
    skyRate G p q = tx 0 q ⬝ᵥ minVel G τ (tx 0 p) - minSpeed G τ (tx 0 q) := by
  have d := g.speedData_tx 0 hp
  unfold skyRate wav ham tang Bichar.vel
  have e : tx 1 (sp (minVel G τ (tx 0 p))) = minVel G τ (tx 0 p) := by
    simpa only [d.minVel_zero] using tx_sp (minVel G τ (tx 0 p))
  rw [e, ← minCov_tx_zero, minCov, sub_dotProduct, smul_dotProduct,
    d.minVel_unit, smul_eq_mul, mul_one]

public lemma skyRate_nonneg (hp : p ≠ 0) (q : V 3) : 0 ≤ skyRate G p q := by
  rw [rate_eq g hp]
  have d := g.speedData_tx 0 hp
  exact sub_nonneg.mpr (g.speedMetric.minSpeed_le_unit _ d.minVel_causal d.minVel_unit)

public lemma skyRate_self (hp : p ≠ 0) : skyRate G p p = 0 := by
  rw [rate_eq g hp, (g.speedData_tx 0 hp).minVel_dot, sub_self]

private lemma lower_eq (hp : p ≠ 0) :
    ∃ r : ℝ, r < 0 ∧ p = r • sp (G *ᵥ minVel G τ (tx 0 p)) := by
  have d := g.speedData_tx 0 hp
  have e := congrArg (fun v => sp (G *ᵥ v)) d.minCov_raise
  refine ⟨_, d.minCov_neg, ?_⟩
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr g.det_ne),
    Matrix.one_mulVec, sp_minCov, sp_tx, Matrix.mulVec_smul, sp_smul] using e

public lemma of_skyRate_zero (hp : p ≠ 0) (hq : q ≠ 0) (he : skyRate G p q = 0) :
    ∃ r : ℝ, 0 < r ∧ q = r • p := by
  rw [rate_eq g hp, sub_eq_zero] at he
  have d := g.speedData_tx 0 hp
  have v := (g.speedData_tx 0 hq).eq_minVel d.minVel_causal d.minVel_unit he
  obtain ⟨a, ha, ea⟩ := lower_eq g hp
  obtain ⟨b, hb, eb⟩ := lower_eq g hq
  refine ⟨_, div_pos_of_neg_of_neg hb ha, ?_⟩
  rw [ea, v, smul_smul, div_mul_cancel₀ _ ha.ne]
  exact eb

public lemma skyRate_swap (hp : p ≠ 0) (h : 0 < skyRate G p q) :
    0 < skyRate G q p := by
  have hq := skyRate_ne h
  apply (skyRate_nonneg g hq p).lt_of_ne
  intro he
  obtain ⟨r, hr, rfl⟩ := of_skyRate_zero g hq hp he.symm
  have := skyRate_smul G (r • q) q hr.le
  rw [skyRate_self g hp] at this
  exact (mul_pos hr h).ne this

private lemma fderiv_rate (hp : p ≠ 0) (hq : q ≠ 0) (v) :
    fderiv ℝ (skyRate G p) q v = skyRate G p v - skyRate G q v := by
  let L : V 3 →L[ℝ] V 4 := (txCLE 3).toContinuousLinearMap.comp (.inr ℝ ℝ (V 3))
  let K : V 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((dotProductBilin ℝ ℝ).flip (minVel G τ (tx 0 p)))
  have eq : skyRate G p = K ∘ L - (minSpeed G τ ∘ L) := funext (rate_eq g hp)
  have d : SpeedData G τ (L q) := g.speedData_tx 0 hq
  rw [rate_eq g hp, rate_eq g hq]
  rw [eq, ((K.hasFDerivAt.comp q L.hasFDerivAt).sub
    (d.differentiableAt_minSpeed.hasFDerivAt.comp q L.hasFDerivAt)).fderiv, sub_sub_sub_cancel_right]
  exact congrArg (K (L v) - ·) (d.fderiv_minSpeed (L v))

omit g in
public lemma cd_skyRate {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Mat 4 4} {p q : E → V 3} {x : E}
    (hg : ContDiffAt ℝ k g x) (hp : ContDiffAt ℝ k p x) (hq : ContDiffAt ℝ k q x)
    (g₀ : Sliced (g x)) (p₀ : p x ≠ 0) (q₀ : q x ≠ 0) :
    ContDiffAt ℝ k (fun y => skyRate (g y) (p y) (q y)) x :=
  let q' := hg.minSpeed contDiffAt_const (contDiffAt_const.tx hq) (g₀.speedData_tx 0 q₀)
  let p' := hg.minVel contDiffAt_const (contDiffAt_const.tx hp) (g₀.speedData_tx 0 p₀)
  (q'.neg.tx hq).dotProduct (contDiffAt_const.tx p'.sp)

omit g in
public lemma cd_sky {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Mat 4 4} {p q : E → V 3} {x : E}
    (hg : ContDiffAt ℝ k g x) (hp : ContDiffAt ℝ k p x) (hq : ContDiffAt ℝ k q x)
    (g₀ : Sliced (g x)) (p₀ : p x ≠ 0) (hs : 0 < skyRate (g x) (p x) (q x)) :
    ContDiffAt ℝ k (fun y => sky (g y) (p y) (q y)) x :=
  ((cd_skyRate hg hp hq g₀ p₀ (skyRate_ne hs)).inv hs.ne').smul hq

/-!
Normals to the normalized surface `skyRate = 1` are never parallel at
different points. Each tests negatively against the passage momentum `p`
(by the strict speed gap); on the other hand the two normals test to
opposite signs against the difference `d` of those points. Thus even on
the span of `p,d` they are not proportional.
-/

private lemma fderiv_neg (hp : p ≠ 0) (hx : 0 < skyRate G p x) :
    fderiv ℝ (skyRate G p) x p < 0 := by
  rw [fderiv_rate g hp (skyRate_ne hx), skyRate_self g hp]
  exact sub_neg.mpr (skyRate_swap g hp hx)

private lemma fderiv_pos (hp : p ≠ 0)
    (hx : 0 < skyRate G p x) (hy : 0 < skyRate G p y)
    (hne : sky G p x ≠ sky G p y) :
    0 < fderiv ℝ (skyRate G p) x (sky G p x - sky G p y) := by
  have b : 0 < skyRate G x y := by
    apply (skyRate_nonneg g (skyRate_ne hx) y).lt_of_ne
    intro hz
    obtain ⟨r, hr, rfl⟩ := of_skyRate_zero g (skyRate_ne hx) (skyRate_ne hy) hz.symm
    exact hne (sky_smul _ _ _ hr).symm
  rw [map_sub, fderiv_rate g hp (skyRate_ne hx), fderiv_rate g hp (skyRate_ne hx),
    skyRate_sky hx, skyRate_sky hy, sky, skyRate_smul _ _ _ (inv_nonneg.mpr hx.le),
    skyRate_self g (skyRate_ne hx), mul_zero, sub_zero, sub_sub_cancel, sky,
    skyRate_smul _ _ _ (inv_nonneg.mpr hy.le)]
  exact mul_pos (inv_pos.mpr hy) b

/-- Two different normalized momenta have different tangent planes: differences
of normalized momenta near that pair fill a neighborhood in momentum space. -/
public theorem map_nhds_sky_diff (hp : p ≠ 0)
    (hx : 0 < skyRate G p x) (hy : 0 < skyRate G p y)
    (hne : sky G p x ≠ sky G p y) :
    map (fun z => sky G p z.1 - sky G p z.2) (𝓝 (x, y)) = 𝓝 (sky G p x - sky G p y) := by
  refine diff_submersion
    (cd_skyRate contDiffAt_const contDiffAt_const contDiffAt_id g hp (skyRate_ne hx))
    (cd_skyRate contDiffAt_const contDiffAt_const contDiffAt_id g hp (skyRate_ne hy))
    hx.ne' hy.ne' ?_
  let f := fderiv ℝ (skyRate G p) x
  let h := fderiv ℝ (skyRate G p) y
  let d := sky G p x - sky G p y
  have hd : h d < 0 := neg_pos.mp (by
    rw [← map_neg, show -d = sky G p y - sky G p x from neg_sub ..]
    exact fderiv_pos g hp hy hx hne.symm)
  refine ⟨f d • p - f p • d, ?_, ?_⟩
  · change f _ = 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  · change h _ ≠ 0
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact (sub_neg.mpr ((mul_neg_of_pos_of_neg (fderiv_pos g hp hx hy hne)
      (fderiv_neg g hp hy)).trans (mul_pos_of_neg_of_neg (fderiv_neg g hp hx) hd))).ne

variable {U V' : Set (V 3)}

omit g in
private lemma avoid_line (hp : p ≠ 0) (hU : (interior U).Nonempty) :
    ∃ x ∈ interior U, x ∉ Submodule.span ℝ {p} := by
  by_contra! hx
  have he := (Submodule.span ℝ {p}).eq_top_of_nonempty_interior'
    (hU.mono (interior_maximal (fun x => hx x) isOpen_interior))
  have hj := finrank_span_singleton (K := ℝ) hp
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at hj
  exact (by decide : (3 : ℕ) ≠ 1) hj

public lemma interior_skyRate_pos (hp : p ≠ 0) (hU : (interior U).Nonempty) :
    (interior {x | x ∈ U ∧ 0 < skyRate G p x}).Nonempty := by
  obtain ⟨x, hx, hxe⟩ := avoid_line hp hU
  have hx0 : x ≠ 0 := by rintro rfl; exact hxe (Submodule.zero_mem _)
  have hf : ContDiffAt ℝ 1 (skyRate G p) x :=
    cd_skyRate contDiffAt_const contDiffAt_const contDiffAt_id g hp hx0
  have hs : 0 < skyRate G p x := by
    apply (skyRate_nonneg g hp x).lt_of_ne
    intro hz
    obtain ⟨r, _, rfl⟩ := of_skyRate_zero g hp hx0 hz.symm
    exact hxe (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
  exact ⟨x, mem_interior_iff_mem_nhds.mpr <|
    inter_mem (mem_interior_iff_mem_nhds.mp hx) (hf.continuousAt.eventually (lt_mem_nhds hs))⟩

/-- Open-set testing lemma. Allow different patches. -/
public theorem interior_sky_diff (hp : p ≠ 0)
    (hU : (interior U).Nonempty) (hV : (interior V').Nonempty) :
    (interior {d | ∃ x ∈ U, ∃ y ∈ V', 0 < skyRate G p x ∧ 0 < skyRate G p y ∧
      sky G p x - sky G p y = d}).Nonempty := by
  obtain ⟨x, hx⟩ := interior_skyRate_pos g hp hU
  have hx' := (interior_subset hx).2
  have hs : sky G p x ≠ 0 := skyRate_ne ((skyRate_sky hx').symm ▸ zero_lt_one)
  obtain ⟨y, hy, hy'⟩ := avoid_line hs (interior_skyRate_pos g hp hV)
  have hy'' := (interior_subset hy).2
  have hne : sky G p x ≠ sky G p y := by
    intro he
    apply hy'
    exact Submodule.mem_span_singleton.mpr
      ⟨skyRate G p y, by rw [he, sky, smul_inv_smul₀ hy''.ne']⟩
  refine ⟨sky G p x - sky G p y, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← map_nhds_sky_diff g hp hx' hy'' hne, mem_map, nhds_prod_eq]
  refine mem_of_superset (prod_mem_prod (mem_interior_iff_mem_nhds.mp hx)
    (mem_interior_iff_mem_nhds.mp hy)) ?_
  rintro ⟨a, b⟩ ⟨⟨ha, ha'⟩, hb, hb'⟩
  exact ⟨a, ha, b, hb, ha', hb', rfl⟩

/-- Can avoid any affine hyperplane while choosing a normalized momentum. -/
public theorem interior_sky_avoid (hp : p ≠ 0) {L : V 3 →L[ℝ] ℝ} (hL : L ≠ 0)
    (b : ℝ) (hU : (interior U).Nonempty) :
    (interior {x | x ∈ U ∧ 0 < skyRate G p x ∧ L (sky G p x) ≠ b}).Nonempty := by
  let S := {x | x ∈ U ∧ 0 < skyRate G p x}
  have h : ∃ x ∈ interior S, L (sky G p x) ≠ b := by
    by_contra! h
    have hs : (interior (interior S)).Nonempty := by
      rw [interior_interior]
      exact interior_skyRate_pos g hp hU
    have hk := interior_sky_diff g hp hs hs
    apply hL
    have hk' : L.ker = ⊤ := by
      apply Submodule.eq_top_of_nonempty_interior'
      refine hk.mono (interior_mono ?_)
      rintro _ ⟨x, hx, y, hy, -, -, rfl⟩
      change L _ = 0
      rw [map_sub, h _ hx, h _ hy, sub_self]
    ext x
    have hx : x ∈ L.ker := hk'.symm ▸ Submodule.mem_top
    exact hx
  obtain ⟨x, hx, hne⟩ := h
  have hc : ContinuousAt (fun y => L (sky G p y)) x :=
    L.continuous.continuousAt.comp (cd_sky (k := 0) contDiffAt_const contDiffAt_const
      contDiffAt_id g hp (interior_subset hx).2).continuousAt
  refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hx, hc.eventually_ne hne] with y hy hy'
  exact ⟨hy.1, hy.2, hy'⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
