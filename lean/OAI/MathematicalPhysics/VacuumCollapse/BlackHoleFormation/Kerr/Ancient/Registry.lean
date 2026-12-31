module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ModelLinearCoeff
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanOps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From charges to classification

Undo the parameter drift to be able to apply the angular classification
result. There's an integration constant (stationary Kerr perturbation),
and we must choose it to zero out the charges. To do this, show the
map from stationary perturbations to charges is invertible; here
we use a key feature of the gauge anchor.

Moreover it's not automatic that our bounds survive undoing the
parameter drift. But by conservation of charges those bounds imply
boundedness of the integrated drift itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix
open Set Filter
open scoped ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

section
namespace Kerr.Ancient
open SmoothBranching
open SmoothBranching.CEFE Model

namespace Recenter
open SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily

variable {T b : ℝ}

lemma band_of (hi : b ≤ 2/3) {z : V 4} (hz : z ∈ dom T b) :
    x z ∈ band :=
  ⟨lt_trans (by norm_num) hz.2.1, lt_trans hz.2.2 (hi.trans_lt (by norm_num))⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply an operator field to a parameter curve. -/
def moving (L : V 4 → V 4 →L[ℝ] E) (q : ℝ → V 4) (z : V 4) := L z (q (z 0))

lemma cd_moving (hi : b ≤ 2/3)
    {L : V 4 → V 4 →L[ℝ] E} (hL : ∀ {z}, x z ∈ band → ContDiffAt ℝ ∞ L z)
    {q} (hq : ContDiffOn ℝ 20 q (Iio T)) :
    ContDiffOn ℝ 20 (moving L q) (dom T b) := by
  intro z hz
  have hL : ContDiffAt ℝ 20 L z := (hL (band_of hi hz)).of_le (by decide)
  have hq := (hq.contDiffAt (isOpen_Iio.mem_nhds hz.1)).comp z
    (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt
  exact (hL.clm_apply hq).contDiffWithinAt

lemma curl_moving (D : V 4 → Fin 4 → E →L[ℝ] E)
    {z : V 4} {a : V 4 → Frm E} (ha : DifferentiableAt ℝ a z)
    {L : V 4 → V 4 →L[ℝ] Frm E} (hL : DifferentiableAt ℝ L z)
    {q : ℝ → V 4} {v} (hq : HasDerivAt q v (z 0))
    (i j : Fin 4) :
    connCurl D i j (a + moving L q) z =
      connCurl D i j a z +
      (e4 i 0 • L z v j - e4 j 0 • L z v i) +
      connCurl D i j (fun y => L y (q (z 0))) z := by
  have hm : DifferentiableAt ℝ (moving L q) z :=
    hL.clm_apply (hq.differentiableAt.comp z (by fun_prop))
  have hf : DifferentiableAt ℝ (fun y => L y (q (z 0))) z :=
    hL.clm_apply (differentiableAt_const _)
  have hp (i : Fin 4) : pd i (moving L q) z =
      pd i (fun y => L y (q (z 0))) z + e4 i 0 • L z v := by
    have hd : DifferentiableAt ℝ (fun r : V 4 × V 4 => L r.2 r.1) (q (z 0), z) :=
      (hL.comp _ differentiableAt_snd).clm_apply differentiableAt_fst
    have := pd_with_parameter _ hd hq i
    rw [(L z).fderiv] at this
    exact this
  simp only [connCurl, connPd, pd_apply (ha.add hm), pd_apply ha, pd_apply hf,
    pd_add ha hm, hp]
  simp only [moving, Pi.add_apply, Pi.smul_apply, map_add]
  abel
end

section
variable [CartanAPI] [Solution]

lemma stationary (hi : b ≤ 2/3) (p : V 4) :
    Error T b (fun z => derA z p) (fun z => derW z p) 0 := by
  refine ⟨cd_moving hi contDiffAt_derA (q := fun _ => p) contDiffOn_const,
    cd_moving hi contDiffAt_derW (q := fun _ => p) contDiffOn_const,
    contDiffOn_const, fun z hz => (variation (band_of hi hz) p).1,
    fun z hz => (variation (band_of hi hz) p).2.1, ?_⟩
  intro z hz i j
  rw [(variation (band_of hi hz) p).2.2]
  simp

lemma undo (hi : b ≤ 2/3) {a w v} (e : Error T b a w v)
    {q : ℝ → V 4} (hq : ContDiffOn ℝ 20 q (Iio T))
    (hd : ∀ t < T, HasDerivAt q (v t) t) :
    Error T b (a + moving derA q) (w + moving derW q) 0 := by
  refine ⟨e.cd_a.add (cd_moving hi contDiffAt_derA hq),
    e.cd_w.add (cd_moving hi contDiffAt_derW hq), contDiffOn_const, ?_, ?_, ?_⟩
  · intro z hz i
    simp only [Pi.add_apply, moving]
    rw [(plin% (fun r : TAlg => r.act (I z))).map_add,
      e.stab z hz, (variation (band_of hi hz) _).1, add_zero]
  · intro z hz
    rw [Pi.add_apply, moving]
    exact (e.weyl z hz).add (variation (band_of hi hz) _).2.1
  · intro z hz i j
    have ha := (e.cd_a.contDiffAt (isOpen_dom.mem_nhds hz)).differentiableAt (by decide)
    have hL := (contDiffAt_derA (band_of hi hz)).differentiableAt (by simp)
    simp only [Pi.zero_apply, map_zero, smul_zero, sub_self, add_zero]
    rw [curl_moving _ ha hL (hd _ hz.1), e.curl z hz,
      (variation (band_of hi hz) (q (z 0))).2.2,
      Pi.add_apply, moving]
    rw [(plin% (fun w => insertJ (I z) (on₂ w ((Model.raw 0 z).A i).e
      ((Model.raw 0 z).A j).e))).map_add]
end

/-! ### Bounds -/

def Uniform {E : Type} [Norm E] (s : Set (V 4)) (f : V 4 → E) :=
  ∃ C : ℝ, ∀ z ∈ s, ‖f z‖ ≤ C

section
variable {E : Type} [NormedAddCommGroup E] {f g : V 4 → E}

lemma inner_of (hf : Uniform (dom T b) f) : InnerBound T b f := by
  obtain ⟨C, h⟩ := hf
  exact fun _ _ _ _ => ⟨C, fun z hz _ => h z hz⟩

lemma outer_of (hf : Uniform (dom T b) f) : OuterBound T b f := by
  obtain ⟨C, h⟩ := hf
  refine ⟨1, zero_lt_one, C, fun z hz hx => ?_⟩
  exact (h z hz).trans (le_mul_of_one_le_right
    ((norm_nonneg _).trans (h z hz))
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz.2.1 hx (by norm_num)))

lemma inner_add (hf : InnerBound T b f) (hg : InnerBound T b g) :
    InnerBound T b (f + g) := by
  intro l u hl hu
  obtain ⟨C, hC⟩ := hf l u hl hu
  obtain ⟨D, hD⟩ := hg l u hl hu
  exact ⟨C + D, fun z hz hx =>
    (norm_add_le _ _).trans (add_le_add (hC z hz hx) (hD z hz hx))⟩

lemma outer_add (hf : OuterBound T b f) (hg : OuterBound T b g) :
    OuterBound T b (f + g) := by
  obtain ⟨r, hr, C, hC⟩ := hf
  obtain ⟨s, hs, D, hD⟩ := hg
  refine ⟨min r s, lt_min hr hs, C + D, fun z hz hx => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (hC z hz (le_min_iff.mp hx).1) (hD z hz (le_min_iff.mp hx).2))

lemma uniform_moving [NormedSpace ℝ E] (hi : b ≤ 2/3)
    {q : ℝ → V 4} (hq : ∃ C : ℝ, ∀ t < T, ‖q t‖ ≤ C)
    {L : V 4 → V 4 →L[ℝ] E}
    (hL : ∀ {z}, x z ∈ band → ContDiffAt ℝ ∞ L z)
    (stat : ∀ {z w}, sp z = sp w → L z = L w) :
    Uniform (dom T b) (moving L q) := by
  let s : Set (V 3) := {y | (2 - rad y) ∈ Icc 0 b}
  have hs : IsCompact s :=
    (isCompact_rad_le 2).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_const.sub continuous_rad))
      (fun _ hy => sub_nonneg.mp hy.1)
  have ct : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id
  have hc : ContinuousOn (fun y => L (tx 0 y)) s := by
    intro y hy
    have hx : x (tx 0 y) ∈ band := by
      rw [x_tx]
      exact ⟨lt_of_lt_of_le (by norm_num) hy.1, (hy.2.trans hi).trans_lt (by norm_num)⟩
    exact ((hL hx).continuousAt.comp ct.continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hc
  obtain ⟨D, hD⟩ := hq
  refine ⟨C * D, fun z hz => ?_⟩
  have hb := hC (sp z) (Ioo_subset_Icc_self hz.2)
  rw [stat (sp_tx ..)] at hb
  exact ((L z).le_opNorm _).trans (mul_le_mul hb (hD _ hz.1)
    (norm_nonneg _) ((norm_nonneg _).trans hb))

lemma bounds (hi : b ≤ 2/3)
    {q : ℝ → V 4} (hq : ∃ C : ℝ, ∀ t < T, ‖q t‖ ≤ C) :
    InnerBound T b (moving derA q) ∧ OuterBound T b (moving derW q) :=
  ⟨inner_of (uniform_moving hi hq contDiffAt_derA derA_eq_of_sp_eq),
   outer_of (uniform_moving hi hq contDiffAt_derW derW_eq_of_sp_eq)⟩

end

/-! ### Charge isomorphism -/

open Gauge.Anchor in
/-- By the spatial jet recovery at the anchor point, Kerr perturbations
cannot be pure gauges. We use this to see that charges identify them. -/
lemma not_gauge [Gauge.Anchor.API] (lo : 1/2 < b) {h} (hh : Generator T b h) {p : V 4}
    (he : ∀ z ∈ dom T b, ∀ i, derA z p i = connPd K i h z) :
    p = 0 := by
  obtain ⟨t, ht⟩ := exists_lt T
  have hz : tx t y0 ∈ dom T b :=
    ⟨ht, by rw [x_y0]; exact ⟨by norm_num, lt_trans (by norm_num) lo⟩⟩
  have ct : ContDiffAt ℝ 2 (tx t) y0 := contDiffAt_const.tx contDiffAt_id
  have sp_eq (y : V 3) : sp (tx 0 y) = sp (tx t y) := by simp
  have cd := hh.cd.contDiffAt (isOpen_dom.mem_nhds hz)
  have near := ct.continuousAt (isOpen_dom.mem_nhds hz)
  have hm : Mode 0 (-p) (fun y => h (tx t y)) := by
    refine ⟨contDiffAt_const, cd.comp y0 ct, ?_, ?_⟩
    · filter_upwards [near] with y hy
      rw [I_eq_of_sp_eq (sp_eq y)]
      exact hh.stab _ hy
    · filter_upwards [near] with y hy
      have hd := (hh.cd.contDiffAt (isOpen_dom.mem_nhds hy)).differentiableAt (by decide)
      intro i
      rw [pd_tx_right hd, K_eq_of_sp_eq (sp_eq y), derA_eq_of_sp_eq (sp_eq y),
        ← connPd, ← he _ hy, map_neg, Pi.neg_apply, add_neg_cancel]
      rfl
  obtain ⟨_, -, e⟩ := Gauge.Anchor.API.recover hm
  rw [map_zero] at e
  exact neg_eq_zero.mp (congrArg Prod.fst e.symm)

abbrev Observation := (V 4 → Frm TAlg) →ₗ[ℝ] (ℝ → V 4)

lemma charge_iso [CartanAPI] [Solution] [Gauge.Anchor.API] {obs : Observation}
    (lo : 1/2 < b) (hi : b ≤ 2/3) (ch : Charges T b obs) :
    ∃ e : V 4 ≃L[ℝ] V 4,
      ∀ p, ∀ t < T, obs (fun z => derA z p) t = e p := by
  obtain ⟨s, hs⟩ := exists_lt T
  let L : V 4 →ₗ[ℝ] V 4 :=
    LinearMap.proj s ∘ₗ obs ∘ₗ LinearMap.pi (fun z => (derA z).toLinearMap)
  have app (p) (t) (ht : t < T) : obs (fun z => derA z p) t = L p :=
    ch.const _ _ (stationary hi p) t ht s hs
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro p hp
    obtain ⟨ha, hw⟩ := bounds hi (q := fun _ => p) (T := T) ⟨‖p‖, fun _ _ => le_rfl⟩
    obtain ⟨_, hh, he⟩ := ch.pure _ _ (stationary hi p) ha hw
      (fun t ht => (app p t ht).trans hp)
    exact not_gauge lo hh he
  exact ⟨(LinearEquiv.ofBijective L ⟨inj, L.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv,
    app⟩

lemma integrate {s : ℝ} (hs : s < T) (p : V 4)
    {v : ℝ → V 4} (hv : ContDiffOn ℝ 20 v (Iio T)) :
    ∃ q, ContDiffOn ℝ 20 q (Iio T) ∧ q s = p ∧ ∀ t < T, HasDerivAt q (v t) t := by
  let q t := p + ∫ u in s..t, v u
  have c := hv.continuousOn
  have hd (t) (ht : t < T) : HasDerivAt q (v t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      (c.mono (ordConnected_Iio.uIcc_subset hs ht)).intervalIntegrable
      (c.stronglyMeasurableAtFilter isOpen_Iio _ ht)
      (c.continuousAt (isOpen_Iio.mem_nhds ht))).const_add _
  refine ⟨q, ?_, by simp [q], hd⟩
  change ContDiffOn ℝ (19 + 1) q (Iio T)
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio).mpr
    ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,
      fun e => (by cases e),
      (hv.of_le (by decide)).congr (fun t ht => (hd t ht).deriv)⟩

lemma obs_congr {obs : Observation} (ch : Charges T b obs) {t : ℝ} (ht : t < T)
    {a a' : V 4 → Frm TAlg}
    (ca : ContinuousOn a (dom T b)) (ca' : ContinuousOn a' (dom T b))
    (e : ∀ z ∈ dom T b, z 0 = t → a z = a' z) :
    obs a t = obs a' t := by
  obtain ⟨C, hC⟩ := ch.bound
  have h := hC _ (ca.sub ca') t ht 0 le_rfl
  rw [map_sub, Pi.sub_apply, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  exact h (fun z hz hzt _ => by simp [e z hz hzt])

/-- Choose the integration constant killing the charges.
Conservation of the charges then ensures the integrated drift
is itself bounded. -/
lemma choose_primitive [CartanAPI] [Solution] [Gauge.Anchor.API] {obs : Observation}
    (lo : 1/2 < b) (hi : b ≤ 2/3) (ch : Charges T b obs)
    {a w v} (e : Error T b a w v) (inner : InnerBound T b a) :
    ∃ q, ContDiffOn ℝ 20 q (Iio T) ∧ (∀ t < T, HasDerivAt q (v t) t) ∧
      (∀ t < T, obs (a + moving derA q) t = 0) ∧
      ∃ C : ℝ, ∀ t < T, ‖q t‖ ≤ C := by
  obtain ⟨L, hL⟩ := charge_iso lo hi ch
  obtain ⟨s, hs⟩ := exists_lt T
  obtain ⟨q, hq, hs₀, hd⟩ := integrate hs (L.symm (-obs a s)) e.cd_v
  have move (t) (ht : t < T) :
      obs (a + moving derA q) t = obs a t + L (q t) := by
    rw [map_add, Pi.add_apply, ← hL _ t ht]
    exact congrArg (obs a t + ·) (obs_congr ch ht
      (cd_moving hi contDiffAt_derA hq).continuousOn
      (stationary hi (q t)).cd_a.continuousOn
      (fun z _ hzt => by rw [moving, hzt]))
  have van (t) (ht : t < T) : obs (a + moving derA q) t = 0 := by
    rw [ch.const _ _ (undo hi e hq hd) t ht s hs, move s hs, hs₀,
      L.apply_symm_apply, add_neg_cancel]
  refine ⟨q, hq, hd, van, ?_⟩
  obtain ⟨C, hC⟩ := ch.bound
  obtain ⟨M, hM⟩ := inner (1/4) (1/4) (by norm_num) (lt_trans (by norm_num) lo)
  refine ⟨‖L.symm.toContinuousLinearMap‖ * (C * max 0 M), fun t ht => ?_⟩
  have neg : obs a t = -L (q t) :=
    eq_neg_of_add_eq_zero_left ((move t ht).symm.trans (van t ht))
  have hb := hC a e.cd_a.continuousOn t ht (max 0 M) (le_max_left ..) (fun z hz _ hx =>
    (hM z hz ⟨hx.ge, hx.le⟩).trans (le_max_right ..))
  rw [neg, norm_neg] at hb
  rw [← L.symm_apply_apply (q t)]
  exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

lemma insert_zero {P : Mat 4 4} (hp : P.det ≠ 0)
    {u : Tcr} (hu : u.Ω ≠ 0) {w : Two LorAlg}
    (h : ∀ i j, insertJ u (on₂ w (P.col i) (P.col j)) = 0) :
    w = 0 := by
  have h₀ : pull₂ P w = 0 := by
    refine Two.ext fun i j => ?_
    rw [← on₂_col, (plin% (fun w : Two LorAlg => w.get i j)).map_zero]
    have hx : u.Ω • on₂ w (P.col i) (P.col j) = 0 := congrArg TAlg.γ (h i j)
    exact (smul_eq_zero.mp hx).resolve_left hu
  rw [← pull₂_one w, ← Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hp),
    pull₂_mul, h₀]
  exact (plin% (pull₂ P⁻¹ : Two LorAlg → Two LorAlg)).map_zero

end Recenter

open Recenter

/-- Classification of ancient perturbations. -/
public theorem classify [CartanAPI] [Solution] [Gauge.Anchor.API] :
    Classify where
  classify {T b a w v} lo hi e inner outer := by
    obtain ⟨obs, ch⟩ := Bridge.exists_charges T b lo hi
    obtain ⟨q, hq, hd, van, hb⟩ := choose_primitive lo hi ch e inner
    obtain ⟨ha, hw⟩ := bounds hi hb
    obtain ⟨h, hh, he⟩ := ch.pure _ _ (undo hi e hq hd)
      (inner_add inner ha) (outer_add outer hw) van
    refine ⟨-q, fun t ht => (hd t ht).neg, h, hh, ?_⟩
    intro z hz i
    rw [← he z hz]
    simp [moving]
  zero {T b a w v} hi e ha hv := by
    intro z hz
    have d (i j : Fin 4) : connPd K i (fun y => a y j) z = 0 := by
      have ev : (fun y => a y j) =ᶠ[𝓝 z] fun _ => (0 : TAlg) := by
        filter_upwards [isOpen_dom.mem_nhds hz] with y hy
        rw [ha y hy]; rfl
      rw [connPd, pd, ev.fderiv_eq, ha z hz]
      simp
    have hx : (I z).Ω ≠ 0 := by rw [I_Ω]; exact hz.2.1.ne'
    apply insert_zero (det_raw small_zero (band_of hi hz)) hx
    intro i j
    have col (r : Raw) (i : Fin 4) : r.cof.col i = (r.A i).e := rfl
    rw [col, col, ← e.curl z hz, connCurl, d, d, hv _ hz.1]
    simp

end Kerr.Ancient
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Ancient.classify
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
