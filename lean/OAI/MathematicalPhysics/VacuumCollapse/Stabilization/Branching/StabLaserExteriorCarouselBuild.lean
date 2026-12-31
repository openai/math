module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Table
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Halo
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeRegularity
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Capsule
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserRayCone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Exterior testing geometry and interpolation

The main geometric step is the cone on the sector band at tiny angular radius,
using zoom coordinates. This gives a jet interpolation principle for joint
families with improved value bounds. To cover the exterior we add two regular
regimes: in the lower sector near the singular ray and in the whole exterior
away from the ray.

This file also constructs the chip cutoff and verifies the fixed geometry of
the campaign board.
-/

set_option autoImplicit false

noncomputable section
open scoped SmoothBranching.Ultra.Grow

section
namespace Wedge.Strips
open SmoothBranching SmoothBranching.Wedge

open SmoothBranching.Ultra Filter Set Metric
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

attribute [local irreducible] AllJetAt

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {β : Budget}

lemma cone_prod {W : Hy P → Prop} {Z : Hy E → Prop} {x : Hy P} {y : Hy E}
    (h : InterpCone β W x 1) (g : InterpCone β Z y 1) :
    InterpCone β (fun p => W p.1 ∧ Z p.2) (x, y) 1 where
  mem := ⟨h.mem, g.mem⟩
  sub r hr hp := by
    obtain ⟨u, hu, hu'⟩ := h.sub r hr hp
    obtain ⟨v, hv, hv'⟩ := g.sub r hr hp
    refine ⟨(u, v), hu.max hv, fun p hp => ⟨hu' _ ?_, hv' _ ?_⟩⟩
    · exact hp.mono fun H => Or.elim H
        (fun h => by rw [mem_ball, Prod.dist_eq, max_lt_iff] at h; exact Or.inl h.1)
        (fun h => Or.inr (Prod.segment_subset _ _ h).1)
    · exact hp.mono fun H => Or.elim H
        (fun h => by rw [mem_ball, Prod.dist_eq, max_lt_iff] at h; exact Or.inl h.2)
        (fun h => Or.inr (Prod.segment_subset _ _ h).2)

/-! ## Cones between graphs -/

omit [NormedSpace ℝ E] in
lemma halo_zero {y : Hy E} (hy : ‖y‖ ≺[β] 1) : Near (𝓝 0) y := by
  apply near_nhds_iff.mpr
  simp only [dist_zero_right]
  exact fun b => hy (β.of_bound b)

local notation "T" y:max => sp (sp y)
local notation "v" y:max => sp y 0

lemma direction (β : Budget) (x : Hy (V 4)) (C : ℝ) {s : ℝ} (hs : s ≠ 0) :
    InterpCone β (fun y => Near (𝓝 0) (y-x) ∧ Ev (C * ‖T (y-x)‖ ≤ s * v (y-x))) x 1 := by
  let e : V 4 := tx 0 (tx s 0)
  have h : ∀ᶠ w in 𝓝 e, C * ‖T w‖ < s * v w := by
    refine (isOpen_lt (continuous_const.mul (continuous_sp.comp continuous_sp).norm)
      (continuous_const.mul ((continuous_apply _).comp continuous_sp))).mem_nhds ?_
    change C * ‖T e‖ < s * v e
    simpa [e] using mul_self_pos.mpr hs
  obtain ⟨ε, hp, h⟩ := Metric.eventually_nhds_iff.mp h
  have g : InterpCone β (fun y => Ev (C * ‖T (y-x)‖ ≤ s * v (y-x))) x 1 := by
    refine InterpCone.of_inward (S := {y | C * ‖T (y-x)‖ ≤ s * v (y-x)})
      ?_ hp («v» := e) (by ugrow []) ?_
    · exact .of_forall (by simp)
    · refine .of_forall (fun w hw t ht => ?_)
      rw [mem_ofPred, add_sub_cancel_left, sp_smul, sp_smul, norm_smul,
        Real.norm_of_nonneg ht.1.le, Pi.smul_apply, smul_eq_mul,
        mul_left_comm C, mul_left_comm s]
      exact mul_le_mul_of_nonneg_left (h (by rwa [dist_eq_norm_sub])).le ht.1.le
  exact g.mono_halo fun _ hy hm => ⟨halo_zero hy, hm⟩

lemma graph {a : Hy ℝ} {f : Hy (V 2 → ℝ × ℝ)} (C : ℝ)
    (ha : Ev ((f 0).1 ≤ a ∧ a < (f 0).2))
    (h : ∀ y : Hy (V 4), Near (𝓝 0) y →
      Ev ((f (T y)).1 ≤ v y ∧ v y < (f (T y)).2 ∧
        dist (f (T y)) (f 0) ≤ C * ‖T y‖)) :
    InterpCone β (fun y => Near (𝓝 0) y ∧
      Ev ((f (T y)).1 ≤ a + v y ∧ a + v y < (f (T y)).2)) 0 1 := by
  by_cases hs : Ev (0 ≤ a)
  · refine (direction β 0 C (s := -1) (by norm_num)).mono ?_
    intro y hy
    simp only [sub_zero, neg_one_mul] at hy
    refine ⟨hy.1, ?_⟩
    filter_upwards [ha, h y hy.1, hs, hy.2] with i ha hh hs hy
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hh
    exact ⟨hh.1.trans (le_add_of_nonneg_left hs), by
      linarith only [ha.2, (abs_le.mp hh.2.2.2).1, hy]⟩
  · refine (direction β 0 C one_ne_zero).mono ?_
    intro y hy
    simp only [sub_zero, one_mul] at hy
    refine ⟨hy.1, ?_⟩
    filter_upwards [ha, h y hy.1, ev_not.mpr hs, hy.2] with i ha hh hs hy
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hh
    exact ⟨by linarith only [ha.1, (abs_le.mp hh.2.2.1).2, hy], by linarith only [hh.2.1, hs]⟩

lemma graph_cd {g : P × V 2 → ℝ × ℝ} {z : Hy P} {b : Hy (V 2)}
    {z₀ : P} {b₀ : V 2} {a : Hy ℝ}
    (hz : Near (𝓝 z₀) z) (hb : Near (𝓝 b₀) b)
    (hg : ContDiffAt ℝ 1 g (z₀, b₀))
    (hl : (g (z₀, b₀)).1 < 0) (hu : 0 < (g (z₀, b₀)).2)
    (ha : Ev ((g (z, b)).1 ≤ a ∧ a < (g (z, b)).2)) :
    InterpCone β (fun y => Near (𝓝 0) y ∧
      Ev ((g (z, b + T y)).1 ≤ a + v y ∧ a + v y < (g (z, b + T y)).2)) 0 1 := by
  obtain ⟨C, S, hS, hC⟩ := hg.exists_lipschitzOnWith
  refine graph (f := fun u => g (z, b + u)) C (by simpa using ha) ?_
  intro y hy
  have h₀ := hz.tendsto.prodMk_nhds hb.tendsto
  have ht : Near (𝓝 0) (T y) := by
    simpa using hy.map ((continuous_sp.comp continuous_sp).tendsto _)
  have h' : Near (𝓝 (z₀, b₀)) (z, b + T y) :=
    hz.tendsto.prodMk_nhds (by simpa using hb.tendsto.add ht.tendsto)
  have hv : Near (𝓝 0) (v y) := by
    simpa using hy.map (((continuous_apply 0).comp continuous_sp).tendsto _)
  have he := (h'.map hg.continuousAt).tendsto
  filter_upwards [he.fst_nhds.eventually_lt hv.tendsto hl, hv.tendsto.eventually_lt he.snd_nhds hu,
    h₀.eventually hS, h'.tendsto.eventually hS] with i hl hu h₀ h'
  rw [add_zero]
  exact ⟨hl.le, hu, by simpa [Prod.dist_eq] using hC.dist_le_mul _ h' _ h₀⟩

/-! ## Cone on the band

Normalize by angular radius `d` at the base point: the two faces in zoom
coordinates are then ordinary smooth graphs in a uniform family, with
`d ^ δ` treated as a parameter. Their limiting heights at zero angular
displacement are the standard `lo` and `hi`, strictly separated.
-/

def d (S : Sector) (x : V 4) := S.ρ (sp x)

/-- Normalized angular coordinate (on unit circle). -/
def ang (S : Sector) (x : V 4) : V 2 :=
  sp (S.r.scale (d S x)⁻¹) * T x

abbrev Params := Frame.Rates × (ℝ × ℝ) × ℝ × ℝ

def params (S : Sector) (c : ℝ) : Params := (S.r, (S.lo, S.hi), c, S.δ)

def walls (p : Params × V 2) : ℝ × ℝ :=
  let r := p.1.1.rho p.2
  (r * p.1.2.1.1, r * (p.1.2.1.2 - p.1.2.2.1 * r ^ p.1.2.2.2))

section

variable {S : Sector} {x : V 4} (hs : S.Valid)
include hs

lemma walls_cd {b : V 2} (hb : S.r.rho b = 1) :
    ContDiffAt ℝ 1 walls (params S 0, b) := by
  have hn := hs.weights.rho_pos_iff.mp (show 0 < S.r.rho b by rw [hb]; exact zero_lt_one)
  have hc : ContDiffAt ℝ 1 (fun p : Params × V 2 => p.1.1.rho p.2) (params S 0, b) :=
    ((hs.weights.contDiffAt_rho hn).of_le (show 1 ≤ ∞ by decide)).comp (params S 0, b)
      (f := fun p => (p.1.1, p.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have cf := contDiffAt_fst (𝕜 := ℝ) (n := 1) (p := (params S 0, b))
  exact (hc.mul cf.snd.fst.fst).prodMk (hc.mul (cf.snd.fst.snd.sub
    (cf.snd.snd.fst.mul (hc.rpow cf.snd.snd.snd (hs.weights.rho_pos hn).ne'))))

lemma ang_one (hx : x ∈ S.band) : S.r.rho (ang S x) = 1 := by
  rw [ang, d, hs.weights.rho_scale (inv_pos.mpr (hs.ρ_pos hx))]
  exact inv_mul_cancel₀ (hs.ρ_pos hx).ne'

lemma d_zoom (hx : x ∈ S.band) (y : V 4) :
    d S (S.zoom x y) = d S x * S.r.rho (ang S x + T y) := by
  have hd : 0 < d S x := hs.ρ_pos hx
  have he : sp (S.r.scale (d S x)) * ang S x = T x := congrArg
    (fun z : V 4 => T z) (S.r.scaleL_scaleL_inv hd x)
  rw [← hs.weights.rho_scale hd, mul_add, he]
  rfl

lemma band_iff (ht : S.time = univ) (hx : x ∈ S.band) {y : V 4}
    (hr : d S (S.zoom x y) < S.R) :
    let e := walls (params S (d S x ^ S.δ), ang S x + T y)
    let u := v x / d S x + v y
    S.zoom x y ∈ S.band ↔ e.1 ≤ u ∧ u < e.2 := by
  let z := S.zoom x y
  have hm : z ∈ S.band ↔ d S z * S.lo ≤ v z ∧ v z < d S z * (S.hi - d S z ^ S.δ) :=
    ⟨fun h => ⟨Sector.lo_le h, h.1.2.2.2⟩, fun h => Sector.mem_band
      ⟨by simp [ht], hr, (hs.bot_lt hr.le).trans_le h.1, h.2⟩ h.1⟩
  intro e u
  have hd : 0 < d S x := hs.ρ_pos hx
  have he : v z = d S x * u := by
    change v x + S.r.scale (d S x) 0 * v y = _
    unfold u
    rw [Frame.Rates.scale_zero, mul_add, mul_div_cancel₀ _ hd.ne']
  rw [hm, he, d_zoom hs hx y, Real.mul_rpow hd.le (hs.weights.rho_nonneg _),
    mul_assoc, mul_le_mul_iff_right₀ hd, mul_assoc, mul_lt_mul_iff_right₀ hd]
  rfl

end

variable {S : Hy Sector} {x y : Hy (V 4)}

/-- Admissible local slide to another zoom. -/
structure Slip (S : Hy Sector) (x y : Hy (V 4)) : Prop where
  tiny : Near (𝓝 0) y
  band : Ev (S.zoom x y ∈ S.band)
  ratio : Near (𝓝 1) (d S (S.zoom x y) / d S x)

lemma slip_cone (hs : WValid S) (ht : Ev (S.time = univ))
    (hx : Ev (x ∈ S.band)) (h : d S x ≺ 1) :
    InterpCone β (Slip S x) 0 1 := by
  obtain ⟨S₀, H⟩ := hs.exists_ref
  have hw := H.valid.weights
  obtain ⟨b, hb⟩ := exists_near_of_norm_le (show Ev (‖ang S x‖ ≤ 1) from by
    filter_upwards [hs.valid, hx] with i hs hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    simpa only [ang_one hs hx, Real.one_rpow, Real.norm_eq_abs] using hs.weights.abs_le (ang S x) j)
  have hb1 : S₀.r.rho b = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((hw.continuousAt_rho b).tendsto.comp (H.r.tendsto.prodMk_nhds hb.tendsto)) tendsto_const_nhds
    ((hs.valid.and hx).mono fun e => ang_one e.1 e.2)
  have hd := (near_zero_iff.mpr h).tendsto
  have hc := hd.rpow H.δ.tendsto (.inr H.valid.δ.1)
  rw [Real.zero_rpow H.valid.δ.1.ne'] at hc
  have hp : Near (𝓝 (params S₀ 0)) (params S (d S x ^ S.δ)) :=
    H.r.tendsto.prodMk_nhds ((H.lo.tendsto.prodMk_nhds H.hi.tendsto).prodMk_nhds
      (hc.prodMk_nhds H.δ.tendsto))
  refine (graph_cd (a := v x / d S x) hp hb (walls_cd H.valid hb1)
    (by simpa [walls, params, hb1] using H.valid.lo_neg)
    (by simpa [walls, params, hb1] using H.valid.hi_pos) ?_).mono ?_
  · filter_upwards [hs.valid, ht, hx] with i hs ht hx
    have hr : d S (S.zoom x 0) < S.R := by rw [Sector.zoom_zero]; exact hx.1.2.1
    simpa using (band_iff hs ht hx hr).mp (by simpa)
  rintro y ⟨hy, hm⟩
  have ha : Near (𝓝 b) (ang S x + T y) := by
    have ht : Near (𝓝 0) (T y) := by
      simpa using hy.map ((continuous_sp.comp continuous_sp).tendsto _)
    simpa using! hb.tendsto.add ht.tendsto
  have hr := (hw.continuousAt_rho b).tendsto.comp (H.r.tendsto.prodMk_nhds ha.tendsto)
  change Near (𝓝 (S₀.r.rho b)) (S.r.rho (ang S x + T y)) at hr
  rw [hb1] at hr
  refine ⟨hy, ?_, hr.congr ?_⟩
  · have h' := hd.mul hr.tendsto
    rw [mul_one] at h'
    filter_upwards [h'.eventually_lt H.R.tendsto H.valid.R_pos, hs.valid, ht, hx, hm]
      with i hr hs ht hx hm
    exact (band_iff hs ht hx (by rwa [d_zoom hs hx])).mpr hm
  · filter_upwards [hs.valid, hx] with i hs hx
    rw [d_zoom hs hx, mul_div_cancel_left₀ _ (show d S x ≠ 0 from (hs.ρ_pos hx).ne')]

/-! ## Cone in lower sector, in ordinary coordinates

For a fixed sector the lower barrier is `C¹` even on the axis.
-/

lemma lower_cone {S : Sector} (hs : S.Valid) (ht : S.time = univ)
    (hx : Ev (x ∈ S.lower)) (h : Near (𝓝 0) (sp x)) :
    InterpCone β (fun y => Near (𝓝 0) (y-x) ∧ Ev (y ∈ S.lower)) x 1 := by
  obtain ⟨C, G, hG, hc⟩ := ((hs.weights.contDiff_rho.mul
    (contDiff_const (c := S.lo))).contDiffAt (x := 0)).exists_lipschitzOnWith
  refine (direction β x C (s := -1) (by norm_num)).mono ?_
  rintro y ⟨hy, hw⟩
  refine ⟨hy, ?_⟩
  have he : Near (𝓝 0) (sp y) := by
    simpa only [sp_sub, sub_add_cancel, sp_zero, add_zero] using!
      (hy.map (continuous_sp.tendsto _)).tendsto.add h.tendsto
  have hx' : Near (𝓝 0) (T x) := by simpa using h.map (continuous_sp.tendsto _)
  have hy' : Near (𝓝 0) (T y) := by simpa using he.map (continuous_sp.tendsto _)
  have hr : S.ρ 0 < S.R := by
    rw [Sector.ρ, sp_zero, Frame.Rates.rho_zero]; exact hs.R_pos
  filter_upwards [hx, hw, he.ev ((hs.continuous_ρ.tendsto _).eventually (gt_mem_nhds hr)),
    he.ev (((continuous_apply 0).tendsto _).eventually (lt_mem_nhds hs.bot_neg)),
    hx'.tendsto.eventually hG, hy'.tendsto.eventually hG] with i hx hw hr hb hx' hy'
  refine ⟨by simp [ht], hr, hb, ?_⟩
  have hd : |S.ρ (sp y) * S.lo - S.ρ (sp x) * S.lo| ≤ -1 * (v y - v x) := by
    exact (hc.dist_le_mul _ hy' _ hx').trans (by rw [dist_eq_norm_sub]; exact hw)
  linarith only [(abs_le.mp hd).1, hx.2.2.2]

/-! ## Sliding among zooms -/

lemma power {x y b : Hy ℝ} (hx : Ev (0 < x)) (hy : Ev (0 < y))
    (h : x ≲[β] y) (g : y ≲[β] x) (hb : b ≲ 1) :
    x ^ b ≲[β] y ^ b := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hb
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 : (x/y)^n + (y/x)^n ≲[β] 1 := by
    have hx : x/y ≲[β] 1 := by ugrow [h]
    have hy : y/x ≲[β] 1 := by ugrow [g]
    simpa only [one_pow] using (hx.pow n).add (hy.pow n)
  have h2 : (x/y)^b ≲[β] 1 := by
    refine Budget.Bound.trans (.of_abs_le ?_) h1
    filter_upwards [hx, hy, hC] with i hx hy hb
    rw [abs_of_pos (Real.rpow_pos_of_pos (div_pos hx hy) _)]
    apply le_trans _ (le_abs_self _)
    rcases le_total 1 (x/y) with hi | hi
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hi ((le_abs_self b).trans (hb.trans hn.le))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [← inv_div x y, ← Real.rpow_natCast, Real.inv_rpow (div_nonneg hx.le hy.le),
        ← Real.rpow_neg (div_nonneg hx.le hy.le)]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos hx hy) hi (abs_le.mp (hb.trans hn.le)).1
  refine Budget.Bound.trans (.of_ev_eq ?_) (h2.mul_left (.rfl (x := y^b)))
  filter_upwards [hx, hy] with i hx hy
  rw [Real.div_rpow hx.le hy.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne']

lemma d_pos (hs : WValid S) (hx : Ev (x ∈ S.band)) : Ev (0 < d S x) :=
  (hs.valid.and hx).mono fun h => h.1.ρ_pos h.2

variable {A : Hy (ℝ → ℝ)} {b : Hy ℝ}

namespace Slip

variable (hy : Slip S x y) (hs : WValid S) (hx : Ev (x ∈ S.band))
include hy hs hx

lemma comparable : d S (S.zoom x y) ≐ d S x := by
  have hd : (d S (S.zoom x y) / d S x) ≐ 1 := by
    refine ⟨.of_big (hy.ratio.tendsto.isBigO_one _), ?_⟩
    by_contra h
    exact one_ne_zero (tendsto_nhds_unique hy.ratio.tendsto (near_zero_iff.mpr h).tendsto)
  ugrow [hd, d_pos hs hx]

lemma price (ha : Steady A) (hb : b ≲ 1) :
    A (S.zoom x y 0) * d S (S.zoom x y)^b ≲[β] A (x 0) * d S x ^ b := by
  have hc := hy.comparable hs hx
  refine .mul (β.of_bound (ha.ratio _ _ ?_))
    (power (d_pos hs hy.band) (d_pos hs hx) (β.of_bound hc.1) (β.of_bound hc.2) hb)
  simp only [Sector.zoom, Pi.add_apply, Pi.mul_apply, Frame.Rates.scale4_zero, one_mul,
    add_sub_cancel_left]
  exact .of_big ((hy.tiny.map ((continuous_apply 0).tendsto _)).tendsto.isBigO_one _)

lemma change : ∃ L : Hy (V 4 →L[ℝ] V 4), ‖L‖ ≲ 1 ∧
    Ev (∀ z, S.zoom (S.zoom x y) (L (z-y)) = S.zoom x z) := by
  refine ⟨S.r.scaleL (d S x / d S (S.zoom x y)), ?_, ?_⟩
  · have hd : d S x / d S (S.zoom x y) ≲ 1 := by ugrow [hy.comparable hs hx]
    refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (hd.add .rfl)
    filter_upwards [hs.valid, d_pos hs hx, d_pos hs hy.band] with i hs h1 h2
    exact (hs.weights.norm_scaleL (div_pos h1 h2)).trans (max_le
      (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left (div_pos h1 h2).le))
  · filter_upwards [d_pos hs hx, d_pos hs hy.band] with i h1 h2 z
    unfold d at *
    rw [Sector.zoom_def, ← ContinuousLinearMap.comp_apply,
      ← S.r.scaleL_mul h2.le (div_pos h1 h2).le, mul_div_cancel₀ _ h2.ne',
      map_sub, Sector.zoom_def, add_assoc, add_sub_cancel, Sector.zoom_def]

end Slip

open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior Function

variable {U : Hy (Set P)} {p : Hy P} {f : Hy (P → V 4 → E)}

lemma pull {a : Hy ℝ} {g : Hy (V 4 → V 4)}
    (hf : AllJetAt β a (uncurry f) (p, g x))
    (hg : AllJetAt β 1 (fun t => g t - g x) x) :
    AllJetAt β a (fun u => f u.1 (g u.2)) (p, x) := by
  have hz := Ride.centered_id (β := β) (x := (p, x))
  exact hf.comp_centered (x := (p, x)) (f := fun u : P × V 4 => (u.1, g u.2))
    (hz.fst.prodMk (hg.comp_centered (f := Prod.snd) hz.snd))

lemma Slip.jet (hy : Slip S x y) (hf : JointBand β U S A b f)
    (hs : WValid S) (ha : Steady A) (hb : b ≲ 1)
    (hx : Ev (x ∈ S.band)) (hp : Ev (p ∈ U)) :
    AllJetAt β (A (x 0) * d S x ^ b) (fun u => f u.1 (S.zoom x u.2)) (p, y) := by
  obtain ⟨L, hL, h⟩ := hy.change hs hx
  have hj := (hf p hp _ hy.band).mono (hy.price hs hx ha hb)
  refine (pull (f := fun p z => f p (S.zoom (S.zoom x y) z)) (g := fun z => L (z-y))
    ?_ ?_).congr ?_
  · simpa only [sub_self, map_zero] using! hj
  · simpa only [mul_one, sub_self, map_zero, sub_zero] using
      (AllJetAt.const (β.of_bound hL)).clm_apply (Ride.centered_id (x := y))
  · exact h.mono fun h => .of_forall fun u => congrArg _ (h u.2).symm

lemma band_gain (hf : JointBand β U S A b f)
    (hu : ParamRegion β U) (hs : WValid S) (ht : Ev (S.time = univ))
    (ha : Steady A) (hb : b ≲ 1)
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ S.band)) (h : d S x ≺ 1)
    {δ : Hy ℝ} (hd : Ev (0 ≤ δ))
    (hv : ∀ q : Hy P, Ev (q ∈ U) → ∀ y : Hy (V 4), Slip S x y →
      ‖f q (S.zoom x y)‖ ≲[β] A (x 0) * d S x ^ b * δ)
    {σ : ℝ} (hn : 0 ≤ σ) (hi : σ < 1) :
    AllJetAt β (A (x 0) * d S x ^ b * δ^σ)
      (fun u => f u.1 (S.zoom x u.2)) (p, 0) :=
  (cone_prod (hu.cone _ hp) (slip_cone hs ht hx h)).all_gain
    (fun _ g => hv _ g.1 _ g.2) (fun _ g => g.2.jet hf hs ha hb hx g.1) hd hn hi

/-! ## Improved band exponents -/

lemma d_bound (hs : WValid S) (hx : Ev (x ∈ S.band)) : Ev (d S x ≤ 1) :=
  (hs.valid.and hx).mono fun h => (h.1.ρ_lt_one_band h.2).le

lemma sigma {ε : ℝ} (he : 0 < ε) {b b' : Hy ℝ} (hb : b ≲ 1) (hb' : b' ≲ 1) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ Ev (b' ≤ b + (b'+ε-b)*σ) := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp (show b'+ε-b ≲ 1 by ugrow [hb, hb'])
  have hf : ContinuousAt (fun σ : ℝ => C * (1-σ)) 1 :=
    continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  obtain ⟨σ, hi, hn, h⟩ := ((frequently_lt_nhds (1 : ℝ)).and_eventually
    ((le_mem_nhds zero_lt_one).and (hf.eventually (ge_mem_nhds (by simpa using he))))).exists
  refine ⟨σ, hn, hi, ?_⟩
  filter_upwards [hC] with i hc
  have : (b'+ε-b)*(1-σ) ≤ ε :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc) (sub_nonneg.mpr hi.le)).trans h
  linarith only [this]

lemma power_unit {x b : Hy ℝ} (hx : Ev (0 < x))
    (h : x ≲[β] 1) (g : 1 ≲[β] x) (hb : b ≲ 1) : x^b ≐[β] 1 := by
  constructor
  · simpa only [Real.one_rpow] using power hx (.of_forall zero_lt_one) h g hb
  · simpa only [Real.one_rpow] using power (.of_forall zero_lt_one) hx g h hb

public theorem jointInterpAPI : JointInterpAPI where
  interp {P E _ _ _ _ β U S A b b' f ε} hf hu hs ht ha hb hb' he hv := by
    refine ⟨?_, hf.lower⟩
    intro p hp x hx
    have hpos := d_pos hs hx
    have hle := d_bound hs hx
    by_cases g : 1 ≲[β] d S x
    · have h := Budget.Bound.of_le (b := β) (hpos.mono fun h => h.le) hle
      exact (hf.band _ hp _ hx).mono (.mul .rfl
        ((power_unit hpos h g hb).1.trans (power_unit hpos h g hb').2))
    obtain ⟨σ, hn, hi, hσ⟩ := sigma he hb hb'
    refine (band_gain hf.band hu hs ht ha hb hp hx (fun h => g (β.of_bound h))
      (δ := d S x ^ (b'+ε-b)) (hpos.mono fun h => (Real.rpow_pos_of_pos h _).le) ?_
      hn hi).mono ?_
    · intro q hq y hy
      have h : d S (S.zoom x y) ≺[β] 1 :=
        fun h => g (h.trans (β.of_bound (hy.comparable hs hx).1))
      have hb'' : b'+ε ≲ 1 := by ugrow [hb']
      refine ((hv q hq _ hy.band h).trans (hy.price hs hx ha hb'')).trans (.of_ev_eq ?_)
      filter_upwards [hpos] with i hpos
      rw [mul_assoc, ← Real.rpow_add hpos, add_sub_cancel]
    · simp only [mul_assoc]
      refine .mul .rfl (.of_abs_le ?_)
      filter_upwards [hpos, hle, hσ] with i hpos hle hσ
      rw [← Real.rpow_mul hpos.le, ← Real.rpow_add hpos,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      exact (Real.rpow_le_rpow_of_exponent_ge hpos hle hσ).trans (le_abs_self _)

end Wedge.Strips
end

section
namespace Stab.Laser.Exterior.Sweep
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Function Set SmoothBranching.Ultra Metric Branching.Wedge SmoothBranching.Wedge Board Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Wedge.Strips
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

attribute [local irreducible] AllJetAt

variable {P R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {θ : Turf} {B : Board θ} {β : Budget} {x y : Hy Sp}

/-! ## Cone on the regular exterior -/

lemma away (h : B.Axle) (hx : Ev (x ∈ B.E)) (hc : 1 ≲ ‖B.tag.coord x‖)
    (hy : Near (𝓝 0) (y-x)) : 1 ≲ ‖B.tag.coord y‖ := by
  choose k hk using fun t => (existsUnique_add_zsmul_mem_Ico h.P_pos t 0).exists
  let a : Hy Sp := k (x 0) • tx B.P 0
  have hu : Ev (‖x + a‖ ≤ max B.P 0.25) := by
    filter_upwards [hx] with i hx
    rw [← tx_sp (x + a), norm_tx]
    apply max_le_max
    · change ‖x 0 + k (x 0) • B.P‖ ≤ B.P
      rw [Real.norm_of_nonneg (hk (x 0)).1]
      simpa using (hk (x 0)).2.le
    · have ha : sp a = 0 := show k (x 0) • sp (tx B.P 0) = 0 from by rw [sp_tx, smul_zero]
      rw [sp_add, ha, add_zero]; exact h.E_sp hx
  obtain ⟨z, hz⟩ := exists_near_of_norm_le hu
  have hz' : Near (𝓝 z) (y + a) := by
    simpa only [← add_assoc, sub_add_cancel, zero_add] using! hy.tendsto.add hz.tendsto
  have hn (u : Hy Sp) (hzu : Near (𝓝 z) (u + a)) : Near (𝓝 ‖B.tag.coord z‖) ‖B.tag.coord u‖ :=
    (hzu.map (h.coord_cd.continuous.norm.tendsto _)).congr
      (.of_forall (congrArg norm (h.tag_per.zsmul _ _)))
  by_contra g
  have he := tendsto_nhds_unique (hn _ hz').tendsto (near_zero_iff.mpr g).tendsto
  exact near_zero_iff.mp (he ▸ hn _ hz) hc

lemma away_cone [MoldAPI] (h : B.Axle) (hx : Ev (x ∈ B.E)) (hc : 1 ≲ ‖B.tag.coord x‖) :
    InterpCone β (fun y => Ev (y ∈ B.E) ∧ 1 ≲ ‖B.tag.coord y‖ ∧ Near (𝓝 0) (y-x)) x 1 := by
  have hd : InterpCone β (fun z => Ev (z ∈ B.D)) x 1 := by
    obtain ⟨_, _, _, b⟩ := h.ref
    obtain ⟨ε, hε, hm⟩ := MoldAPI.fit b
    have hr : Roomy ε B.D := hm.roomy_D (by norm_num) (by norm_num)
    refine InterpCone.of_inward hx.left hε (v := -tx 0 (sp x)) ?_ ?_
    · refine .of_le (.of_forall (norm_nonneg _)) ?_
      filter_upwards [hx] with i hx
      rw [norm_neg, norm_tx, norm_zero]
      exact max_le zero_le_one ((h.E_sp hx).trans (by norm_num))
    · filter_upwards [hx] with i hx w hw t ht
      exact hr.cone (subset_closure hx.1) (by simpa using hw.le) ht
  exact (h.fleet_core.interp hx hd).mono_halo
    fun _ hy he => ⟨he, away h hx hc (halo_zero hy), halo_zero hy⟩

/-! ## Gaining in all jets

We start with a uniform gain in the value bound. We keep half the
gain, interpolating in three regimes: regular exterior, lower, band.
-/

structure Input (B : Board θ) (β : Budget) (U : Set P) (z : Hy ℂ)
    (b : ℝ) (f : Hy (P → Sp → R)) (δ : Hy ℝ) : Prop where
  axle : B.Axle
  region : ParamRegion β U
  rate : ‖z‖ ≐ 1
  sound : B.Sound β 1 z U b f
  nonneg : Ev (0 ≤ δ)
  val (p : Hy P) : Ev (p ∈ U) → ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) →
    ‖f p ℓ.x‖ ≲[β] B.fee z ℓ.x * ℓ.r ^ b * δ

namespace Input

variable {U : Set P} {z : Hy ℂ} {b : ℝ} {f : Hy (P → Sp → R)}
  {δ : Hy ℝ} {p : Hy P}
variable (h : Input B β U z b f δ)
include h

omit h in
lemma eq_gain (a δ : ℝ) : √δ * a = a * δ^(1/2:ℝ) := by
  rw [Real.sqrt_eq_rpow, mul_comm]

lemma regular {Q : Hy Sp → Prop} {g : Hy (P → Sp → R)}
    (hp : Ev (p ∈ U)) (hc : InterpCone β Q x 1)
    (hg : ∀ p : Hy P, Ev (p ∈ U) → ∀ y : Hy Sp, Q y →
      Near (𝓝 0) (y-x) ∧ ‖g p y‖ ≲[β] B.fee z y * δ ∧
        AllJetAt β (B.fee z y) (uncurry g) (p, y)) :
    AllJetAt β (√δ * B.fee z x) (uncurry g) (p, x) := by
  simp only [eq_gain]
  have he (y : Hy Sp) (hy : Near (𝓝 0) (y-x)) : B.fee z y ≲[β] B.fee z x :=
    β.of_bound (B.fee_comparable h.rate (.of_big (hy.tendsto.norm.isBigO_one _))).1
  refine (cone_prod (h.region.cone _ hp) hc).all_gain ?_ ?_ h.nonneg (by norm_num) (by norm_num)
  · intro _ hu
    obtain ⟨hy, hval, -⟩ := hg _ hu.1 _ hu.2
    exact hval.trans ((he _ hy).mul .rfl)
  · intro _ hu
    obtain ⟨hy, -, hj⟩ := hg _ hu.1 _ hu.2
    exact hj.mono (he _ hy)

lemma unit {ℓ : Hy Lens} (he : Ev (B.Uses ℓ)) (hc : 1 ≲ ‖B.tag.coord ℓ.x‖) :
    ℓ.r ^ b ≐[β] 1 :=
  power_unit (he.mono fun e => h.axle.r_pos e) (β.of_bound (h.axle.r_bound he))
    (β.of_bound (h.axle.r_lower he hc)) (by ugrow [])

lemma far [MoldAPI] [FiniteDimensional ℝ P]
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.E)) (hc : 1 ≲ ‖B.tag.coord x‖) :
    AllJetAt β (√δ * B.fee z x) (uncurry f) (p, x) := by
  refine h.regular hp (away_cone h.axle hx hc) ?_
  rintro q hq y ⟨hy, hc, hn⟩
  refine ⟨hn, ?_, by
    unfold AllJetAt
    intro k
    simpa only [one_mul] using h.axle.sound_jet h.sound hq hy k (.inl hc)⟩
  obtain ⟨ℓ, he, heq⟩ := exists_lens hy
  have hr := h.unit he (hc.trans (.of_abs_le (heq.mono fun e => by rw [e])))
  refine Budget.Bound.trans (.of_ev_eq (heq.mono fun e => congrArg (fun u => ‖f q u‖) e.symm))
    ((h.val q hq ℓ he).trans (.mul ?_ .rfl))
  exact (Budget.Bound.mul_right (.of_ev_eq (heq.mono (congrArg _))) hr.1)

omit h in
lemma tiny_tag {x : Hy Sp} (hc : ‖B.tag.coord x‖ ≺ 1) : Near (𝓝 0) (B.tag.coord x) :=
  near_nhds_iff.mpr (by simpa only [dist_zero_right] using hc)

lemma flat [MoldAPI] [FiniteDimensional ℝ P]
    (hp : Ev (p ∈ U)) (hx : Ev (x ∈ B.flat)) :
    AllJetAt β (√δ * B.fee z x) (uncurry f) (p, x) := by
  by_cases hc : 1 ≲ ‖B.tag.coord x‖
  · exact h.far hp hx.left hc
  have hl := h.axle.tiny_lower hx hc
  have hs := h.axle.sector_valid
  have hcone := lower_cone (β := β) hs rfl hl (by simpa only [sp_unX] using tiny_tag hc)
  have hu := h.axle.unX_jet β (hx.left.mono fun he => h.axle.E_sp he)
  refine (Strips.pull (f := fun p => f p ∘ B.X) (h.regular hp hcone ?_) hu).congr ?_
  · rintro q hq y ⟨hn, hy⟩
    have he := hy.mono fun e => hs.lower_subset e
    have hf : Ev (B.X y ∈ B.flat) := by
      filter_upwards [he, hy] with i he hy
      exact ⟨h.axle.sector_sub ⟨_, he, rfl⟩, fun hb =>
        (h.axle.mem_band.mp hb).2 (by rwa [h.axle.unX_X])⟩
    refine ⟨hn, ?_, Strips.pull (f := f) ?_ (h.axle.X_jet β
      (he.mono fun e => (hs.norm_lt e.2).le))⟩
    · simpa only [Lens.flat_x, Lens.flat, Real.one_rpow, mul_one] using!
        h.val q hq (.flat _) (hf.mono uses_flat)
    · simpa only [one_mul] using! h.sound.flat q hq _ hf
  · exact .of_forall (.of_forall fun u => congrArg (f u.1) (h.axle.X_unX u.2).symm)

lemma improve [MoldAPI] [FiniteDimensional ℝ P] :
    B.Sound β (√δ) z U b f := by
  refine ⟨fun _ hp _ hx => h.flat hp hx, ?_⟩
  intro p hp x hx
  by_cases hc : 1 ≲ ‖B.tag.coord (B.X x)‖
  · refine Strips.pull ?_ (h.axle.focus_ride (w := 1) hx).centered.base
    simp only [cam_zero]
    have he : Ev (B.X x ∈ B.E) := hx.mono fun e => h.axle.band_sub ⟨_, e, rfl⟩
    refine (h.far hp he hc).mono (.mul .rfl ?_)
    have hr := h.unit (hx.mono uses_focus) (by simpa only [focus_x] using hc)
    simpa only [mul_one] using! (Budget.Bound.rfl (x := B.fee z x)).mul hr.2
  have hs := h.axle.sector_valid
  have hu : Near (𝓝 0) (sp x) := by simpa only [h.axle.tag_X] using tiny_tag hc
  have hd : Strips.d B.S x ≺ 1 := near_zero_iff.mp (by
    simpa only [Sector.ρ, sp_zero, Frame.Rates.rho_zero] using!
      hu.map (hs.continuous_ρ.tendsto _))
  have hf : JointBand β U B.S (fare B.P z) b (fun p y => f p (B.X y)) := by
    intro q hq y hy
    simpa only [one_mul] using! h.sound.band q hq y hy
  have ha : Steady (fare B.P z) := Steady.exp (rate_bound _ h.rate)
  have hb : b ≲ 1 := by ugrow []
  simp only [eq_gain]
  refine band_gain hf h.region hs.wvalid (.of_forall rfl) ha hb hp hx hd h.nonneg ?_
    (by norm_num) (by norm_num)
  intro q hq y hy
  refine Budget.Bound.trans ?_ ((hy.price hs.wvalid hx ha hb).mul .rfl)
  simpa only [focus_x] using! h.val q hq _ (hy.band.mono uses_focus)

end Input

lemma gain [MoldAPI] [FiniteDimensional ℝ P] {U : Set P} {z : Hy ℂ}
    {b : ℝ} {f : Hy (P → Sp → R)}
    (h : B.Axle) (hz : ‖z‖ ≐ 1) (hu : ParamRegion β U)
    (hf : B.Sound β 1 z U b f)
    (hv : ∀ p : Hy P, Ev (p ∈ U) → ∀ ℓ : Hy Lens, Ev (B.Uses ℓ) →
      ‖f p ℓ.x‖ ≺[β] B.fee z ℓ.x * ℓ.r ^ b) :
    ∃ A : Hy ℝ, Ev (0 < A) ∧ A ≺[β] 1 ∧ B.Sound β A z U b f := by
  let : Nonempty Lens := ⟨.flat 0⟩
  obtain ⟨δ, hd, hpos, hh⟩ := β.uniform_little
    (fun u : P × Lens => u.1 ∈ U ∧ B.Uses u.2)
    (fun u => ‖f u.1 u.2.x‖)
    (fun u => B.fee z u.2.x * u.2.r ^ b)
    (fun _ hu => .inr (hv _ hu.left _ hu.right))
  refine ⟨_, hpos.mono Real.sqrt_pos.mpr, by ugrow [hd], Input.improve
    ⟨h, hu, hz, hf, hpos.mono fun e => e.le, ?_⟩⟩
  intro p hp ℓ he
  refine .of_abs_le ?_
  filter_upwards [hh, hp, he, hpos] with i hh hp he hd
  rw [abs_mul, abs_of_pos hd, mul_comm]
  exact hh (p, ℓ) ⟨hp, he⟩

/-! ## Extra variable: add the angle to the parameters -/

lemma assoc {p : Hy P} {a t : Hy ℝ} {g : Hy (P × Pad → R)} :
    AllJetAt β a g (p, x, t) ↔
    AllJetAt β a (fun u => g (u.1.1, u.2, u.1.2)) ((p, t), x) := by
  constructor
  · intro h
    have hz := Ride.centered_id (β := β) (x := ((p, t), x))
    exact h.comp_centered (f := fun u : (P × ℝ) × Sp => (u.1.1, u.2, u.1.2))
      (x := ((p, t), x)) (hz.fst.fst.prodMk (hz.snd.prodMk hz.fst.snd))
  · intro h
    have hz := Ride.centered_id (β := β) (x := (p, x, t))
    exact h.comp_centered (f := fun u : P × Pad => ((u.1, u.2.2), u.2.1))
      (x := (p, x, t)) ((hz.fst.prodMk hz.snd.snd).prodMk hz.snd.fst)

lemma angle {U : Set P} {z : Hy ℂ} {a : Hy ℝ} {b : ℝ} {f : Hy (P → Pad → R)} :
    B.SoundA β a z U b f ↔
    B.Sound β a z (U ×ˢ (univ : Set ℝ)) b (fun q y => f q.1 (y, q.2)) := by
  constructor
  · intro h
    exact sound_of_uses fun p hp ℓ he => assoc.mp (h.uses hp.left he p.2)
  · intro h
    exact soundA_of_uses fun p hp ℓ he t =>
      assoc.mpr (h.uses (p := (p, t)) (hp.mono fun e => ⟨e, trivial⟩) he)

lemma region {U : Set P} (hu : ParamRegion β U) :
    ParamRegion β (U ×ˢ (univ : Set ℝ)) where
  open_ := hu.open_.mono fun h => h.prod isOpen_univ
  cone p hp := (cone_prod (hu.cone _ hp.left) (InterpCone.halo (y := p.2))).mono
    fun _ h => h.1.mono fun e => ⟨e, trivial⟩

public theorem carouselAPI [MoldAPI] : CarouselAPI where
  sound_interp h hz hr := gain h hz (.ball_const _ _ hr)
  soundA_interp h hz hr hf hv := by
    obtain ⟨A, hp, ha, g⟩ := gain h hz (region (.ball_const _ _ hr)) (angle.mp hf)
      fun p hp ℓ he => hv _ hp.left ℓ he p.2
    exact ⟨A, hp, ha, angle.mpr g⟩

end Stab.Laser.Exterior.Sweep
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.Strips.jointInterpAPI
  Stabilization.Branching.Stab.Laser.Exterior.Sweep.carouselAPI
end

section
namespace Stab.Laser.Exterior.Mount
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open _root_.Filter _root_.Set Branching.Wedge SmoothBranching.Wedge Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## The chip and lamp

In order to have both precise support and periodicity, use smooth separators
depending only on the periodic statistics of interest; the closed box test
implies the open clearance test at all *attained* statistics, so there
is no degeneracy point to avoid in spacetime.
-/

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def bump (U : Set X) : X → ℝ :=
  (isOpen_interior (s := U) |>.exists_contDiff_support_eq (n := ⊤)).choose

lemma bump_spec {U : Set X} (h : IsOpen U) :
    ContDiff ℝ ∞ (bump U) ∧ ∀ x, 0 ≤ bump U x ∧ (bump U x ≠ 0 ↔ x ∈ U) := by
  obtain ⟨he, hc, hr⟩ := (isOpen_interior (s := U) |>.exists_contDiff_support_eq (n := ⊤)).choose_spec
  have he' : Function.support (bump U) = U := he.trans h.interior_eq
  exact ⟨hc, fun x => ⟨(hr (mem_range_self _)).1, (Set.ext_iff.mp he' x)⟩⟩

def ratio (K U : Set X) (x : X) := 3 * (bump U x / (bump U x + bump Kᶜ x)) - 1

lemma ratio_spec {K U : Set X} (hk : IsClosed K) (hu : IsOpen U) {x : X}
    (h : x ∈ K → x ∈ U) :
    ContDiffAt ℝ ∞ (ratio K U) x ∧ (x ∈ K → 1 < ratio K U x) ∧
      (0 ≤ ratio K U x → x ∈ U) := by
  obtain ⟨hc, hr⟩ := bump_spec hu
  obtain ⟨hc', hr'⟩ := bump_spec hk.isOpen_compl
  obtain ⟨hp, hn⟩ := hr x
  obtain ⟨hp', hn'⟩ := hr' x
  have hs : 0 < bump U x + bump Kᶜ x := by
    by_cases hx : x ∈ K
    · exact add_pos_of_pos_of_nonneg (hp.lt_of_ne (hn.mpr (h hx)).symm) hp'
    · exact add_pos_of_nonneg_of_pos hp (hp'.lt_of_ne (hn'.mpr hx).symm)
  refine ⟨(contDiffAt_const.mul (hc.contDiffAt.div
    (hc.add hc').contDiffAt hs.ne')).sub contDiffAt_const, ?_, ?_⟩
  · intro hx
    have hz := not_ne_iff.mp (mt hn'.mp (not_not.mpr hx))
    rw [ratio, hz, add_zero, div_self (hn.mpr (h hx))]
    norm_num
  · contrapose!
    intro hx
    rw [ratio, not_ne_iff.mp (mt hn.mp hx), zero_div]
    norm_num

end

def keep (M : Mold) (c : View) : Set (V 3 × ℝ) := Prod.fst ⁻¹' M.box c
def allow (M : Mold) : Set (V 3 × ℝ) := {z | ‖z.1‖ < M.rad ∧ z.2 < -2}

public def light (M : Mold) (c : View) (x : V 4) : ℝ :=
  ratio (keep M c) (allow M) (c.coord x, M.f x)

@[instance_reducible, expose] public def make [Base] [Plan] : Mount where
  lamp e x := Real.smoothTransition (light (Plan.mold e) (Base.show0 e).view x)
  chip e := {x | 0 ≤ light (Plan.mold e) (Base.show0 e).view x}

variable {θ : Turf}

def ref (B : Board θ) (g : Bichar.Met) (h : Geometry.Sheet) (R : ℝ) : Wedge.Ref θ.a :=
  ⟨g, h, B.P, R, B.τ.rates, B.frame⟩

lemma build [MoldAPI] (B : Board θ)
    {g h R} (b : B.M.Built (ref B g h R))
    (frame : ContDiff ℝ ∞ B.frame)
    (foot : B.τ.Foot univ)
    (core : B.key.Core)
    (period : B.fleet.P = B.P)
    (lamp : B.lamp = Real.smoothTransition ∘ light B.M B.tag)
    (chip : B.chip = {x | 0 ≤ light B.M B.tag x})
    {eps cost : ℝ}
    (halo : B.fleet.Halo B.τ eps cost)
    (lo : B.M.lo < -cost)
    (hi : cost < B.M.hi)
    (cut : B.M.rad < B.τ.cut)
    (rad : B.M.rad < eps)
    (disj : Disjoint (closure B.fleet.collision) B.τ.setup.locus)
    (inside : ∀ x ∈ B.τ.setup.locus, h.gap x < 0) :
    B.Porch := by
  have fp : Function.Periodic B.frame B.P := b.ok.aligned.periodic
  have maps := Ultra.ev_const.mp (b.maps b.ok.close_slots)
  obtain ⟨_, _, fit⟩ := b.fit
  have ok (t) : (B.frame t).OK := maps.ok t
  have tag (z) : B.tag.coord (B.X z) = sp z := by
    rw [← Board.sp_unX, show B.unX (B.X z) = z from Frame.unchart_chart (ok _)]
  have coord : ContDiff ℝ ∞ B.tag.coord := by
    rw [← funext B.sp_unX]
    exact (contDiff_iff_contDiffAt.mpr fun _ => Frame.cd_unchart frame.contDiffAt (ok _)).sp
  let L := light B.M B.tag
  have per (x) : L (x + tx B.P 0) = L x := by
    have h : B.tag.coord (x + tx B.P 0) = B.tag.coord x := by
      simp only [Board.tag, View.slot, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero, fp _]
    dsimp only [L, light]
    rw [h, show B.M.f (x + tx B.P 0) = _ from b.periodic x]
  have one : |(1:ℝ)| ≤ 2 := by norm_num
  have vs : B.S.Valid := fit.valid one
  have closed : IsClosed (B.M.box B.tag) :=
    (isClosed_le (continuous_apply _).abs continuous_const).inter
      (isClosed_le vs.continuous_ρ continuous_const)
  have spec (x : V 4) := ratio_spec (K := keep B.M B.tag) (U := allow B.M)
    (closed.preimage continuous_fst)
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd continuous_const))
    (x := (B.tag.coord x, B.M.f x)) (b.box_fits x)
  have cd : ContDiff ℝ ∞ L :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (spec x).1.comp x (coord.prodMk b.smooth).contDiffAt
  have box {x} (hx : B.tag.coord x ∈ B.M.box B.tag) : B.lamp =ᶠ[𝓝 x] fun _ => 1 := by
    rw [lamp]
    exact (cd.continuous.continuousAt.eventually (lt_mem_nhds ((spec x).2.1 hx))).mono
      fun _ hy => Real.smoothTransition.one_of_one_le hy.le
  have chi {x} : x ∈ B.chip ↔ 0 ≤ L x := by rw [chip]; rfl
  have small {x} (hx : x ∈ B.chip) :
      ‖B.tag.coord x‖ < B.M.rad ∧ B.M.f x < -2 := (spec x).2.2 (chi.mp hx)
  have sector_box : B.sector ⊆ B.tag.coord ⁻¹' B.M.box B.tag := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, tag]
    exact fit.box_of_sector one hz.2
  have sector_chip : B.sector ⊆ B.chip := fun x hx =>
    chi.mpr (zero_lt_one.trans ((spec x).2.1 (sector_box hx))).le
  have fleet : B.fleet.LocalOK := core.geometry.toLocalOK
  have exterior {x} (hx : x ∉ closure B.fleet.collision) : x ∈ B.fleet.exterior :=
    fleet.exterior_of fun hn => hx (subset_closure hn)
  have clear {x} (hx : x ∈ B.chip) : x ∉ closure B.fleet.collision :=
    fun h => ((small hx).1.trans rad).not_gt (halo.collision h)
  have far {x} (hx : x ∈ B.τ.setup.locus) : B.M.rad < ‖B.tag.coord x‖ := by
    by_contra! hn
    have hb : sp x ∈ B.τ.tip.footprint B.τ.cut (x 0) :=
      ⟨B.tag.coord x, mem_closedBall_zero_iff.mpr (hn.trans cut.le), (ok _).X_inv _⟩
    exact (foot _ trivial _ hb).2.1 (by rwa [tx_sp])
  have off := Set.disjoint_left.mpr fun _ hc hx => (far hx).not_gt (small hc).1
  have lanes {z : V 4} (hz : sp z ∈ B.M.box B.tag) (hx : B.X z ∈ B.fleet.lanes) :
      |sp z 0| ≤ (cost - 9) * B.S.ρ (sp z) := by
    have hz' : B.tag.coord (B.X z) ∈ B.M.box B.tag := by rwa [tag]
    have g := halo.lanes (subset_closure hx) (((b.box_fits _ hz').1).trans rad).le
    change |B.tag.coord (B.X z) 0| ≤ (cost - 9) * B.S.ρ (B.tag.coord (B.X z)) at g
    rwa [tag] at g
  refine {
    period := period
    core := core
    frame_ok := ok
    frame_cd := frame
    frame_per := fp
    sector_valid := vs
    sector_sub := fun _ hx => ⟨mapsTo_iff_image_subset.mp (maps.map one one) hx,
      exterior (clear (sector_chip hx))⟩
    lamp_cd := lamp.symm ▸ Real.smoothTransition.contDiff.comp cd
    lamp_per := by rw [lamp]; exact fun x => congrArg Real.smoothTransition (per x)
    lamp_off := fun {x} hx => by
      rw [lamp]
      exact Real.smoothTransition.zero_iff_nonpos.mpr (not_le.mp (mt chi.mpr hx)).le
    lamp_on := fun hx => box (closure_minimal sector_box (closed.preimage coord.continuous) hx)
    closed := chip.symm ▸ isClosed_le continuous_const cd.continuous
    chip_per := fun x => by rw [chi, chi, per]
    chip_sub := fun _ hx => ⟨(small hx).2, exterior (clear hx)⟩
    chip_clear := fun _ => Set.disjoint_left.mpr fun _ hc hd =>
      clear hc (closure_mono (fun _ => Fleet.mem_collision) hd)
    lamp_box := box
    chip_cut := fun hx => (small hx).1.trans cut
    chip_off := off
    locus := ?_
    low := ?_
    high := ?_ }
  · intro x hx
    obtain ⟨_, hε, hm⟩ := b.margin
    exact ⟨⟨⟨(hm x ((inside x hx).le.trans hε.le)).trans (by norm_num),
      fun he => ((far hx).not_ge he).elim⟩, exterior (Set.disjoint_right.mp disj hx)⟩,
      fun hb => Set.disjoint_right.mp off hx (sector_chip (B.band_subset hb))⟩
  · intro z hz hx
    have h := (abs_le.mp (lanes (fit.box_of_sector one (vs.lower_subset hz).2) hx)).1
    rw [mul_comm, ← mul_neg] at h
    have hn : B.M.lo ≤ -(cost - 9) := by linarith only [lo]
    exact hz.2.2.2.not_ge ((mul_le_mul_of_nonneg_left hn (vs.ρ_nonneg _)).trans h)
  · intro z hz hx
    have h := (abs_le.mp (lanes hz.1 hx)).2
    rw [mul_comm] at h
    have hn : cost - 9 ≤ B.M.hi - 4 := by linarith only [hi]
    exact hz.2.not_ge (h.trans (mul_le_mul_of_nonneg_left hn (vs.ρ_nonneg _)))

attribute [local instance] make

public theorem mountAPI [Requested] [Keys] [Album.Base] [Base] [Layout] [Plan]
    [Plan.API] [Layout.Haloes] [Layout.Suit] [Optics.Threats] [Layout.World]
    [Cal.SiteCore] [Cal.SiteData] [Stage] [StoryAPI] [RenderBaseAPI]
    [Cusp.Engine] [Gear.Climate] [Tracks] [Wedge.StageAPI] [RegularityAPI] [MoldAPI]
    [GlobalK.TableAPI] :
    API where
  porch {e} he := by
    have r := RenderBaseAPI.rendered he
    have p := Plan.good he
    have v := r.vocal p.built p.clears
    have cut := p.cut
    have rad := p.built.rad_pos
    exact build _ p.built v.sounds.smooth_slots.fst v.base_on.foot (GlobalK.core he) rfl rfl rfl
      (Layout.Haloes.halo he) p.lo p.hi
      (show _ from cut.trans (half_lt_self (by linarith only [cut, rad]))) p.rad
      (Layout.World.valid he).locus r.bare.hem.laid.inside

end Stab.Laser.Exterior.Mount
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Mount.make
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Mount.mountAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
