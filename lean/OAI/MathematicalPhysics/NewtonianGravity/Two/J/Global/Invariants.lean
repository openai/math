module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global.Motion
public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Winding
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.Scale.TripleScale
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

open Euler Triple Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

variable {E : PFrame} {x y : State} {σ t : ℝ}

def dil (E : PFrame) (σ : ℝ) := (dilation σ).rpt (d := 2) E.m

namespace Frame

variable (h : Frame E)
include h

lemma pass_dil (hσ : 0 < σ) (hp : Pass E.m 0 x y t) :
    Pass E.m 0 (dil E σ x) (dil E σ y) (σ ^ 3 * t) := by
  have he := (Scale.pass_rpt_iff h.pos (pos_dilation hσ)).mpr hp
  rw [dilation_mass, one_smul, mul_zero, dilation_time] at he
  exact he

lemma dil_ok (hσ : 0 < σ) (hx : OK E x) : OK E (dil E σ x) :=
  (h.pass_dil hσ (Pass.refl hx)).good_right

lemma dil_J (hσ : 0 < σ) (hx : OK E x) (hj : regJ x = 0) : regJ (dil E σ x) = 0 := by
  rw [dil, Scale.regJ_rpt h.pos (pos_dilation hσ) hx, hj, smul_zero]

omit h in
lemma dil_ord (hσ : 0 < σ) : (dil E σ x).Ordinary ↔ x.Ordinary :=
  Scale.ordinary_rpt E.m (pos_dilation hσ)

lemma continuous_dil (hσ : 0 < σ) : ContinuousAt (dil E) σ := by
  have hd : ContinuousAt dilation σ :=
    continuousAt_const.prodMk (continuousAt_id.inv₀ hσ.ne')
  exact (Scale.ncAt_rpt h.pos (pos_dilation hσ) 2).analyticAt.continuousAt.comp
    (f := fun x => (dilation x, E.m)) (hd.prodMk continuousAt_const)

lemma config_vel_dil (hσ : 0 < σ) (x) :
    config E (dil E σ x) = σ ^ 2 • config E x ∧
    vel E (dil E σ x) = σ⁻¹ • vel E x := by
  have he := Scale.phys_rpt h.pos (pos_dilation hσ) x
  rw [dilation_mass, one_smul, Scale.pt_apply, dilation_pos, dilation_vel] at he
  simp only [config, vel, model, dil, he, map_smul, and_self]

lemma ρ_dil (hσ : 0 < σ) (x) : ρ E (dil E σ x) = σ * ρ E x := by
  rw [ρ, (h.config_vel_dil hσ x).1, inertia_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg σ), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ.le, ρ]

lemma site_dil (hσ : 0 < σ) (x) : site E (dil E σ x) = σ ^ 3 * site E x := by
  rw [site, h.ρ_dil hσ, mul_pow, site]

lemma shape_dil (hσ : 0 < σ) (x) : shape E (dil E σ x) = shape E x := by
  rw [shape, (h.config_vel_dil hσ x).1, h.ρ_dil hσ, shape]
  vector [hσ]

lemma speed_dil (hσ : 0 < σ) (x) : speed E (dil E σ x) = speed E x := by
  rw [speed, (h.config_vel_dil hσ x).2, h.ρ_dil hσ, speed]
  vector [hσ]

lemma v_dil (hσ : 0 < σ) (x) : v E (dil E σ x) = v E x := by
  rw [v, h.shape_dil hσ, h.speed_dil hσ, v]

lemma vars_dil (hσ : 0 < σ) (x) : vars E (dil E σ x) = vars E x := by
  simp only [vars, w, h.speed_dil hσ, h.v_dil hσ, h.shape_dil hσ]

lemma lyap_dil (hσ : 0 < σ) (x) : lyap E (dil E σ x) = lyap E x := by
  rw [lyap, h.vars_dil hσ, lyap]

lemma ext (hx : OK E x) (ho : x.Ordinary) (hy : OK E y)
    (hr : ρ E x = ρ E y) (hq : shape E x = shape E y) (hs : speed E x = speed E y) : x = y := by
  have ho' : y.Ordinary := by rw [← h.free_shape hy, ← hq, h.free_shape hx]; exact ho
  rw [shape, shape, hr, smul_right_inj
    (inv_ne_zero (pow_ne_zero _ (h.ρ_pos hy).ne'))] at hq
  rw [speed, speed, hr, smul_right_inj (h.ρ_pos hy).ne'] at hs
  have he : (model E).phys x = (model E).phys y :=
    Prod.ext (h.un.pull_injective hq) (h.un.pull_injective hs)
  rw [RegSys.phys_of_ordinary _ ho, RegSys.phys_of_ordinary _ ho'] at he
  exact (hx.ofOrd_read h.valid ho).symm.trans
    ((congrArg _ he).trans (hy.ofOrd_read h.valid ho'))

lemma dil_mul (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) (hx : OK E x) :
    dil E (σ * τ) x = dil E σ (dil E τ x) := by
  have hp := mul_pos hσ hτ
  refine (isClosed_eq (dil E _).continuous
    ((dil E _).continuous.comp (dil E _).continuous)).closure_subset
    (closure_mono ?_ (h.valid.closure_ordinary hx))
  rintro y ⟨hy, ho⟩
  apply h.ext (h.dil_ok hp hy) ((dil_ord hp).mpr ho) (h.dil_ok hσ (h.dil_ok hτ hy))
  · rw [h.ρ_dil hp, h.ρ_dil hσ, h.ρ_dil hτ, mul_assoc]
  · rw [h.shape_dil hp, h.shape_dil hσ, h.shape_dil hτ]
  · rw [h.speed_dil hp, h.speed_dil hσ, h.speed_dil hτ]

lemma injective_dil (hσ : 0 < σ) : Function.Injective (dil E σ) :=
  Function.LeftInverse.injective (Scale.inverse_rpt_rpt h.pos (pos_dilation hσ))

lemma dil_one (hx : OK E x) : dil E 1 x = x := by
  apply h.injective_dil zero_lt_one
  rw [← h.dil_mul zero_lt_one zero_lt_one hx, mul_one]

end Frame

/-! ## Lines -/

def reflState (μ : ℂ) := mapR (mirrorV μ)

def Line (μ : ℂ) (x : State) := reflState μ x = x

def Collinear (x : State) := ∃ μ, ‖μ‖ = 1 ∧ Line μ x

variable {μ : ℂ}

lemma closed_line (μ) : IsClosed {x | Line μ x} :=
  isClosed_eq (reflState μ).continuous continuous_id

namespace Frame

variable (h : Frame E)
include h

lemma line_pass (hμ : ‖μ‖ = 1) (hp : Pass E.m 0 x y t) (hx : Line μ x) : Line μ y := by
  have hp' := (pass_map_iff h.pos (norm_mirrorV hμ)).mpr hp
  rw [show mapR (mirrorV μ) x = x from hx] at hp'
  exact hp'.unique hp h.pos

lemma line_dil (hσ : 0 < σ) : Line μ (dil E σ x) ↔ Line μ x := by
  unfold Line reflState dil
  rw [← Scale.rpt_mapR]
  exact (h.injective_dil hσ).eq_iff

lemma config_reflect (μ x) : config E (reflState μ x) = mirror μ (config E x) := by
  apply h.un.push_injective
  rw [config, config, h.un.push_pull, ← h.mirror_push, h.un.push_pull, model,
    reflState, phys_mapR]
  rfl

lemma vel_reflect (μ x) : vel E (reflState μ x) = mirror μ (vel E x) := by
  apply h.un.push_injective
  rw [vel, vel, h.un.push_pull, ← h.mirror_push, h.un.push_pull, model,
    reflState, phys_mapR]
  rfl

lemma ρ_reflect (hμ : ‖μ‖ = 1) (x) : ρ E (reflState μ x) = ρ E x := by
  simp only [ρ, h.config_reflect, inertia_eq, mirror, norm_mul, Complex.norm_conj, hμ, one_mul]

lemma shape_reflect (hμ : ‖μ‖ = 1) (x) :
    shape E (reflState μ x) = mirror μ (shape E x) := by
  rw [shape, h.ρ_reflect hμ, h.config_reflect, shape]
  unfold mirror
  vector

lemma speed_reflect (hμ : ‖μ‖ = 1) (x) :
    speed E (reflState μ x) = mirror μ (speed E x) := by
  rw [speed, h.ρ_reflect hμ, h.vel_reflect, speed]
  unfold mirror
  vector

lemma mirror_shape (hμ : ‖μ‖ = 1) (hl : Line μ x) : mirror μ (shape E x) = shape E x := by
  rw [← h.shape_reflect hμ, hl]

lemma mirror_speed (hμ : ‖μ‖ = 1) (hl : Line μ x) : mirror μ (speed E x) = speed E x := by
  rw [← h.speed_reflect hμ, hl]

lemma area_zero (hc : Collinear x) : area (shape E x) = 0 := by
  obtain ⟨_, hμ, hl⟩ := hc
  exact area_zero_mirror (h.mirror_shape hμ hl)

lemma lyap_pos (hx : OK E x) (hj : regJ x = 0) (hs : Strong E x) (hc : ¬ Collinear x) :
    0 < lyap E x := by
  by_contra! hn
  obtain ⟨ha, hb⟩ := hs.2.zero hn
  obtain ⟨μ, hμ, hq, hw⟩ := mirror_phase (p := w E x) (h.unit_shape hx) ha hb
    (by rw [h.herm_w hx hj]; rfl)
  apply hc
  refine ⟨μ, hμ, ?_⟩
  unfold Line
  symm
  have hy : OK E (reflState μ x) := (good_mapR h.pos (norm_mirrorV hμ)).mpr hx
  apply h.ext hx hs.1 hy (h.ρ_reflect hμ x).symm
  · rw [h.shape_reflect hμ, hq]
  · rw [h.speed_reflect hμ]
    unfold w at hw
    unfold mirror at hq hw ⊢
    vector [hq, hw]

end Frame

/-! ## A continuous arrow in the direction of pair separation -/

private def Fixed (μ z : ℂ) := μ * conj z = z

private lemma Fixed.smul {z} (hz : Fixed μ z) (a : ℝ) : Fixed μ (a • z) := by
  unfold Fixed at *
  vector [hz]

private lemma Fixed.cart' {x} (hx : mirrorV μ x = x) : Fixed μ (cart.symm x) := by
  unfold Fixed
  apply cart.injective
  rw [← mirrorV_cart, cart.apply_symm_apply, hx]

private lemma invert_line' {z w : ℂ} (hz : Fixed μ z) (hw : Fixed μ w) :
    ‖w‖ ^ 2 • z - (2 * ⟪z, w⟫) • w = -(‖w‖ ^ 2) • z := by
  unfold Fixed at hz hw
  rw [← re_conj_mul, ← Complex.normSq_eq_norm_sq]
  vector [hz, hw]

private lemma invert_line {z w} (hz : mirrorV μ z = z) (hw : mirrorV μ w = w) :
    (Kepler.invert (z, w)).1 = -(‖w‖ ^ 2) • z := by
  have he := invert_line' (Fixed.cart' hz) (Fixed.cart' hw)
  rw [cart.symm.norm_map, cart.symm.inner_map_map] at he
  apply cart.symm.injective
  simpa only [Kepler.invert, map_sub, map_smul] using he

/-- Subtract (weighted) inverted-chart binary position. At contact only
this term remains; on the line, it cannot cancel binary position. -/
def arrow (E : PFrame) (i : Split) (x : State) :=
  sep E i (config E x) - cart.symm ((model E).q i (x (some i)).2)

namespace Frame

variable (h : Frame E)
include h

lemma continuous_arrow (i) : ContinuousOn (arrow E i) (world E) :=
  ((sep E i).continuous.comp_continuousOn h.continuous_config).sub
    (cart.symm.continuous.comp (((model E).proj i).continuous.fst.comp
      (continuous_apply (some i)).snd)).continuousOn

omit h in
private lemma mirror_chart (hl : Line μ x) (i) :
    mirrorV μ ((model E).q i (x.read (some i))) = (model E).q i (x.read (some i)) ∧
    mirrorV μ ((model E).p i (x.read (some i))) = (model E).p i (x.read (some i)) := by
  have he := congrArg (fun y : State =>
    Split.A.change i E.m (y.read (some i))) (show reflState μ x = x from hl)
  simp only [reflState, read_mapR, Split.change_mapPt] at he
  exact ⟨congrArg (fun z => z.1.2) he, congrArg (fun z => z.2.2) he⟩

private lemma sep_of_has (hl : Line μ x) (hx : OK E x) {i : Split} (hi : x.Has (some i)) :
    sep E i (config E x) =
      -(‖(model E).p i (x.read (some i))‖ ^ 2) • cart.symm ((model E).q i (x.read (some i))) := by
  apply cart.injective
  rw [h.cart_sep_config, map_smul, cart.apply_symm_apply, hx.phys_of_has h.valid hi,
    RegSys.q, h.valid.proj_invert]
  exact invert_line (mirror_chart hl i).1 (mirror_chart hl i).2

omit h in
private lemma arrow_aux {y q : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (hq : Fixed μ q) (hn : q ≠ 0) (hy : y = (-s) • q) :
    Fixed μ (y - t • q) ∧ y - t • q ≠ 0 ∧
      ∃ a : ℝ, 0 ≤ a ∧ y = a • (y - t • q) := by
  rw [hy, ← sub_smul, show -s - t = -(s + t) by vector]
  have hp := add_pos_of_nonneg_of_pos hs ht
  refine ⟨hq.smul _, smul_ne_zero (neg_ne_zero.mpr hp.ne') hn, s / (s + t), div_nonneg hs hp.le, ?_⟩
  vector [hp]

private lemma arrow_info (hl : Line μ x) (hx : OK E x) (i) :
    Fixed μ (arrow E i x) ∧ arrow E i x ≠ 0 ∧
      ∃ a : ℝ, 0 ≤ a ∧ sep E i (config E x) = a • arrow E i x := by
  by_cases hi : x.Has (some i)
  · have ht : 0 < x.wt (some i) := hi
    have hw : cart.symm ((model E).q i (x (some i)).2) =
        x.wt (some i) • cart.symm ((model E).q i (x.read (some i))) := by
      rw [RegPoint.read, RegSys.q, RegSys.q, map_smul, Prod.smul_fst, map_smul,
        smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    rw [arrow, hw]
    apply arrow_aux (sq_nonneg _) ht (Fixed.cart' (mirror_chart hl i).1) _ (h.sep_of_has hl hx hi)
    exact (cart.symm.injective.ne (hx.mem h.valid hi).1).trans_eq (map_zero _)
  · rw [arrow, hx.slot_zero hi, RegSys.q, Prod.snd_zero, map_zero, Prod.fst_zero, map_zero,
      sub_zero]
    refine ⟨?_, fun hn => hi ((h.contact hx i).mpr hn).1, 1, zero_le_one, (one_smul ..).symm⟩
    unfold Fixed
    rw [← h.sep_mirror, ← h.config_reflect, hl]

end Frame

/-! ## Alignment -/

def facing (E : PFrame) (u : ℂ) (i) (x) := ⟪arrow E i x, sep E i (u, 0)⟫

/-- Alignment with Euler ordering oriented by unit complex number u. -/
def Aligned (E : PFrame) (u : ℂ) (x : State) :=
  Line (u ^ 2) x ∧ ∀ i, 0 ≤ facing E u i x

private lemma fixed_inner {z w} (hz : Fixed μ z) (hw : Fixed μ w) :
    |⟪z, w⟫| = ‖z‖ * ‖w‖ := by
  unfold Fixed at hz hw
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [sq_abs, mul_pow, ← re_conj_mul, ← Complex.normSq_eq_norm_sq]
  vector [hz, hw]

private lemma fixed_self {u : ℂ} (hu : ‖u‖ = 1) : Fixed (u ^ 2) u := by
  unfold Fixed
  have he : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  vector [he]

variable {u : ℂ}

namespace Frame

variable (h : Frame E)
include h

lemma continuous_facing (u i) : ContinuousOn (facing E u i) (world E) :=
  (h.continuous_arrow i).inner continuousOn_const

private lemma fixed_sep (hu : ‖u‖ = 1) (i) : Fixed (u ^ 2) (sep E i (u, 0)) := by
  unfold Fixed
  rw [← h.sep_mirror]
  have he := fixed_self hu
  unfold Fixed at he
  simp only [mirror, he, map_zero, mul_zero]

private lemma facing_ne (hu : ‖u‖ = 1) (hl : Line (u ^ 2) x) (hx : OK E x) (i) :
    facing E u i x ≠ 0 := by
  obtain ⟨hfix, hn, -⟩ := h.arrow_info hl hx i
  rw [← abs_pos, facing, fixed_inner hfix (h.fixed_sep hu i)]
  exact mul_pos (norm_pos_iff.mpr hn) ((h.center_rot hu).1.free.pos i)

lemma compact_aligned {K : Set State} (hK : IsCompact K) (hw : K ⊆ world E) (u) :
    IsCompact {x ∈ K | Aligned E u x} := by
  have hc : ContinuousOn (fun x i => facing E u i x) K :=
    continuousOn_pi.mpr fun i => (h.continuous_facing u i).mono hw
  have he : {x ∈ K | Aligned E u x} =
      (K ∩ (fun x i => facing E u i x) ⁻¹' Ici 0) ∩ {x | Line (u ^ 2) x} := by
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  rw [he]
  exact (hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
    inter_subset_left).inter_right (closed_line _)

lemma aligned_connected (hu : ‖u‖ = 1) {S : Set State} (hc : IsPreconnected S)
    (hw : S ⊆ world E) (hl : ∀ z ∈ S, Line (u ^ 2) z) (hx : x ∈ S) (hy : y ∈ S)
    (ha : Aligned E u y) : Aligned E u x := by
  refine ⟨hl x hx, fun i => ?_⟩
  by_contra! hn
  obtain ⟨z, hz, he⟩ := hc.intermediate_value hx hy ((h.continuous_facing u i).mono hw)
    ⟨hn.le, ha.2 i⟩
  exact h.facing_ne hu (hl z hz) (hw hz) i he

lemma aligned_unscale (hu : ‖u‖ = 1) (hx : OK E x) (hσ : 0 < σ)
    (ha : Aligned E u (dil E σ x)) : Aligned E u x := by
  have hl := (h.line_dil hσ).mp ha.1
  have hc : ContinuousOn (fun s => dil E s x) (Ioi 0) := fun s hs =>
    ((h.continuous_dil hs).clm_apply continuousAt_const).continuousWithinAt
  apply h.aligned_connected hu (isPreconnected_Ioi.image _ hc)
    (by rintro _ ⟨s, hs, rfl⟩; exact h.dil_ok hs hx)
    (by rintro _ ⟨s, hs, rfl⟩; exact (h.line_dil hs).mpr hl)
    ⟨1, mem_Ioi.mpr zero_lt_one, h.dil_one hx⟩ ⟨σ, hσ, rfl⟩ ha

lemma aligned_pass (hu : ‖u‖ = 1) (l : Leg E x t)
    (ha : Aligned E u (orbit E x t)) : Aligned E u x := by
  have hμ : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hl := h.line_pass hμ (orbit_pass l.end_mem).symm ha.1
  apply h.aligned_connected hu (isPreconnected_Icc.image _ (h.continuous_orbit.mono l.times))
    (by rintro _ ⟨s, hs, rfl⟩; exact l.ok hs)
    (by rintro _ ⟨s, hs, rfl⟩; exact h.line_pass hμ (orbit_pass (l.times hs)) hl)
    ⟨0, left_mem_Icc.mpr l.nonneg, l.zero⟩ ⟨t, right_mem_Icc.mpr l.nonneg, rfl⟩ ha

private lemma shape_arrow (hx : OK E x) (hl : Line μ x) (i) :
    ∃ a : ℝ, 0 ≤ a ∧ sep E i (shape E x) = a • arrow E i x := by
  obtain ⟨a, ha, he⟩ := (h.arrow_info hl hx i).2.2
  rw [shape, map_smul, he, smul_smul]
  exact ⟨_, mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ha, rfl⟩

lemma aligned_min (hu : ‖u‖ = 1) (ha : Aligned E u x) (hx : OK E x) (ho : x.Ordinary) :
    E.U ≤ pot E (shape E x) := by
  obtain ⟨hc, he⟩ := h.center_rot hu
  rw [← he]
  apply h.pot_min_aligned hc ((h.free_shape hx).mpr ho) (h.unit_shape hx)
  intro i
  obtain ⟨a, h0, he⟩ := h.shape_arrow hx ha.1 i
  rw [he, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0, mul_assoc,
    ← fixed_inner (h.arrow_info ha.1 hx i).1 (h.fixed_sep hu i)]
  rw [abs_of_nonneg (show 0 ≤ ⟪arrow E i x, sep E i (u, 0)⟫ from ha.2 i)]

lemma aligned_near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ {x : State}, OK E x → Collinear x →
    ∀ {a : ℝ}, 0 < a → ∀ {u : ℂ}, ‖u‖ = 1 → shape E x = a • u • ((1, z) : Z) →
      Aligned E u x := by
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, 0 < ⟪sep E i (1, z), sep E i (1, 0)⟫ := by
    rw [eventually_all]
    intro i
    have ht : Continuous (fun z => ⟪sep E i (1, z), sep E i (1, 0)⟫) :=
      ((sep E i).continuous.comp (continuous_const.prodMk continuous_id')).inner continuous_const
    exact ht.continuousAt.eventually (lt_mem_nhds (real_inner_self_pos.mpr (h.center.1.free i)))
  filter_upwards [hn] with z hn
  rintro x hx ⟨μ, hμ, hl⟩ a ha u hu hq
  have hu' : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have he : μ = u ^ 2 := by
    have hm := congrArg Prod.fst (h.mirror_shape hμ hl)
    simp only [hq, mirror, Prod.smul_fst, smul_eq_mul, mul_one] at hm
    vector [hm, hu', ha]
  refine ⟨he ▸ hl, fun i => ?_⟩
  have hp : 0 < ⟪sep E i (shape E x), sep E i (u, 0)⟫ := by
    have hr (p q : ℂ) : ⟪u * p, u * q⟫ = ⟪p, q⟫ := by
      rw [← re_conj_mul, ← re_conj_mul]
      vector [hu']
    rw [hq, show (u, 0) = u • ((1, 0) : Z) by simp, map_smul, real_inner_smul_left,
      sep_cmul, sep_cmul, hr]
    exact mul_pos ha (hn i)
  obtain ⟨b, hb, he⟩ := h.shape_arrow hx hl i
  rw [he, real_inner_smul_left] at hp
  exact (pos_of_mul_pos_right hp hb).le

lemma aligned_axis (hx : OK E x) (hc : Collinear x)
    (hu : ‖u‖ = 1) (he : shape E x = (u, 0)) : Aligned E u x :=
  h.aligned_near.self_of_nhds hx hc zero_lt_one hu (by rw [he]; simp)

end Frame

/-! ## Rotation and the Gram observable -/

def phase (θ : ℝ) := Complex.exp (θ * Complex.I)
lemma norm_phase (θ) : ‖phase θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

def rotateState (θ : ℝ) := mapR (azimuth 2 θ)

def angle (L E : PFrame) (x) := test L E (shape E x)

variable {L : PFrame}

lemma phase_exists (hu : ‖u‖ = 1) : ∃ θ, phase θ = u := by
  refine ⟨Complex.arg u, ?_⟩
  simpa only [phase, hu, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I u

lemma config_rot (E : PFrame) (θ x) :
    config E (rotateState θ x) = phase θ • config E x := by
  rw [config, model, rotateState, phys_mapR, mapPt_apply, E.pull_azimuth]
  rfl

lemma vel_rot (E : PFrame) (θ x) :
    vel E (rotateState θ x) = phase θ • vel E x := by
  rw [vel, model, rotateState, phys_mapR, mapPt_apply, E.pull_azimuth]
  rfl

lemma ρ_rot (E : PFrame) (θ x) : ρ E (rotateState θ x) = ρ E x := by
  rw [ρ, config_rot, inertia_cmul, norm_phase, one_pow, one_mul, ρ]

lemma shape_rot (E : PFrame) (θ x) :
    shape E (rotateState θ x) = phase θ • shape E x := by
  rw [shape, ρ_rot, config_rot, smul_comm, shape]

lemma speed_rot (E : PFrame) (θ x) :
    speed E (rotateState θ x) = phase θ • speed E x := by
  rw [speed, ρ_rot, vel_rot, smul_comm, speed]

lemma v_rot (E : PFrame) (θ x) : v E (rotateState θ x) = v E x := by
  rw [v, shape_rot, speed_rot, dot, smul_herm, herm_smul, ← mul_assoc, Complex.conj_mul',
    norm_phase, Complex.ofReal_one, one_pow, one_mul, v, dot]

lemma angle_rot (L E : PFrame) (θ x) : angle L E (rotateState θ x) = angle L E x := by
  rw [angle, shape_rot, phase, test_cmul _ _ (Complex.exp_ne_zero _), angle]

namespace Frame

variable (h : Frame E)
include h

lemma continuous_angle (L) : ContinuousOn (angle L E) (world E) := fun x hx =>
  (analytic_test L E (ne_of_eq_of_ne (h.unit_shape hx) one_ne_zero)).continuousAt.tendsto.comp
    (h.continuous_shape x hx)

lemma angle_dil (L) (hσ : 0 < σ) (x) : angle L E (dil E σ x) = angle L E x := by
  rw [angle, h.shape_dil hσ, angle]

lemma ok_rot (hx : OK E x) (θ) : OK E (rotateState θ x) := by
  have hn (z) : ‖azimuth 2 θ z‖ = ‖z‖ := by
    rw [azimuth_eq_cmul, norm_cmul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (good_mapR h.pos hn).mpr hx

lemma hop (L) {δ} (hp : Hop E.m 0 x y δ) (ht : 0 < δ.1) :
    v E x ≤ v E y ∧ (v E x = v E y → angle L E x = angle L E y) := by
  have l : Leg E x δ.1 := ⟨h, ht.le, ⟨_, hp⟩⟩
  have he : orbit E x δ.1 = rotateState δ.2 y := h.orbit_eq hp
  rw [← v_rot E δ.2 y, ← angle_rot L E δ.2 y, ← he]
  refine ⟨l.v_le, fun hv => ?_⟩
  rw [angle, angle, l.shape_eq ht hv (right_mem_Icc.mpr ht.le)]

end Frame

lemma Duo.angle_ne (d : Duo L E) (hx : OK E x) (hv : L.b < v E x) : angle L E x ≠ 0 := by
  intro he
  unfold angle at he
  obtain ⟨hf, -, hl, -⟩ := d.gate (d.frame.unit_shape hx) (by rw [he]; exact le_rfl)
    (by rw [he]; rfl)
  have ho := (d.frame.free_shape hx).mp hf
  have hp := hl (by rw [he]; rfl)
  est [d.frame.v_sq hx ho, hp, hv, d.lag.b_pos, d.lag.b_sq]

lemma Duo.angle_gate (d : Duo L E) (hx : OK E x)
    (he : angle L E x = ‖angle L E x‖) :
    x.Ordinary ∧ v E x ≤ E.b ∧
      (Collinear x → ∃ u : ℂ, ‖u‖ = 1 ∧ shape E x = (u, 0)) := by
  unfold angle at he
  obtain ⟨hf, hp, -, hu⟩ := d.gate (d.frame.unit_shape hx)
    (by rw [he, Complex.ofReal_re]; exact norm_nonneg _) (by rw [he, Complex.ofReal_im])
  have ho := (d.frame.free_shape hx).mp hf
  refine ⟨ho, ?_, fun hc => hu (d.frame.area_zero hc)⟩
  est [d.frame.v_sq hx ho, hp, d.frame.toGood.b_pos, d.frame.toGood.b_sq]

/-! ## Observations on the cuts -/

def slice (o : PFrame) (r : ℝ) (z : W) := o.slice .future r 0 (0, z)

structure SliceInfo (E o : PFrame) (r : ℝ) (z : W) (x : State) : Prop where
  ok : OK E x
  spin : regJ x = 0
  radius : ρ E x = r * factor z
  shape_eq : shape E x = (factor z ^ 2)⁻¹ • E.pull (o.push (1, z.w))
  speed_eq : speed E x = factor z • E.pull (o.push (o.vel .future 0 0 z, z.p))
  v_eq : v E x = vr o z

namespace Frame

variable {o : PFrame} {r : ℝ} {z : W}
variable (h : Frame E)
include h

lemma dot_pull_push (ho : o.Good) (p q) :
    dot (E.pull (o.push p)) (E.pull (o.push q)) = dot p q := by
  rw [← h.pairing, h.un.push_pull, h.un.push_pull, ho.central.unitary.pairing_push,
    dot, re_herm]

lemma slice_info (ho : o.Good) (hm : o.m = E.m) (hz : o.On r 0 0 z) :
    SliceInfo E o r z (slice o r z) := by
  let x := slice o r z
  change SliceInfo _ _ _ _ x
  have hp := ho.central.pos
  have hd := ho.cut_dom .future hz
  have hs : x = Split.A.ord o.m (o.cut .future r 0 0 z) := (Split.ord_A hp _).symm
  have hok : OK E x := by
    rw [OK, model, ← hm, hs]
    exact (Split.A.good_ord hp).mpr ⟨hd, ho.cut_H .future hz⟩
  have hj : regJ x = 0 := by
    rw [hs, Split.regJ_ord _ hp hd]
    refine PiLp.ext fun i => ?_
    rw [show i = 0 from @Subsingleton.elim (Fin 1) _ _ _]
    exact ho.cut_J .future hz
  have hphys : (model E).phys x = o.cut .future r 0 0 z :=
    (RegSys.phys_of_ordinary _ (ho.ordinary .future hz)).trans (ho.read .future hz)
  have hq : config E x = r ^ 2 • E.pull (o.push (1, z.w)) := by
    rw [config, hphys, PFrame.cut, map_smul]
  have hv : Global.vel E x = r⁻¹ • E.pull (o.push (o.vel .future 0 0 z, z.p)) := by
    rw [Global.vel, hphys, PFrame.cut, map_smul, zero_mul, zero_div]
  have hr : ρ E x = r * factor z := by
    rw [ρ, hq, inertia_smul, inertia, h.dot_pull_push ho, ← inertia, inertia_eq,
      norm_one, one_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.pos.le]
    rfl
  refine ⟨hok, hj, hr, ?_, ?_, ?_⟩
  · rw [shape, hr, hq, smul_smul,
      show ((r * factor z) ^ 2)⁻¹ * r ^ 2 = (factor z ^ 2)⁻¹ by vector [hz.pos]]
  · rw [speed, hr, hv, smul_smul, mul_right_comm, mul_inv_cancel₀ hz.pos.ne', one_mul]
  · rw [v_eq, hr, hq, hv, dot_smul, dot_comm, dot_smul, dot_comm, h.dot_pull_push ho,
      dot, herm, map_one, one_mul, Complex.add_re, vr]
    vector [hz.pos]

omit h in
lemma near_slice (ho : o.Good) : ∀ᶠ z in 𝓝 0, o.On 1 0 0 z := by
  have ht : Continuous (fun z : W => ((1 : ℝ), (0 : ℝ), (0 : ℝ), z)) :=
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id'))
  exact ht.continuousAt.eventually (ho.eventually_on (ho.on_zero zero_lt_one))

lemma v_obs (ho : o.Good) (hm : o.m = E.m) (hz : o.On r 0 0 z) (θ) :
    v E (obs o r z θ) = vr o z :=
  (v_rot E θ _).trans (h.slice_info ho hm hz).v_eq

lemma angle_obs (L) (ho : o.Good) (hm : o.m = E.m) (hz : o.On r 0 0 z) (θ) :
    angle L E (obs o r z θ) = test L E (E.pull (o.push (1, z.w))) := by
  change angle L E (rotateState θ (slice o r z)) = _
  rw [angle_rot, angle, (h.slice_info ho hm hz).shape_eq,
    test_smul _ _ (inv_ne_zero (pow_ne_zero _ (factor_pos z).ne'))]

lemma shape_obs (hz : E.On r 0 0 z) (θ) :
    shape E (obs E r z θ) = (factor z ^ 2)⁻¹ • phase θ • ((1, z.w) : Z) := by
  change shape E (rotateState θ (slice E r z)) = _
  rw [shape_rot, (h.slice_info h.toGood rfl hz).shape_eq, h.un.pull_push, smul_comm]

lemma speed_obs (hz : E.On r 0 0 z) (θ) :
    speed E (obs E r z θ) = factor z • phase θ • (E.vel .future 0 0 z, z.p) := by
  change speed E (rotateState θ (slice E r z)) = _
  rw [speed_rot, (h.slice_info h.toGood rfl hz).speed_eq, h.un.pull_push, smul_comm]

omit h in
private lemma mirror_im (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) {q : Z}
    (hm : mirror (u ^ 2) (a • u • q) = a • u • q) : q.2.im = 0 := by
  have he : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have hp := congrArg Prod.snd hm
  simp only [mirror, Prod.smul_snd, smul_eq_mul] at hp
  vector [hp, he, ha]

lemma near_obs : ∀ᶠ z in 𝓝 (0 : W), vr E z < E.b + 1 ∧
    ∀ {r}, E.On r 0 0 z → ∀ θ, OK E (obs E r z θ) → Collinear (obs E r z θ) →
      Aligned E (phase θ) (obs E r z θ) ∧ z.1 = 0 := by
  have hw : Tendsto W.w (𝓝 0) (𝓝 0) := W.wL.continuous.continuousAt
  filter_upwards [(vr_tendsto h.toGood).eventually (gt_mem_nhds (lt_add_one _)),
    hw.eventually h.aligned_near] with z hv hn
  refine ⟨hv, fun {r} hz θ hx hc => ?_⟩
  have hu := norm_phase θ
  have hf := inv_pos.mpr (pow_pos (factor_pos z) 2)
  have ha := hn hx hc hf hu (h.shape_obs hz θ)
  have hμ : ‖phase θ ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hq := h.mirror_shape hμ ha.1
  have hp := h.mirror_speed hμ ha.1
  rw [h.shape_obs hz] at hq
  rw [h.speed_obs hz] at hp
  exact ⟨ha, Prod.ext (mirror_im hu hf hq) (mirror_im hu (factor_pos z) hp)⟩

lemma axis_obs (hx : OK E x) (ho : x.Ordinary)
    (hu : ‖u‖ = 1) (hq : shape E x = (u, 0))
    (hv : v E x = E.b) (hs : site E x = r ^ 3) :
    ∃ θ, x = obs E r 0 θ := by
  have hw : w E x = 0 := by
    by_contra hn
    apply (inertia_pos hn).ne'
    rw [h.w_sq hx, h.energy_shape hx ho, hq, (h.center_rot hu).2, hv, h.toGood.b_sq, sub_self]
  have hr : ρ E x = r := (show Odd 3 from ⟨1, rfl⟩).pow_injective hs
  have hz := h.toGood.on_zero (hr ▸ h.ρ_pos hx : 0 < r)
  have hi := h.slice_info h.toGood rfl hz
  obtain ⟨θ, rfl⟩ := phase_exists hu
  refine ⟨θ, h.ext hx ho (show OK E (obs E r 0 θ) from h.ok_rot hi.ok θ) ?_ ?_ ?_⟩
  · change ρ E x = ρ E (rotateState θ (slice E r 0))
    rw [hr, ρ_rot, hi.radius, factor_zero, mul_one]
  · simp [h.shape_obs hz, hq, factor_zero]
  · rw [w, sub_eq_zero] at hw
    simp only [h.speed_obs hz, hw, hv, hq, factor_zero, vel_zero, W.p_zero,
      one_smul, Prod.smul_mk, smul_eq_mul, Complex.real_smul]
    vector

end Frame

end OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global
