module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Single-charge palette

Proof of the basic interface for echo palettes. See ADS qecho.
On the geometric side we need to understand through-width, especially
at core and rim points where it can be anisotropic even in box units.
The analytic side uses local box-frequency testing. See section
“Hue and through-width” here for how to reconcile the through-discs
with a single isotropic rate.

* Widths: rate bounds and stability of discs
* Sampling in boxes: frequency bounds and width
* Hue and through-width; time rule
* Trace on the wall
* Algebraic and limit operations
* Assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
## Width geometry for the echo palette

We prove stability of the rates on their respective through-discs.
The widths in this part of the argument are all expressed using
real exponents; `a` will often mean the exact price of the relevant
strip width.
-/

section
namespace Plan

open ZoomCalc Wave Rays

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k a : ℝ} {x y : KESU}

/-! ### Core -/

theorem coreWidth_none (hc : P.heat = none) (x : KESU) :
    P.coreWidth x = mon P.p * P.s.L x.1 := by
  rw [coreWidth, hc]
  rfl

theorem coreWidth_inner {j} (hc : P.heat = some j)
    (ht : ExactPrice a (P.s.L x.1)) (hx : High (j+a) (Rays.s x)) :
    P.coreWidth x = mon j * P.s.L x.1 := by
  rw [coreWidth, hc]
  exact ite_eq_left (((ExactPrice.mon j).mul ht).div_high_zero_iff.mpr hx)

theorem coreWidth_outer {j} (hc : P.heat = some j)
    (ht : ExactPrice a (P.s.L x.1)) (hx : Low (j+a) (Rays.s x)) :
    P.coreWidth x = mon P.p * Rays.s x := by
  rw [coreWidth, hc]
  exact ite_eq_right (((ExactPrice.mon j).mul ht).div_low_zero_iff.mpr hx)

namespace Valid

variable (h : P.Valid k)
include h

theorem coreWidth_pos (x) : 0 < P.coreWidth x := by
  cases e : P.heat with
  | none =>
    rw [coreWidth_none e]
    exact mul_pos (mon_pos _) (h.width.pos _)
  | some j =>
    obtain ⟨a, ht⟩ := h.width.exactAt x.1
    by_cases hs : High (j+a) (Rays.s x)
    · rw [coreWidth_inner e ht hs]
      exact mul_pos (mon_pos _) (h.width.pos _)
    · rw [coreWidth_outer e ht hs]
      exact mul_pos (mon_pos _) ((s_nonneg x).lt_of_ne (Low.ne_zero hs).symm)

section

variable (hc : Core P.s.L x)
include hc

theorem core_rate' : ExactPrice (P.rate x) (P.coreWidth x / P.s.L x.1) := by
  rw [rate, ite_eq_left hc]
  exact Classical.epsilon_spec
    (exists_exact (div_ne_zero (h.coreWidth_pos x).ne' (h.width.ne _)))

theorem core_scale (ht : ExactPrice a (P.s.L x.1)) :
    ExactPrice (P.rate x + a) (P.coreWidth x) :=
  ht.div_exact_iff.mp (h.core_rate' hc)

theorem rate_cold (hj : P.heat = none) : P.rate x = P.p := by
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  apply add_right_cancel
  apply (h.core_scale hc ht).uniq
  rw [coreWidth_none hj]
  exact (ExactPrice.mon _).mul ht

variable {j : ℝ}

theorem rate_inner (hj : P.heat = some j)
    (ht : ExactPrice a (P.s.L x.1)) (hs : High (j+a) (Rays.s x)) :
    P.rate x = j := by
  apply add_right_cancel
  apply (h.core_scale hc ht).uniq
  rw [coreWidth_inner hj ht hs]
  exact (ExactPrice.mon _).mul ht

theorem rate_outer (hj : P.heat = some j)
    (ht : ExactPrice a (P.s.L x.1)) (hs : Low (j+a) (Rays.s x))
    {b} (hb : ExactPrice b (Rays.s x)) :
    P.rate x + a = P.p + b := by
  apply (h.core_scale hc ht).uniq
  rw [coreWidth_outer hj ht hs]
  exact (ExactPrice.mon _).mul hb

/-- Spatial width at a core point is at least (tier factor times
radius), even when hot. -/
theorem price_s_rate (ht : ExactPrice a (P.s.L x.1)) :
    Price (P.rate x + a - P.p) (Rays.s x) := by
  cases hj : P.heat with
  | none =>
    rw [h.rate_cold hc hj, add_sub_cancel_left]
    exact (hc.high_s ht).price
  | some j =>
    by_cases hs : High (j+a) (Rays.s x)
    · rw [h.rate_inner hc hj ht hs]
      exact hs.price.mono (sub_le_self _ h.pos.le)
    · obtain ⟨_, hb⟩ := exists_exact (Low.ne_zero hs)
      rw [h.rate_outer hc hj ht hs hb, add_sub_cancel_left]
      exact hb.price

theorem core_range : P.p ≤ P.rate x ∧ P.rate x ≤ 17 := by
  cases hj : P.heat with
  | none =>
    rw [h.rate_cold hc hj]
    exact ⟨le_rfl, h.tier.2.trans (by norm_num)⟩
  | some j =>
    obtain ⟨a, ht⟩ := h.width.exactAt x.1
    obtain ⟨hj₁, hj₂⟩ := h.heat j hj
    by_cases hs : High (j+a) (Rays.s x)
    · rw [h.rate_inner hc hj ht hs]
      exact ⟨hj₁, hj₂.trans (by norm_num)⟩
    · obtain ⟨_, hb⟩ := exists_exact (Low.ne_zero hs)
      constructor
      · linarith only [h.rate_outer hc hj ht hs hb, hb.high_iff.mp (hc.high_s ht)]
      · linarith only [h.rate_outer hc hj ht hs hb, h.tier.2, hb.price.le hs, hj₂]

theorem mem_coreDisc_iff (ht : ExactPrice a (P.s.L x.1)) :
    y ∈ P.coreDisc x ↔ y ∈ KESU.half ∧
      y.1 ∈ disc (P.p+a) x.1 ∧ y.2.1 ∈ disc (P.rate x + a) x.2.1 := by
  rw [coreDisc, Set.mem_ofPred_eq, ht.div_high_iff,
    (h.core_scale hc ht).inv_smul_high_zero_iff]
  rfl

theorem coreDisc_strict' : P.coreDisc x ⊆ Box.strict P.s.L P.p x := by
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  intro y hy
  rw [Box.strict_core_iff hc, ht.div_high_iff, ht.inv_smul_high_iff]
  obtain ⟨-, hu, hv⟩ := (h.mem_coreDisc_iff hc ht).mp hy
  exact ⟨hu, High.mono hv (by gcongr; exact (h.core_range hc).1)⟩

theorem coreDisc_adj (hy : y ∈ P.coreDisc x) : Adj P.s.L P.p x y :=
  Box.strict_adj (h.coreDisc_strict' hc hy)

theorem isoDisc_core' : P.isoDisc x ⊆ P.coreDisc x := by
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  rintro y ⟨hy, hg⟩
  rw [Box.strict_core_iff hc, ht.div_high_iff, ht.inv_smul_high_iff] at hy
  exact (h.mem_coreDisc_iff hc ht).mpr
    ⟨hg, hy.1.mono (by gcongr; exact (h.core_range hc).1), hy.2⟩

theorem core_rate_eq' (hy : y ∈ P.coreDisc x) : P.rate y = P.rate x := by
  have e := h.coreDisc_adj hc hy
  have hc' := e.core_right h.width h.pos hc
  cases hj : P.heat with
  | none => rw [h.rate_cold hc hj, h.rate_cold hc' hj]
  | some j =>
    obtain ⟨a, ht⟩ := h.width.exactAt x.1
    have ht' := e.exact_core h.width h.pos hc ht
    have hδ : High (P.rate x + a) (Rays.s y - Rays.s x) :=
      let ⟨_, hr, hv⟩ := ((h.mem_coreDisc_iff hc ht).mp hy).2.2
      ⟨_, hr, price_s_sub hv.chi_sub⟩
    by_cases hs : High (j+a) (Rays.s x)
    · rw [h.rate_inner hc hj ht hs] at hδ ⊢
      exact h.rate_inner hc' hj ht' (hs.also hδ)
    · obtain ⟨_, hb⟩ := exists_exact (Low.ne_zero hs)
      rw [h.rate_outer hc hj ht hs hb] at hδ
      have hb' := hb.also (hδ.mono (le_add_of_nonneg_left h.pos.le))
      have hs' := hb'.low_iff.mpr (hb.price.le hs)
      exact add_right_cancel ((h.rate_outer hc' hj ht' hs' hb').trans
        (h.rate_outer hc hj ht hs hb).symm)

theorem coreDisc_eq' (hy : y ∈ P.coreDisc x) : P.coreDisc y = P.coreDisc x := by
  have e := h.coreDisc_adj hc hy
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  have hc' := e.core_right h.width h.pos hc
  have ht' := e.exact_core h.width h.pos hc ht
  obtain ⟨-, hu, hv⟩ := (h.mem_coreDisc_iff hc ht).mp hy
  apply Set.ext; intro z
  rw [h.mem_coreDisc_iff hc ht, h.mem_coreDisc_iff hc' ht',
    h.core_rate_eq' hc hy, disc_eq hu, disc_eq hv]

end

/-! ### Rim -/

theorem tier_aux : P.p < 1.2 ∧ 1.2 < 2*P.p ∧ 2*P.p < 17 := by
  obtain ⟨hp, hp'⟩ := h.tier
  constructor
  · exact hp'.trans_lt (by norm_num)
  · constructor <;> linarith only [hp, hp']

theorem rimDepth_pos (hx : x ∈ KESU.half) : 0 < P.rimDepth x := by
  unfold rimDepth
  split
  · exact mul_pos (mon_pos _) (h.width.pos _)
  · exact add_pos_of_nonneg_of_pos hx (mul_pos (mon_pos _) (h.width.pos _))

section

variable (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
include hx hr

theorem rim_rate' : ExactPrice (P.rate x) (P.rimDepth x / P.s.L (mid x)) := by
  rw [rate, ite_eq_right (hr.not_core h.width h.pos), ite_eq_left hr]
  exact Classical.epsilon_spec
    (exists_exact (div_ne_zero (h.rimDepth_pos hx).ne' (h.width.ne _)))

theorem rim_scale (hm : ExactPrice a (P.s.L (mid x))) :
    ExactPrice (P.rate x + a) (P.rimDepth x) :=
  hm.div_exact_iff.mp (h.rim_rate' hx hr)

theorem rate_hit (hi : ∃ i, Hit P x i) : P.rate x = 2*P.p := by
  obtain ⟨_, hm⟩ := h.width.exactAt (mid x)
  apply add_right_cancel
  apply (h.rim_scale hx hr hm).uniq
  rw [rimDepth_hit hi]
  exact (ExactPrice.mon _).mul hm

theorem rate_miss (hi : ¬ ∃ i, Hit P x i)
    (hm : ExactPrice a (P.s.L (mid x))) {q : ℝ} :
    q ≤ P.rate x + a ↔ Price q (KESU.z x) ∧ q ≤ 1.2 + a := by
  have hg := (ExactPrice.mon 1.2).mul hm
  have h0 := (mul_pos (mon_pos 1.2) (h.width.pos (mid x))).le
  rw [← (h.rim_scale hx hr hm).price_iff, rimDepth_miss hi, ← hg.price_iff]
  exact ⟨fun hz => ⟨hz.of_le hx (le_add_of_nonneg_right h0),
    hz.of_le h0 (le_add_of_nonneg_left hx)⟩, fun hz => hz.1.add hz.2⟩

theorem rate_le_miss (hi : ¬ ∃ i, Hit P x i) : P.rate x ≤ 1.2 :=
  let ⟨_, hm⟩ := h.width.exactAt (mid x)
  le_of_add_le_add_right ((h.rate_miss hx hr hi hm).mp le_rfl).2

theorem rim_range : P.rimWidth x ≤ P.rate x ∧ P.rate x ≤ 2*P.p := by
  by_cases hi : ∃ i, Hit P x i
  · rw [rimWidth_hit hi, h.rate_hit hx hr hi]
    exact ⟨le_rfl, le_rfl⟩
  · obtain ⟨_, hm⟩ := h.width.exactAt (mid x)
    rw [rimWidth_miss hi]
    exact ⟨le_of_add_le_add_right ((h.rate_miss hx hr hi hm).mpr
      ⟨hr.price_z hm, add_le_add h.tier_aux.1.le le_rfl⟩),
      (h.rate_le_miss hx hr hi).trans h.tier_aux.2.1.le⟩

theorem mem_rimDisc_iff (hm : ExactPrice a (P.s.L (mid x))) :
    y ∈ P.rimDisc x ↔ y ∈ KESU.half ∧ y.1 ∈ disc (P.rimWidth x + a) x.1 ∧
      n y ∈ disc (P.rimWidth x) (n x) ∧ χ y ∈ disc (P.rate x + a) (χ x) := by
  rw [rimDisc, Set.mem_ofPred_eq, hm.div_high_iff, (h.rim_scale hx hr hm).div_high_zero_iff]
  rfl

theorem rimDisc_strict' : P.rimDisc x ⊆ Box.strict P.s.L (P.rimWidth x) x := by
  obtain ⟨_, hm⟩ := h.width.exactAt (mid x)
  intro y hy
  obtain ⟨-, ht, hn, hv⟩ := (h.mem_rimDisc_iff hx hr hm).mp hy
  rw [Box.strict_rim_iff h.width h.pos hr, hm.div_high_iff, hm.div_high_iff]
  exact ⟨ht, High.mono hv (add_le_add (h.rim_range hx hr).1 le_rfl), hn⟩

theorem rimDisc_adj (hy : y ∈ P.rimDisc x) : Adj P.s.L P.p x y :=
  Box.strict_adj (Box.strict_mono (h.rimWidth_lower _) (h.rimDisc_strict' hx hr hy))

theorem isoDisc_rim' : P.isoDisc x ⊆ P.rimDisc x := by
  obtain ⟨_, hm⟩ := h.width.exactAt (mid x)
  rintro y ⟨hy, hg⟩
  rw [Box.strict_rim_iff h.width h.pos hr, hm.div_high_iff, hm.div_high_iff] at hy
  have hw := (h.rim_range hx hr).1
  exact (h.mem_rimDisc_iff hx hr hm).mpr
    ⟨hg, hy.1.mono (add_le_add hw le_rfl), hy.2.2.mono hw, hy.2.1⟩

end

theorem rate_upper' (hx : x ∈ KESU.half) : P.rate x ≤ 17 := by
  by_cases hc : Core P.s.L x
  · exact (h.core_range hc).2
  refine le_trans ?_ h.tier_aux.2.2.le
  by_cases hr : Rim P.s.L P.p x
  · exact (h.rim_range hx hr).2
  rw [rate_polar hc hr]
  exact h.rimWidth_upper x

variable [Rays.Theory]

theorem rimWidth_le_rate' (hx : x ∈ KESU.half) : P.rimWidth x ≤ P.rate x := by
  by_cases hc : Core P.s.L x
  · have hi : ¬ ∃ i, Hit P x i := fun ⟨_, e⟩ => e.not_core h hc
    rw [rimWidth_miss hi]
    exact (h.core_range hc).1
  by_cases hr : Rim P.s.L P.p x
  · exact (h.rim_range hx hr).1
  rw [rate_polar hc hr]

theorem rate_lower' (hx : x ∈ KESU.half) : P.p ≤ P.rate x :=
  (h.rimWidth_lower x).trans (h.rimWidth_le_rate' hx)

theorem hit_eq (g : Adj P.s.L P.p x y) : (∃ i, Hit P x i) ↔ ∃ i, Hit P y i :=
  exists_congr fun _ => ⟨fun e => e.adj h g, fun e => e.adj h (g.symm h.width h.pos)⟩

theorem rimWidth_eq' (g : Adj P.s.L P.p x y) : P.rimWidth y = P.rimWidth x := by
  classical
  exact if_congr (h.hit_eq g).symm rfl rfl

theorem rim_rate_eq' (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    (hy : y ∈ P.rimDisc x) : P.rate y = P.rate x := by
  have e := h.rimDisc_adj hx hr hy
  have hr' := e.rim_right h.width h.pos hr
  by_cases hi : ∃ i, Hit P x i
  · rw [h.rate_hit hx hr hi, h.rate_hit hy.1 hr' ((h.hit_eq e).mp hi)]
  have hi' := (not_congr (h.hit_eq e)).mp hi
  obtain ⟨_, hm⟩ := h.width.exactAt (mid x)
  have hm' := e.exact_mid h.width h.pos hr hm
  apply add_right_cancel
  apply (h.rim_scale hy.1 hr' hm').uniq
  apply (h.rim_scale hx hr hm).also
  rw [rimDepth_miss hi, rimDepth_miss hi', add_sub_add_comm, ← mul_sub]
  apply High.add
  · obtain ⟨_, hp, hc⟩ := ((h.mem_rimDisc_iff hx hr hm).mp hy).2.2.2
    exact ⟨_, hp, price_z_sub hc⟩
  · apply High.mono _ (add_le_add (h.rate_le_miss hx hr hi) le_rfl)
    exact (Price.mon _).mul_high (h.width.high_sub
      ((hm.div_price_iff.mp (e.price_mid h.width h.pos hr)).high
        (lt_add_of_pos_left _ h.pos)))

theorem rimDisc_eq' (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    (hy : y ∈ P.rimDisc x) : P.rimDisc y = P.rimDisc x := by
  have e := h.rimDisc_adj hx hr hy
  obtain ⟨_, hm⟩ := h.width.exactAt (mid x)
  have hm' := e.exact_mid h.width h.pos hr hm
  have hr' := e.rim_right h.width h.pos hr
  obtain ⟨-, ht, hn, hv⟩ := (h.mem_rimDisc_iff hx hr hm).mp hy
  apply Set.ext; intro z
  rw [h.mem_rimDisc_iff hx hr hm, h.mem_rimDisc_iff hy.1 hr' hm',
    h.rimWidth_eq' e, h.rim_rate_eq' hx hr hy, disc_eq ht, disc_eq hn, disc_eq hv]

/-! ### Isotropic width -/

theorem rate_eq' (hx : x ∈ KESU.half)
    (hy : y ∈ P.isoDisc x) : P.rate y = P.rate x := by
  by_cases hc : Core P.s.L x
  · exact h.core_rate_eq' hc (h.isoDisc_core' hc hy)
  by_cases hr : Rim P.s.L P.p x
  · exact h.rim_rate_eq' hx hr (h.isoDisc_rim' hx hr hy)
  have e := Box.strict_adj (Box.strict_mono (h.rate_lower' hx) hy.1)
  rw [rate_polar hc hr, rate_polar (e.polar_right h.width h.pos hc)
    ((not_congr (e.rim_iff h.width h.pos)).mp hr), h.rimWidth_eq' e]

theorem isoDisc_eq' (hx : x ∈ KESU.half)
    (hy : y ∈ P.isoDisc x) : P.isoDisc y = P.isoDisc x := by
  unfold isoDisc
  rw [h.rate_eq' hx hy,
    Box.strict_eq h.width (h.pos.le.trans (h.rate_lower' hx)) hy.1]

end Valid

omit [Block] [Loom] in
theorem twenty_le_Jj : 20 ≤ Jj := by
  have h : ∀ n : ℕ, 5 ≤ n → (20 : ℕ) ≤ 2^n := fun _ hn =>
    le_trans (b := 2^5) (by decide) (Nat.pow_le_pow_right (by decide) hn)
  have hs := h 4096 (by decide)
  have hc : 20 ≤ ADS.c 80 :=
    hs.trans ((Slot.base_step _).le.trans (c_start (by decide)))
  unfold Jj
  exact_mod_cast hc

theorem Valid.budget (h : P.Valid k) : 200 ≤ k := by
  linarith only [twenty_le_Jj, h.lower]

variable [Rays.Theory] [Box.ChartTheory]

theorem Valid.ball_isoDisc' (h : P.Valid k) (hx : x ∈ KESU.half) :
    kBall (2*k) x ∩ KESU.half ⊆ P.isoDisc x :=
  Set.inter_subset_inter_left _
    ((kBall_anti (by linarith only [h.rate_upper' hx, h.budget])).trans
      (Box.ball_strict h.width (h.pos.le.trans (h.rate_lower' hx)) h.strip.floor))

end Plan
end

/-!
## Box sampling at a point

Local facts for working with `Saw`. Our basic regularity test says
a frequency bound is equivalent to through-width on the sampled patch
(so only tangential width, in the rim). See `saw_bound_iff`.
-/

section
namespace Box

open ZoomCalc Wave Rays

variable [Zoom]

/-- The point set sampled at `x`. -/
def tileSlice (L : K → K) (p : ℝ) (x : KESU) : Set KESU :=
  {y | Adj L p x y ∧ (Rim L p x → χ y = χ x)}

variable {L : K → K} {p : ℝ} {x y : KESU}

theorem mem_tileSlice : x ∈ tileSlice L p x :=
  ⟨.refl _, fun _ => rfl⟩

theorem z_tileSlice (hr : Rim L p x) (hy : y ∈ tileSlice L p x) :
    KESU.z y = KESU.z x := by
  rw [← cos_χ, ← cos_χ, hy.2 hr]

theorem tileSlice_wall (hx : KESU.z x = 0) :
    tileSlice L p x ⊆ {y | KESU.z y = 0} :=
  fun _ hy => (z_tileSlice (rim_of_zero hx) hy).trans hx

namespace TileSlice

omit [Zoom] in
theorem disc_tile {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A]
    {a : A} {q : ℝ} (hq : 0 ≤ q) (ha : a ∈ tile A) : disc q a ⊆ tile A :=
  fun _ hb => Price.also ha ((High.mono hb hq).price)

variable (hL : Width L) (hp : 0 < p)
include hL hp

theorem half (hx : x ∈ KESU.half) : tileSlice L p x ⊆ KESU.half := by
  intro y hy
  by_cases hr : Rim L p x
  · exact le_trans hx (z_tileSlice hr hy).ge
  · exact (hy.1.z_pos hL hp hr hx).le

variable [ChartTheory]

theorem chart_maps (hr : ¬ Rim L p x) :
    Set.MapsTo (chart L p x) (tile Patch) (tileSlice L p x) :=
  fun _ hu => ⟨adj_chart hL hp hu, fun e => (hr e).elim⟩

theorem edge_maps (hr : Rim L p x) :
    Set.MapsTo (edge L p x) (tile Vec) (tileSlice L p x) :=
  fun _ hu => ⟨adj_edge hL hp hu, fun _ => χ_edge hL hp hr hu⟩

theorem quiet_edge : Quiet (edge L p x) :=
  ⟨(chart_lens hL hp x).quiet.lifts.comp
    ((LiftsOn.const 0).pair .id) (fun _ hu => ⟨.zero, hu⟩),
   (chart_lens hL hp x).quiet.hol.comp
    ((Hol.const 0).pair .id) (fun _ hu => ⟨.zero, hu⟩)⟩

theorem edge_zero : edge L p x 0 = x :=
  (chart_lens hL hp x).zero

theorem edge_right (hr : Rim L p x) (hy : y ∈ tileSlice L p x) :
    edge L p x (inChart L p x y).2 = y := by
  have h₀ : (inChart L p x y).1 = 0 := by
    rw [inChart_rim hL hp hr]
    simp only [rimIn, hy.2 hr, sub_self, zero_div]
  rw [edge, ← h₀]
  exact (chart_lens hL hp x).right_patch hy.1

variable {u : KESU → KC}

theorem lifts_chart (hr : ¬ Rim L p x) (hu : LiftsOn u (tileSlice L p x)) :
    LiftsOn (fun a => u (chart L p x a)) (tile Patch) :=
  hu.comp (chart_lens hL hp x).quiet.lifts (chart_maps hL hp hr)

theorem lifts_edge (hr : Rim L p x) (hu : LiftsOn u (tileSlice L p x)) :
    LiftsOn (fun a => u (edge L p x a)) (tile Vec) :=
  hu.comp (quiet_edge hL hp).lifts (edge_maps hL hp hr)

theorem exists_ne {η} (h : Saw L p x u η) : ∃ y ∈ tileSlice L p x, u y ≠ 0 := by
  by_cases hr : Rim L p x
  · obtain ⟨_, ha, hu⟩ := ((saw_rim hr).mp h).2.exists_ne
    exact ⟨_, edge_maps hL hp hr ha, hu⟩
  · obtain ⟨_, ha, hu⟩ := ((saw_not_rim hr).mp h).exists_ne
    exact ⟨_, chart_maps hL hp hr ha, hu⟩

theorem congr {v : KESU → KC} {η} (h : Saw L p x u η)
    (he : Set.EqOn u v (tileSlice L p x)) : Saw L p x v η := by
  by_cases hr : Rim L p x
  · rw [saw_rim hr] at h ⊢
    exact ⟨h.1, h.2.congr (he.comp_right (edge_maps hL hp hr))⟩
  · rw [saw_not_rim hr] at h ⊢
    exact h.congr (he.comp_right (chart_maps hL hp hr))

variable [LocalTheory]

theorem exists_saw (hu : LiftsOn u (tileSlice L p x)) (hn : u x ≠ 0) :
    ∃ η, Saw L p x u η := by
  by_cases hr : Rim L p x
  · obtain ⟨η, hs⟩ := exists_wf (lifts_edge hL hp hr hu)
      (mem_tile.mpr .zero) (by rwa [edge_zero hL hp])
    exact ⟨(0, η), (saw_rim hr).mpr ⟨rfl, hs⟩⟩
  · obtain ⟨_, hs⟩ := exists_wf (lifts_chart hL hp hr hu)
      (mem_tile.mpr .zero) (by rwa [(chart_lens hL hp x).zero])
    exact ⟨_, (saw_not_rim hr).mpr hs⟩

/-! ### Sampling and width -/

theorem saw_bound_iff (hu : LiftsOn u (tileSlice L p x)) {q : ℝ} (hq : p ≤ q) :
    (∀ η, Saw L p x u η → Price (-(q-p)) η) ↔
    ∀ y ∈ tileSlice L p x, Hol u (strict L q y ∩ tileSlice L p x) := by
  have hq₀ := hp.le.trans hq
  have hs := sub_nonneg.mpr hq
  have e := chart_lens hL hp x
  have eb := e.hol_patch.mono (show tileSlice L p x ⊆ _ from fun _ hy => hy.1)
  have g {y} (hy : y ∈ tileSlice L p x) :=
    e.maps_strict hq₀ (patch_subset hp hy.1)
  by_cases hr : Rim L p x
  · have w := hol_iff_wf (lifts_edge hL hp hr hu) hs
    constructor
    · intro h y hy
      have w := w.mpr (fun v hv => (h (0,v) ((saw_rim hr).mpr ⟨rfl,hv⟩)).2)
      exact ((w _ (e.maps_patch hy.1).2).comp
        (eb.snd.mono Set.inter_subset_right) (fun _ hz => High.snd (g hy hz.1))).congr
          (fun _ hz => congrArg u (edge_right hL hp hr hz.2))
    · intro h η hη
      obtain ⟨h₁, h₂⟩ := (saw_rim hr).mp hη
      refine ⟨by rw [h₁]; exact .zero, w.mp ?_ _ h₂⟩
      intro a ha
      have i := disc_tile hs ha
      apply (h _ (edge_maps hL hp hr ha)).comp ((quiet_edge hL hp).hol.mono i)
      intro b hb
      refine ⟨?_, edge_maps hL hp hr (i hb)⟩
      apply e.maps_disc (u := (0,a)) hq₀ (tile_large hp ⟨.zero, ha⟩)
      rw [disc_prod]
      exact ⟨mem_disc_self, hb⟩
  · simp only [saw_not_rim hr]
    rw [← hol_iff_wf (lifts_chart hL hp hr hu) hs]
    constructor
    · intro w y hy
      exact ((w _ (e.maps_patch hy.1)).comp
        (eb.mono Set.inter_subset_right) (fun _ hz => g hy hz.1)).congr
          (fun _ hz => congrArg u (e.right_patch hz.2.1))
    · intro h a ha
      have i := disc_tile hs ha
      exact (h _ (chart_maps hL hp hr ha)).comp (e.quiet.hol.mono i)
        (fun _ hb => ⟨e.maps_disc hq₀ (tile_large hp ha) hb, chart_maps hL hp hr (i hb)⟩)

/-! ### Operations -/

variable {η : Patch}

open scoped ComplexConjugate in
omit hL hp [ChartTheory] in
theorem of_conj (h : Saw L p x (fun y => conj (u y)) η) :
    Saw L p x u (-η) := by
  by_cases hr : Rim L p x
  · rw [saw_rim hr] at h ⊢
    exact ⟨by rw [Prod.fst_neg, h.1, neg_zero], wf_conj_iff.mp h.2⟩
  · rw [saw_not_rim hr] at h ⊢
    exact wf_conj_iff.mp h

theorem of_mul {v : KESU → KC} (h : Saw L p x (fun y => u y * v y) η)
    (hu : LiftsOn u (tileSlice L p x)) (hv : LiftsOn v (tileSlice L p x)) :
    ∃ α β, Saw L p x u α ∧ Saw L p x v β ∧ α + β = η := by
  by_cases hr : Rim L p x
  · simp only [saw_rim hr] at h ⊢
    obtain ⟨α, β, ha, hb, g⟩ := h.2.of_mul (lifts_edge hL hp hr hu) (lifts_edge hL hp hr hv)
    exact ⟨(0, α), (0, β), ⟨rfl, ha⟩, ⟨rfl, hb⟩, Prod.ext ((zero_add _).trans h.1.symm) g⟩
  · simp only [saw_not_rim hr] at h ⊢
    exact h.of_mul (lifts_chart hL hp hr hu) (lifts_chart hL hp hr hv)

theorem of_integralZ {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
    {f : X → KESU → KC} (h : Saw L p x (fun y => ∫ᶻ b, f b y ∂μ) η)
    (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ tileSlice L p x)) :
    ∃ b ∈ μ.set, Saw L p x (f b) η := by
  by_cases hr : Rim L p x
  · rw [saw_rim hr] at h
    have hl := (quiet_edge hL hp (x := x)).lifts
    obtain ⟨_, hb, g⟩ := WF.of_integralZ (f := fun b a => f b (edge L p x a)) h.2
      (hf.comp (LiftsOn.id.fst.pair (hl.comp LiftsOn.id.snd fun _ => And.right))
        (fun _ ha => ⟨ha.1, edge_maps hL hp hr ha.2⟩))
    exact ⟨_, hb, (saw_rim hr).mpr ⟨h.1, g⟩⟩
  · simp only [saw_not_rim hr] at h ⊢
    have hl := (chart_lens hL hp x).quiet.lifts
    exact WF.of_integralZ (f := fun b a => f b (chart L p x a)) h
      (hf.comp (LiftsOn.id.fst.pair (hl.comp LiftsOn.id.snd fun _ => And.right))
        (fun _ ha => ⟨ha.1, chart_maps hL hp hr ha.2⟩))

theorem of_limit {f : ℝ → KESU → KC} (h : Saw L p x u η)
    (hf : ∀ r, LiftsOn (f r) (tileSlice L p x))
    (hg : ∀ r, ∀ y ∈ tileSlice L p x, Price r (f r y - u y)) :
    ∃ r, Saw L p x (f r) η := by
  have hu := LiftsOn.limit (fun r => ⟨_, hf r, hg r⟩)
  by_cases hr : Rim L p x
  · rw [saw_rim hr] at h
    obtain ⟨_, ⟨_, rfl⟩, g⟩ := h.2.of_approx
      (P := fun m => ∃ r, m = fun a => f r (edge L p x a)) (lifts_edge hL hp hr hu)
      (fun _ _ hs r => ⟨_, ⟨r, rfl⟩, lifts_edge hL hp hr (hf r),
        fun _ ha => hg r _ (edge_maps hL hp hr (hs ha))⟩)
    exact ⟨_, (saw_rim hr).mpr ⟨h.1, g⟩⟩
  · rw [saw_not_rim hr] at h
    obtain ⟨_, ⟨_, rfl⟩, g⟩ := h.of_approx
      (P := fun m => ∃ r, m = fun a => f r (chart L p x a)) (lifts_chart hL hp hr hu)
      (fun _ _ hs r => ⟨_, ⟨r, rfl⟩, lifts_chart hL hp hr (hf r),
        fun _ ha => hg r _ (chart_maps hL hp hr (hs ha))⟩)
    exact ⟨_, (saw_not_rim hr).mpr g⟩

end TileSlice

end Box
end

/-!
## Hue and through-width

The single-charge wavefront condition in the core can be expressed
by a neutrality rule and a through-width rule in time. To recover the
whole palette, we also need isotropic through-width in the core and at
the rim (where we don't measure normal frequencies).

To see this, we use frequency to get through-width for certain
variables, then analyticity by separate analyticity to fill in the
required rectangles.
-/

section
namespace Plan

open ZoomCalc Wave Rays Box

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ} {u : KESU → KC} {x : KESU} {ν : Phase}

namespace Valid

variable (h : P.Valid k)
include h

theorem tile_half (hx : x ∈ KESU.half) : tileSlice P.s.L P.p x ⊆ KESU.half :=
  TileSlice.half h.width h.pos hx

theorem core_not_rim (hc : Core P.s.L x) : ¬ Rim P.s.L P.p x :=
  fun hr => hr.not_core h.width h.pos hc

variable [ChartTheory]

theorem paletteLens (x) : Lens P.s.L P.p x (chart P.s.L P.p x) (inChart P.s.L P.p x) :=
  chart_lens h.width h.pos x

variable [LocalTheory]

theorem exists_saw_half (hl : LiftsOn u KESU.half) (hx : x ∈ KESU.half)
    (hn : u x ≠ 0) : ∃ η, Saw P.s.L P.p x u η :=
  TileSlice.exists_saw h.width h.pos (hl.mono (h.tile_half hx)) hn

/-! ### Time rule -/

theorem core_saw_iff (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) (hc : Core P.s.L x) :
    (∀ η, Saw P.s.L P.p x u η → Price 0 η.1) ↔
      ∀ a : Patch, a ∈ tile Patch →
        let y := chart P.s.L P.p x a
        Arc (fun t => u (y.1 + spanAt P.s.L P.p x.1 * t, y.2)) := by
  have hr := h.core_not_rim hc
  have hh := arc_iff_wf (TileSlice.lifts_chart h.width h.pos hr
    (hl.mono (h.tile_half hx))) (v := (1,0)) ⟨.one, .zero⟩
  simp only [pairZ_prod, pairZ_k, pairZ_zero_right, mul_one, add_zero] at hh
  simp only [saw_not_rim hr]
  rw [← hh, chart_core hc]
  simp only [cartMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_one, smul_zero, add_zero, mul_add, ← add_assoc]

end Valid

section

variable [ChartTheory] [LocalTheory]

theorem Hue.core_saw' (hu : P.Hue ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) (hc : Core P.s.L x)
    {η} (hw : Saw P.s.L P.p x u η) : ν = 0 ∧ Price 0 η.1 := by
  constructor
  · obtain ⟨_, hy, hn⟩ := TileSlice.exists_ne h.width h.pos hw
    exact hu.neutral _ (h.tile_half hx hy) (hy.1.core_right h.width h.pos hc) hn
  · apply (h.core_saw_iff hl hx hc).mpr _ η hw
    intro a ha y
    have hy := TileSlice.chart_maps h.width h.pos (h.core_not_rim hc) ha
    apply hu.temporal y (h.tile_half hx hy) (hy.1.core_right h.width h.pos hc)
      ((Arc.const y.1).add ((Arc.const _).mul .id))
    obtain ⟨_, ht⟩ := h.width.exactAt x.1
    intro t ht'
    rw [lineDisc, Set.mem_ofPred_eq, add_sub_cancel_left]
    apply (hy.1.exact_core h.width h.pos hc ht).div_high_iff.mpr
    simpa only [add_zero, spanAt] using ((Price.mon P.p).mul ht.price).mul_high ht'

theorem Hue.of_core_saw' [ArcTheory] (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (ht : ∀ x ∈ KESU.half, Core P.s.L x →
      ∀ η, Saw P.s.L P.p x u η → ν = 0 ∧ Price 0 η.1)
    (hw : ∀ x ∈ KESU.half, ¬ Core P.s.L x →
      ∀ η, Saw P.s.L P.p x u η → Allow P x ν (dual P.s.L P.p x η)) :
    P.Hue ν u where
  allow := hw
  neutral x hx hc hn :=
    let ⟨_, g⟩ := h.exists_saw_half hl hx hn
    (ht x hx hc _ g).1
  temporal x hx hc f hf hm := by
    have w := (h.core_saw_iff hl hx hc).mp
      (fun η g => (ht x hx hc η g).2) 0 (mem_tile.mpr .zero)
    rw [(h.paletteLens x).zero] at w
    obtain ⟨a, ht⟩ := h.width.exactAt x.1
    let b := spanAt P.s.L P.p x.1
    have hb : ExactPrice (P.p+a) b := (ExactPrice.mon P.p).mul ht
    let g t := (f t - x.1) / b
    have hg : Arc g := by
      simp only [g, div_eq_mul_inv]
      exact (hf.sub (.const _)).mul (.const _)
    have hm : Set.MapsTo g delta delta := fun _ ht' =>
      hb.div_high_zero_iff.mpr (ht.div_high_iff.mp (hm ht'))
    apply (w.comp hg hm).congr
    intro t _
    change u (x.1 + b * ((f t - x.1) / b), x.2) = _
    rw [mul_div_cancel₀ _ hb.ne_zero, add_sub_cancel]

end

/-! ### The frequency rule at a point -/

def Sample (P : Plan) (x : KESU) (ν : Phase) (u : KESU → KC) : Prop :=
  ∀ η, Saw P.s.L P.p x u η → Allow P x ν (dual P.s.L P.p x η)

theorem Hue.sample (hu : P.Hue ν u) (hx : x ∈ KESU.half) (hc : ¬ Core P.s.L x) :
    P.Sample x ν u := hu.allow x hx hc

section

variable [ChartTheory]

theorem Sample.congr {v} (hu : P.Sample x ν u) (h : P.Valid k)
    (he : Set.EqOn u v (tileSlice P.s.L P.p x)) : P.Sample x ν v :=
  fun η g => hu η (TileSlice.congr h.width h.pos g he.symm)

omit [ChartTheory] in
theorem Sample.zero : P.Sample x ν (fun _ => 0) :=
  fun _ g => (not_saw_zero g).elim

variable [LocalTheory]

theorem Sample.value (hu : P.Sample x ν u) (h : P.Valid k)
    (hl : LiftsOn u (tileSlice P.s.L P.p x)) (hn : u x ≠ 0) :
    ∃ v, Allow P x ν v :=
  let ⟨_, g⟩ := TileSlice.exists_saw h.width h.pos hl hn
  ⟨_, hu _ g⟩

theorem Hue.value (hu : P.Hue ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) (hn : u x ≠ 0) : ∃ v, Allow P x ν v := by
  by_cases hc : Core P.s.L x
  · rw [hu.neutral x hx hc hn]
    exact ⟨_, Allow.of_price .zero⟩
  · exact (hu.sample hx hc).value h (hl.mono (h.tile_half hx)) hn

theorem Sample.of_through (h : P.Valid k) (hl : LiftsOn u (tileSlice P.s.L P.p x))
    (hh : ∀ y ∈ tileSlice P.s.L P.p x,
      Hol u (strict P.s.L P.p y ∩ tileSlice P.s.L P.p x)) :
    P.Sample x 0 u := by
  intro η g
  have e := (TileSlice.saw_bound_iff h.width h.pos hl le_rfl).mpr hh η g
  have e := price_dual h.width h.pos x e
  rw [sub_self, neg_zero, zero_sub] at e
  exact Allow.of_price e

theorem Sample.of_strict (h : P.Valid k) (hx : x ∈ KESU.half)
    (hl : LiftsOn u KESU.half)
    (hh : ∀ y, Adj P.s.L P.p x y → y ∈ KESU.half →
      Hol u (strict P.s.L P.p y ∩ KESU.half)) :
    P.Sample x 0 u :=
  .of_through h (hl.mono (h.tile_half hx))
    (fun y hy => (hh y hy.1 (h.tile_half hx hy)).mono (fun _ hz => ⟨hz.1, h.tile_half hx hz.2⟩))

theorem Paint.of_strict' (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (hh : ∀ x ∈ KESU.half, Hol u (strict P.s.L P.p x ∩ KESU.half)) :
    P.Paint 0 u where
  neutral _ _ _ _ := rfl
  allow _ hx _ := Sample.of_strict h hx hl (fun y _ => hh y)
  core x hx hc := (hh x hx).mono (fun _ hy => ⟨h.coreDisc_strict' hc hy, hy.1⟩)
  rim x hx hr := (hh x hx).mono (fun _ hy =>
    ⟨strict_mono (h.rimWidth_lower _) (h.rimDisc_strict' hx hr hy), hy.1⟩)

variable [Rays.Theory]

omit [LocalTheory] in
theorem Sample.price (hu : P.Sample x ν u) (h : P.Valid k)
    {η} (g : Saw P.s.L P.p x u η) : Price (-(P.rimWidth x - P.p)) η := by
  have e := hu η g
  rw [← g.mute_eq, neg_sub, sub_eq_add_neg, add_comm, ← price_dual_iff h.width h.pos]
  by_cases hi : ∃ i, Hit P x i
  · rw [rimWidth_hit hi, ← neg_mul]
    exact e.rate h
  · rw [rimWidth_miss hi]
    exact ((Allow.iff_of_no_hit (not_exists.mp hi)).mp e).2

theorem Sample.hol (hu : P.Sample x ν u) (h : P.Valid k)
    (hl : LiftsOn u (tileSlice P.s.L P.p x)) :
    Hol u (strict P.s.L (P.rimWidth x) x ∩ tileSlice P.s.L P.p x) :=
  (TileSlice.saw_bound_iff h.width h.pos hl (h.rimWidth_lower x)).mp
    (fun _ => hu.price h) x mem_tileSlice

theorem Sample.hol_slice (hu : P.Sample x ν u) (h : P.Valid k)
    (hl : LiftsOn u (tileSlice P.s.L P.p x)) :
    Hol u (strict P.s.L (P.rimWidth x) x ∩ {y | χ y = χ x}) :=
  (hu.hol h hl).mono (fun _ hy => ⟨hy.1, strict_adj (strict_mono (h.rimWidth_lower x) hy.1),
    fun _ => hy.2⟩)

theorem Hue.hol_slice' (hu : P.Hue ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x) :
    Hol u (strict P.s.L (P.rimWidth x) x ∩ {y | χ y = χ x}) :=
  (hu.sample hx (hr.not_core h.width h.pos)).hol_slice h (hl.mono (h.tile_half hx))

theorem Hue.hol_polar' (hu : P.Hue ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) (hc : ¬ Core P.s.L x) (hr : ¬ Rim P.s.L P.p x) :
    Hol u (P.isoDisc x) := by
  rw [isoDisc, rate_polar hc hr]
  exact ((hu.sample hx hc).hol h (hl.mono (h.tile_half hx))).mono
    (fun _ hy => ⟨hy.1, strict_adj (strict_mono (h.rimWidth_lower x) hy.1),
      fun g => (hr g).elim⟩)

end

/-! ### Recovering the rectangles -/

namespace Valid

variable (h : P.Valid k)
include h

theorem core_mix (hc : Core P.s.L x) {y} (hy : y ∈ P.coreDisc x) :
    (x.1, y.2) ∈ P.isoDisc x := by
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  refine ⟨?_, hy.1⟩
  rw [strict_core_iff hc, ht.inv_smul_high_iff]
  exact ⟨by dsimp; rw [sub_self, zero_div]; exact .zero,
    ((h.mem_coreDisc_iff hc ht).mp hy).2.2⟩

variable {y w : KESU}

theorem rim_mix_rad (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    (hy : y ∈ P.rimDisc x) (hc : χ w = χ y) (ht : w.1 = x.1) (hn : n w = n x) :
    w ∈ P.isoDisc x := by
  obtain ⟨_, hm⟩ := h.width.exactAt (mid x)
  constructor
  · rw [strict_rim_iff h.width h.pos hr, hc, ht, hn,
      sub_self, zero_div, hm.div_high_iff, sub_self]
    exact ⟨.zero, ((h.mem_rimDisc_iff hx hr hm).mp hy).2.2.2, .zero⟩
  · change 0 ≤ KESU.z w
    rw [← cos_χ, hc, cos_χ]
    exact hy.1

theorem rim_mix_tan (hr : Rim P.s.L P.p x)
    (hy : y ∈ P.rimDisc x) (hc : χ w = χ x) (ht : w.1 = y.1) (hn : n w = n y) :
    w ∈ strict P.s.L (P.rimWidth x) x ∩ {z | χ z = χ x} := by
  refine ⟨?_, hc⟩
  rw [strict_rim_iff h.width h.pos hr, hc, ht, hn, sub_self, zero_div]
  exact ⟨hy.2.1, .zero, hy.2.2.1⟩

variable [ChartTheory]

theorem rim_mix (hr : Rim P.s.L P.p x) {a b : Patch}
    (ha : a ∈ tile Patch) (hb : b ∈ tile Patch) :
    let e := chart P.s.L P.p x
    let z := e (a.1, b.2)
    χ z = χ (e a) ∧ z.1 = (e b).1 ∧ n z = n (e b) := by
  have hab : (a.1, b.2) ∈ tile Patch := ⟨ha.1, hb.2⟩
  rw [chart_rim h.width h.pos hr]
  refine ⟨?_, rfl, ?_⟩
  · rw [χ_rimMap h.width h.pos hr (tile_large h.pos hab),
      χ_rimMap h.width h.pos hr (tile_large h.pos ha)]
  · rw [n_rimMap h.width h.pos hr (tile_large h.pos hab),
      n_rimMap h.width h.pos hr (tile_large h.pos hb)]

end Valid

variable [ArcTheory]

theorem Hue.hol_core (hu : P.Hue ν u) (h : P.Valid k) (hc : Core P.s.L x)
    (hh : ∀ y ∈ P.coreDisc x, Hol u (P.isoDisc y)) :
    Hol u (P.coreDisc x) := by
  intro f hf hm
  have hm' {t s} (ht : t ∈ delta) (hs : s ∈ delta) :
      f s ∈ P.coreDisc (f t) := by
    rw [h.coreDisc_eq' hc (hm ht)]
    exact hm hs
  have hc' {t} (ht : t ∈ delta) :=
    (h.coreDisc_adj hc (hm ht)).core_right h.width h.pos hc
  apply arc_diag (fun t s => u ((f t).1, (f s).2))
  · exact fun t ht => hh _ (hm ht) ((Arc.const (f t).1).pair hf.snd)
      (fun _ hs => h.core_mix (hc' ht) (hm' ht hs))
  · exact fun s hs => hu.temporal _ (hm hs).1 (hc' hs) hf.fst
      (fun _ ht => (hm' hs ht).2.1)

variable [ChartTheory] [LocalTheory] [Rays.Theory]

theorem Hue.hol_rim (hu : P.Hue ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (hx : x ∈ KESU.half) (hr : Rim P.s.L P.p x)
    (hh : ∀ y ∈ P.rimDisc x, Hol u (P.isoDisc y)) :
    Hol u (P.rimDisc x) := by
  intro f hf hm
  have e := h.paletteLens x
  let g t := inChart P.s.L P.p x (f t)
  let w t s := chart P.s.L P.p x ((g t).1, (g s).2)
  have hadj {t} (ht : t ∈ delta) := h.rimDisc_adj hx hr (hm ht)
  have hr' {t} (ht : t ∈ delta) := (hadj ht).rim_right h.width h.pos hr
  have hm' {t s} (ht : t ∈ delta) (hs : s ∈ delta) :
      f s ∈ P.rimDisc (f t) := by
    rw [h.rimDisc_eq' hx hr (hm ht)]
    exact hm hs
  have hg : Arc g := e.hol_patch hf @hadj
  have pm {t} (ht : t ∈ delta) := e.maps_patch (hadj ht)
  have eq {t} (ht : t ∈ delta) := e.right_patch (hadj ht)
  have mix {t s} (ht : t ∈ delta) (hs : s ∈ delta) :
      χ (w t s) = χ (f t) ∧ (w t s).1 = (f s).1 ∧ n (w t s) = n (f s) := by
    rw [← eq ht, ← eq hs]
    exact h.rim_mix hr (pm ht) (pm hs)
  refine (arc_diag (fun t s => u (w t s)) ?_ ?_).congr
    (fun _ ht => congrArg u (eq ht))
  · intro t ht
    have hw : Arc (w t) := e.quiet.hol ((Arc.const (g t).1).pair hg.snd)
      (fun _ hs => ⟨(pm ht).1, (pm hs).2⟩)
    apply hu.hol_slice' h hl (hm ht).1 (hr' ht) hw
    intro s hs
    obtain ⟨hc, ha, hn⟩ := mix ht hs
    exact h.rim_mix_tan (hr' ht) (hm' ht hs) hc ha hn
  · intro s hs
    have hw : Arc (fun t => w t s) := e.quiet.hol (hg.fst.pair (.const (g s).2))
      (fun _ ht => ⟨(pm ht).1, (pm hs).2⟩)
    apply hh _ (hm hs) hw
    intro t ht
    obtain ⟨hc, ha, hn⟩ := mix ht hs
    exact h.rim_mix_rad (hm hs).1 (hr' hs) (hm' hs ht) hc ha hn

theorem Hue.paint' (hu : P.Hue ν u) (h : P.Valid k) (hl : LiftsOn u KESU.half)
    (hh : ∀ x ∈ KESU.half, Core P.s.L x ∨ Rim P.s.L P.p x → Hol u (P.isoDisc x)) :
    P.Paint ν u where
  neutral := hu.neutral
  allow := hu.allow
  core _ _ hc := hu.hol_core h hc (fun _ hy =>
    hh _ hy.1 (.inl ((h.coreDisc_adj hc hy).core_right h.width h.pos hc)))
  rim _ hx hr := hu.hol_rim h hl hx hr (fun _ hy =>
    hh _ hy.1 (.inr ((h.rimDisc_adj hx hr hy).rim_right h.width h.pos hr)))

end Plan
end

/-!
## Palette on the wall

We test wall palettes in the wall-adapted patch of the doubled cylinder.
There is a direct trace operation on palettes because at points of the wall,
the sampled frequencies are pure tangential frequencies of the restrictions.
-/

section
namespace Plan

open ZoomCalc Wave Rays Box

/-! ### Wall parametrization -/

section

variable [Zoom]

def embed (x : KCyl) : KESU :=
  (x.1, KS3.equator x.2)

def traceAt (x : KESU) : KCyl :=
  (x.1, KSph.toSph (KS3.xyz x.2))

theorem z_embed (x : KCyl) : KESU.z (embed x) = 0 := rfl

theorem half_embed (x : KCyl) : embed x ∈ KESU.half := (z_embed x).ge

theorem trace_embed (x : KCyl) : traceAt (embed x) = x := by
  simp only [traceAt, embed, KS3.xyz_equator, KSph.toSph_val_self, Prod.mk.eta]

theorem embed_trace {x} (hx : KESU.z x = 0) : embed (traceAt x) = x := by
  have hc : KS3.chi x.2 = K.pi/2 := (KS3.z_eq_zero_iff _).mp hx
  refine Prod.ext rfl ?_
  simpa only [embed, traceAt, hc, KS3.polar_pi_div_two] using KS3.polar_chi x.2

theorem stereo_embed (x : KCyl) : KESU.stereo (embed x) = kCylMap x := by
  have hz : KSph.denom true (embed x).2 = 1 := by
    change 1 + 1 * KESU.z (embed x) = 1
    rw [z_embed, mul_zero, add_zero]
  have hv : KSph.stereo true (embed x).2 = x.2.1 := by
    change (KSph.denom _ _)⁻¹ • KS3.xyz (embed x).2 = _
    rw [hz, inv_one, one_smul]
    exact KS3.xyz_equator x.2
  rw [KESU.stereo, hv]; rfl

theorem unstereo_cyl (x : KCyl) : KESU.unstereo (kCylMap x) = embed x := by
  rw [← stereo_embed, KESU.unstereo_stereo]
  rw [z_embed, add_zero]
  exact one_ne_zero

variable [KGeom]

theorem tightZ_embed : TightZ embed :=
  TightZ.id.fst.pair (tightZ_equator.comp TightZ.id.snd (fun _ _ => Set.mem_univ _))

theorem tightZ_traceAt : TightZ traceAt {x | ExactPrice 0 (Rays.s x)} :=
  TightZ.id.fst.pair ((tightZ_toSph _).comp
    (tightZ_xyz.comp TightZ.id.snd (fun _ _ => Set.mem_univ _))
    (fun x hx => exactPrice_krad_iff.mp (by rwa [← s_eq])))

theorem tile_trace {L : K → K} {p : ℝ} {x} (hx : KESU.z x = 0) :
    LiftsOn traceAt (tileSlice L p x) :=
  tightZ_traceAt.lifts.mono (fun _ hy =>
    subset_kThick (exact_s (by rw [tileSlice_wall hx hy]; exact .zero)))

end

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ} {ν : Phase}
variable {u : KCyl → KC} {x : KESU}

theorem Brush.sample (hu : P.Brush ν u) (hx : KESU.z x = 0) :
    P.Sample x ν (fun y => u (traceAt y)) :=
  hu x hx

variable [ChartTheory]

theorem Paint.brush' {f : KESU → KC} (hf : P.Paint ν f) (h : P.Valid k) :
    P.Brush ν (fun y => f (KESU.unstereo (kCylMap y))) := by
  intro x hx
  have hc : ¬ Core P.s.L x := (rim_of_zero hx).not_core h.width h.pos
  change P.Sample x ν (fun y => f (KESU.unstereo (kCylMap (traceAt y))))
  apply (hf.hue.sample hx.ge hc).congr h
  intro y hy
  dsimp only
  rw [unstereo_cyl, embed_trace (tileSlice_wall hx hy)]

variable [KGeom] [LocalTheory]

theorem Brush.value' (hu : P.Brush ν u) (h : P.Valid k) (hl : Lifts u)
    (hx : KESU.z x = 0) (hn : u (traceAt x) ≠ 0) :
    ∃ v, Allow P x ν v :=
  (hu.sample hx).value h (hl.comp (tile_trace hx) (Set.mapsTo_univ ..)) hn

variable [Rays.Theory]

theorem Brush.hol_wall' (hu : P.Brush ν u) (h : P.Valid k) (hl : Lifts u)
    (hx : KESU.z x = 0) :
    Hol (fun y => u (traceAt y))
      (strict P.s.L (P.rimWidth x) x ∩ {y | KESU.z y = 0}) :=
  ((hu.sample hx).hol_slice h (hl.comp (tile_trace hx) (Set.mapsTo_univ ..))).mono
    (fun _ hy => ⟨hy.1,
      ((KS3.z_eq_zero_iff _).mp hy.2).trans ((KS3.z_eq_zero_iff _).mp hx).symm⟩)

theorem Brush.hol_ball' (hu : P.Brush ν u) (h : P.Valid k) (hl : Lifts u) (z : KCyl) :
    Hol u (kBall (2*k) z) := by
  have hk : 0 ≤ 2*k := by linarith only [h.budget]
  have hx := half_embed z
  apply ((hu.hol_wall' h hl (z_embed z)).comp
    ((tightZ_embed.regularZ hk).hol z (Set.mem_univ _)) ?_).congr
  · exact fun y _ => congrArg u (trace_embed y)
  · intro y hy
    have hy' := tightZ_embed.mapsTo hk z (Set.mem_univ _) hy
    exact ⟨strict_mono (h.rimWidth_le_rate' hx)
      (h.ball_isoDisc' hx ⟨hy', half_embed y⟩).1, z_embed y⟩

end Plan
end

/-!
## Operations at a single charge

Products (adding charges), conjugation (negating charge),
integration against finite measures, closure in the uniform price
topology.

For the wavefront rule we work at the level of a single point's test.
In particular, the multiplicative rule uses box-wise frequency addition
and closure of the corresponding view cone under addition.
-/

section
namespace Plan

open ZoomCalc Wave Rays Box
open scoped ComplexConjugate

variable [ChartTheory]
variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ} {ν ν' : Phase}
variable {u v : KESU → KC} {f g : KCyl → KC} {x : KESU}

theorem Paint.congr_half' (hu : P.Paint ν u) (h : P.Valid k)
    (he : Set.EqOn u v KESU.half) : P.Paint ν v where
  neutral x hx hc hn := hu.neutral x hx hc (by rw [he hx]; exact hn)
  core x hx hc := (hu.core x hx hc).congr (fun _ hy => he hy.1)
  rim x hx hr := (hu.rim x hx hr).congr (fun _ hy => he hy.1)
  allow _ hx hc := (hu.hue.sample hx hc).congr h (he.mono (h.tile_half hx))

variable [LocalTheory]

/-! ### Conjugation -/

omit [ChartTheory] [Loom] [LocalTheory] in
private theorem hol_conj {s : Set KESU} (hu : Hol u s) :
    Hol (fun y => conj (u y)) s := by
  intro a ha hm
  obtain ⟨hr, hi⟩ := arc_kc_iff.mp (hu ha hm)
  rw [arc_kc_iff]
  simp only [KC.conj_re, KC.conj_im]
  exact ⟨hr, hi.neg⟩

theorem Sample.conj' (hu : P.Sample x ν u) :
    P.Sample x (-ν) (fun y => conj (u y)) := by
  intro η g
  simpa only [dual_neg, neg_neg] using (hu _ (TileSlice.of_conj g)).neg

theorem Paint.conj' (hu : P.Paint ν u) :
    P.Paint (-ν) (fun y => conj (u y)) where
  neutral x hx hc hn := by
    rw [hu.neutral x hx hc (fun he => hn (by rw [he, map_zero])), neg_zero]
  core x hx hc := hol_conj (hu.core x hx hc)
  rim x hx hr := hol_conj (hu.rim x hx hr)
  allow _ hx hc := (hu.hue.sample hx hc).conj'

theorem Brush.conj' (hf : P.Brush ν f) : P.Brush (-ν) (fun y => conj (f y)) :=
  fun _ hx => (hf.sample hx).conj'

/-! ### Multiplication -/

theorem Sample.mul (hu : P.Sample x ν u) (hv : P.Sample x ν' v)
    (h : P.Valid k)
    (hlu : LiftsOn u (tileSlice P.s.L P.p x)) (hlv : LiftsOn v (tileSlice P.s.L P.p x)) :
    P.Sample x (ν+ν') (fun y => u y * v y) := by
  intro η g
  obtain ⟨_, _, ha, hb, rfl⟩ := TileSlice.of_mul h.width h.pos g hlu hlv
  rw [dual_add]
  exact (hu _ ha).add (hv _ hb)

theorem Paint.mul' (hu : P.Paint ν u) (hv : P.Paint ν' v)
    (h : P.Valid k) (hlu : LiftsOn u KESU.half) (hlv : LiftsOn v KESU.half) :
    P.Paint (ν+ν') (fun y => u y * v y) where
  neutral x hx hc hn := by
    rw [hu.neutral x hx hc (left_ne_zero_of_mul hn), zero_add]
    exact hv.neutral x hx hc (right_ne_zero_of_mul hn)
  core x hx hc := (hu.core x hx hc).mul (hv.core x hx hc)
  rim x hx hr := (hu.rim x hx hr).mul (hv.rim x hx hr)
  allow _ hx hc := (hu.hue.sample hx hc).mul (hv.hue.sample hx hc) h
    (hlu.mono (h.tile_half hx)) (hlv.mono (h.tile_half hx))

theorem Brush.mul' [KGeom] (hf : P.Brush ν f) (hg : P.Brush ν' g)
    (h : P.Valid k) (hlf : Lifts f) (hlg : Lifts g) :
    P.Brush (ν+ν') (fun y => f y * g y) :=
  fun _ hx => (hf.sample hx).mul (hg.sample hx) h
    (hlf.comp (tile_trace hx) (Set.mapsTo_univ ..))
    (hlg.comp (tile_trace hx) (Set.mapsTo_univ ..))

/-! ### Integrals -/

section

variable {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
variable {F : X → KESU → KC}

theorem Sample.int (h : P.Valid k) (hf : ∀ b ∈ μ.set, P.Sample x ν (F b))
    (hl : LiftsOn (Function.uncurry F) (μ.set ×ˢ tileSlice P.s.L P.p x)) :
    P.Sample x ν (fun y => ∫ᶻ b, F b y ∂μ) :=
  fun η g =>
    let ⟨_, hb, w⟩ := TileSlice.of_integralZ h.width h.pos g hl
    hf _ hb η w

theorem Paint.int [IntegrationTheory] (h : P.Valid k)
    (hf : ∀ b ∈ μ.set, P.Paint ν (F b))
    (hl : LiftsOn (Function.uncurry F) (μ.set ×ˢ KESU.half)) :
    P.Paint ν (fun y => ∫ᶻ b, F b y ∂μ) := by
  have hi x (hx : x ∈ KESU.half) : IntegrableZ (fun b => F b x) μ :=
    (hl.comp (LiftsOn.id.pair (.const x)) (fun _ hb => ⟨hb, hx⟩)).integrableZ
  refine
    { core := fun x hx hc => hol_integralZ
        (fun b hb => (hf b hb).core x hx hc) (fun _ hy => hi _ hy.1)
      rim := fun x hx hr => hol_integralZ
        (fun b hb => (hf b hb).rim x hx hr) (fun _ hy => hi _ hy.1)
      allow := fun _ hx hc => Sample.int h (fun b hb => (hf b hb).hue.sample hx hc)
        (hl.mono (Set.prod_mono_right (h.tile_half hx)))
      neutral := ?_ }
  intro x hx hc hn
  by_contra hν
  apply hn
  rw [← integralZ_zero μ]
  exact integralZ_congr (fun b hb =>
    not_not.mp (mt ((hf b hb).neutral x hx hc) hν))

theorem Brush.int [KGeom] (h : P.Valid k) {G : X → KCyl → KC}
    (hg : ∀ b ∈ μ.set, P.Brush ν (G b))
    (hl : LiftsOn (Function.uncurry G) (μ.set ×ˢ Set.univ)) :
    P.Brush ν (fun y => ∫ᶻ b, G b y ∂μ) :=
  fun _ hx => Sample.int h (fun b hb => (hg b hb).sample hx)
    (hl.comp (LiftsOn.id.fst.pair ((tile_trace hx).comp LiftsOn.id.snd (fun _ hy => hy.2)))
      (fun _ hy => ⟨hy.1, Set.mem_univ _⟩))

end

/-! ### Limits -/

theorem Sample.limit (h : P.Valid k) {F : ℝ → KESU → KC} (hf : ∀ r, P.Sample x ν (F r))
    (hl : ∀ r, LiftsOn (F r) (tileSlice P.s.L P.p x))
    (hg : ∀ r, ∀ y ∈ tileSlice P.s.L P.p x, Price r (F r y - u y)) :
    P.Sample x ν u :=
  fun η g =>
    let ⟨_, w⟩ := TileSlice.of_limit h.width h.pos g hl hg
    hf _ η w

theorem Paint.limit' (h : P.Valid k)
    (ht : ∀ r, ∃ v, P.Paint ν v ∧ LiftsOn v KESU.half ∧
      ∀ x ∈ KESU.half, Price r (v x - u x)) : P.Paint ν u := by
  choose F hf hl hg using ht
  have hh {s : Set KESU} (hs : s ⊆ KESU.half) (ht : ∀ r, Hol (F r) s) : Hol u s :=
    fun _ ha hm => arc_of_approx (fun _ hq r => ⟨_, ht r ha hm,
      fun _ hp => (hg r _ (hs (hm (hp.high hq)))).sub_symm⟩)
  refine
    { core := fun x hx hc => hh (fun _ hy => hy.1) (fun r => (hf r).core x hx hc)
      rim := fun x hx hr => hh (fun _ hy => hy.1) (fun r => (hf r).rim x hx hr)
      allow := fun _ hx hc => Sample.limit h (fun r => (hf r).hue.sample hx hc)
        (fun r => (hl r).mono (h.tile_half hx)) (fun r _ hy => hg r _ (h.tile_half hx hy))
      neutral := ?_ }
  intro x hx hc hn
  by_contra hν
  apply hn
  apply zero_of_price
  intro r
  have e : F r x = 0 := not_not.mp (mt ((hf r).neutral x hx hc) hν)
  simpa only [e, sub_zero] using (hg r x hx).sub_symm

theorem Brush.limit' [KGeom] (h : P.Valid k)
    (ht : ∀ r, ∃ g, P.Brush ν g ∧ Lifts g ∧ ∀ x, Price r (g x - f x)) :
    P.Brush ν f := by
  choose F hf hl hg using ht
  exact fun _ hx => Sample.limit h (fun r => (hf r).sample hx)
    (fun r => (hl r).comp (tile_trace hx) (Set.mapsTo_univ ..))
    (fun r _ _ => hg r _)

end Plan
end

/-! ## Assembly -/

section

open ZoomCalc Wave Box Plan

theorem basicPaletteTheory [ArcTheory] [IntegrationTheory] [KmanTheory]
    [ChartTheory] [LocalTheory] [Request] [Design] [Block] [Loom] [Rays.Theory] :
    BasicPaletteTheory where
  core_rate h := h.core_rate'
  rim_rate h := h.rim_rate'
  rimWidth_eq h := h.rimWidth_eq'
  rimWidth_le_rate h := h.rimWidth_le_rate'
  rate_upper h := h.rate_upper'
  isoDisc_core h _ := h.isoDisc_core'
  isoDisc_rim h := h.isoDisc_rim'
  coreDisc_strict h _ := h.coreDisc_strict'
  rimDisc_strict h := h.rimDisc_strict'
  core_rate_eq h _ := h.core_rate_eq'
  rim_rate_eq h := h.rim_rate_eq'
  coreDisc_eq h _ := h.coreDisc_eq'
  rimDisc_eq h := h.rimDisc_eq'
  rate_eq h := h.rate_eq'
  isoDisc_eq h := h.isoDisc_eq'
  ball_isoDisc h := h.ball_isoDisc'
  core_saw hu h hl hx hc := hu.core_saw' h hl hx hc
  of_core_saw := Hue.of_core_saw'
  hol_polar := Hue.hol_polar'
  hol_slice := Hue.hol_slice'
  paint := Hue.paint'
  congr_half := Paint.congr_half'
  value hu := hu.hue.value
  of_strict := Paint.of_strict'
  paint_conj := Paint.conj'
  mul := Paint.mul'
  paint_integralZ h := Paint.int h
  limit := Paint.limit'
  hol_wall := Brush.hol_wall'
  brush_hol_ball := Brush.hol_ball'
  brush_value := Brush.value'
  brush := Paint.brush'
  brush_conj := Brush.conj'
  brush_mul := Brush.mul'
  brush_integralZ h := Brush.int h
  brush_limit := Brush.limit'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.basicPaletteTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
