module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasPocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CylLocUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Dilate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.PRSVacuumConeShellMask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds

/-!
# One-sided cutoff method

To control the gas output in variables normalized by an increasing
radial weight Ω, at radius r we cut off the growing input outside
a slightly larger radius. `Pocket` provides exact agreement,
reducing to the auxiliary regular response of `Render.Gas` applied
to that cutoff input.

The two multipliers used in this reduction are `soft` and `back`:

* `soft` to apply Ω up to a radius.
* `back` to undo Ω above a (smaller) radius.

The Cd bounds for both multipliers use the **same** one-sided growth.
The reduction formula `Haven.pair_facets` (and its version before
identifying the solution) is used to transfer all estimates. First we
use Cd bounds, thus also getting regularity and existence. Logarithmic
and Sobolev bounds follow analogously. Dilation and conservation
also transfer via this method. This gives the core `GasTheory`, here
proved in `buildGasTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Set Render Render.Gas
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter

section
open scoped FilterAll

variable {k : ℕ} {C L M : ℝ} {Ω : V 4 → ℝ} {x y : V 4}

/-! ## Half-axis cutoffs -/

def up (L : ℝ) : V 4 → ℝ :=
  puncture fun x => Real.smoothTransition (ell x - L)

def down (L : ℝ) : V 4 → ℝ :=
  puncture 1 - up L

theorem up_left (hx : x ≠ 0) (hl : ell x ≤ L) : up L x = 0 := by
  rw [up, puncture_eq _ hx, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hl)]

theorem up_right (hx : x ≠ 0) (hl : L + 1 ≤ ell x) : up L x = 1 := by
  rw [up, puncture_eq _ hx, Real.smoothTransition.one_of_one_le (le_sub_iff_add_le'.mpr hl)]

theorem down_left (hx : x ≠ 0) (hl : ell x ≤ L) : down L x = 1 := by
  simp [down, puncture_eq _ hx, up_left hx hl]

theorem down_right (hx : x ≠ 0) (hl : L + 1 ≤ ell x) : down L x = 0 := by
  simp [down, puncture_eq _ hx, up_right hx hl]

@[simp] theorem up_zero (L : ℝ) : up L 0 = 0 := puncture_at_zero _

@[simp] theorem down_zero (L : ℝ) : down L 0 = 0 := by simp [down]

theorem cont_ell (hx : x ≠ 0) : ContinuousAt ell x :=
  (contDiffAt_ell (m := 0) hx).continuousAt

theorem up_left_germ (hx : x ≠ 0) (hl : ell x < L) : up L =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_ne_nhds hx, (cont_ell hx).eventually (gt_mem_nhds hl)] with _ h h'
  exact up_left h h'.le

theorem down_right_germ (hx : x ≠ 0) (hl : L + 1 < ell x) : down L =ᶠ[𝓝 x] 0 := by
  filter_upwards [eventually_ne_nhds hx, (cont_ell hx).eventually (lt_mem_nhds hl)] with _ h h'
  exact down_right h h'.le

theorem up_isCd : IsCd k (up L) :=
  isCd_puncture fun _ hx => Real.smoothTransition.contDiffAt.comp _
    ((contDiffAt_ell hx).sub contDiffAt_const)

theorem ell_scale {a : ℝ} (ha : 0 < a) (hx : x ≠ 0) :
    ell (a • x) = Real.log a + ell x := by
  rw [ell, ell, rad_smul, abs_of_pos ha, Real.log_mul ha.ne' (rad_pos_iff.mpr hx).ne']

theorem up_cost (k : ℕ) : ∃ C, 0 < C ∧ ∀ L, CdBall k (up L) C := by
  obtain ⟨K, hK, hb⟩ := (up_isCd (k := k) (L := 0)).bdd_cnorm (isCompact_band 0 1)
    (fun h => h.1 rfl)
  have hp : 0 < K + 1 := by positivity
  have h0 (x : V 4) (hx : x ≠ 0) : cnorm k (up 0) x ≤ K + 1 := by
    rcases lt_or_ge (ell x) 0 with hl|hl
    · rw [cnorm_congr (up_left_germ hx hl), cnorm_zero_fun]; exact hp.le
    rcases le_or_gt (ell x) 1 with hu|hu
    · exact (hb _ ⟨hx, hl, hu⟩).trans (le_add_of_nonneg_right zero_le_one)
    have he : up 0 =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [eventually_ne_nhds hx, (cont_ell hx).eventually (lt_mem_nhds hu)]
        with _ h h'
      exact up_right h (by simpa using h'.le)
    rw [cnorm_congr he]
    simpa [cnorm, jnorm_const] using hK
  refine ⟨_, hp, fun L => ⟨up_isCd, hp.le, ?_⟩⟩
  intro x hx
  have ha := Real.exp_pos (-L)
  have e (y) : up L y = up 0 (Real.exp (-L) • y) := by
    by_cases hy : y = 0
    · simp [hy]
    rw [up, up, puncture_eq _ hy, puncture_eq _ (smul_ne_zero ha.ne' hy),
      ell_scale ha hy, Real.log_exp, sub_zero, neg_add_eq_sub]
  convert h0 _ (smul_ne_zero ha.ne' hx) using 1
  simp only [cnorm, rad_smul, abs_of_pos ha, dir_smul ha, mul_smul, e]

theorem down_cost (k : ℕ) : ∃ C, 0 < C ∧ ∀ L, CdBall k (down L) C := by
  obtain ⟨C, hC, h⟩ := up_cost k
  have hc : CdBall k (puncture (1 : V 4 → ℝ)) 1 := by
    refine ⟨isCd_puncture fun _ _ => contDiffAt_const, zero_le_one, ?_⟩
    intro x hx
    rw [cnorm_congr (puncture_ev _ hx)]
    simp [cnorm, jnorm_const]
  exact ⟨1 + C, by positivity, fun L => (cdGauge_valid k).sub hc (h L)⟩

/-! ## Weighted multipliers -/

/-- Apply the weight ratio Ω(x)/Ω(y), up to log radius ell(y)+M. -/
def soft (M : ℝ) (Ω : V 4 → ℝ) (y : V 4) : V 4 → ℝ :=
  (Ω y)⁻¹ • (down (ell y + M) * Ω)

/-- Undo the ratio, above ell(y)-M. -/
def back (M : ℝ) (Ω : V 4 → ℝ) (y : V 4) : V 4 → ℝ :=
  Ω y • (up (ell y - M - 1) * Ω⁻¹)

@[simp] theorem soft_zero : soft M Ω y 0 = 0 := by simp [soft]

@[simp] theorem back_zero : back M Ω y 0 = 0 := by simp [back]

theorem soft_apply (M : ℝ) (Ω : V 4 → ℝ) (y x : V 4) :
    soft M Ω y x = down (ell y + M) x * (Ω x / Ω y) := by
  rw [soft, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, div_eq_mul_inv]
  ring

theorem back_apply (M : ℝ) (Ω : V 4 → ℝ) (y x : V 4) :
    back M Ω y x = up (ell y - M - 1) x * (Ω y / Ω x) := by
  simp [back, div_eq_mul_inv]; ring

private theorem masked {K D a : ℝ} {mask w : V 4 → ℝ}
    (hm : CdBall k mask K) (ha : 0 ≤ a) (hd : 0 ≤ D)
    (hr : ∀ x, x ≠ 0 → ContDiffAt ℝ k w x)
    (h : ∀ x, x ≠ 0 → a * cnorm k w x ≤ D ∨ mask =ᶠ[𝓝 x] 0) :
    CdBall k (a • (mask * w)) (2 ^ k * K * D) := by
  have hm' := hm.isCd
  have hc : IsCd k (mask * w) :=
    ⟨by simp [hm'.at_zero], fun hx => (hm'.contDiffAt hx).mul (hr _ hx)⟩
  have hK := hm.nonneg
  refine ⟨hc.const_smul a, by positivity, ?_⟩
  intro x hx
  rw [cnorm_const_smul _ hc hx, abs_of_nonneg ha]
  rcases h x hx with hb|hz
  · have hu : ContDiffAt ℝ k (fun y => w (rad x • y)) (dir x) :=
      ContDiffAt.comp (f := (rad x • ·)) _
        (by rw [rad_smul_dir]; exact hr _ hx) (contDiffAt_id.const_smul _)
    calc
      _ ≤ a * (2 ^ k * cnorm k mask x * cnorm k w x) :=
        mul_le_mul_of_nonneg_left (jnorm_mul (hm'.unit hx) hu) ha
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hm.bound hx) (by positivity))
          hb (mul_nonneg ha (cnorm_nonneg ..)) (by positivity)
  · have he : mask * w =ᶠ[𝓝 x] 0 := by simpa using hz.mul (.refl _ w)
    rw [cnorm_congr he, cnorm_zero_fun, mul_zero]
    positivity

namespace OutwardWeight

theorem ratio (h : OutwardWeight k Ω C) (hx : x ≠ 0) (hy : y ≠ 0)
    (hl : ell x - ell y ≤ M) :
    Ω x / Ω y ≤ Real.exp (C * max 0 M) := by
  refine ((div_le_iff₀ (h.pos y)).mpr (h.growth _ _ hx hy)).trans ?_
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (max_le_max_left _ hl) h.nonneg)

theorem back_middle (h : OutwardWeight k Ω C) (hx : x ≠ 0) (hM : 0 ≤ M) :
    back M Ω x x = 1 := by
  rw [back_apply, up_right hx (by linarith), one_mul, div_self (h.pos _).ne']

end OutwardWeight

theorem soft_cost (k : ℕ) (C M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight k Ω C →
      ∀ y, y ≠ 0 → CdBall k (soft M Ω y) K := by
  obtain ⟨D, _, hd⟩ := down_cost k
  let E := Real.exp (C * max 0 (M + 1))
  refine ⟨max 1 (2 ^ k * D * (C * E)), lt_max_of_lt_left one_pos, ?_⟩
  intro Ω h y hy
  have hC := h.nonneg
  refine (masked (hd _) (inv_nonneg.mpr (h.pos y).le) (D := C * E)
    (by unfold E; positivity) h.reg ?_).mono (le_max_right ..)
  intro x hx
  rcases le_or_gt (ell x) (ell y + M + 1) with hl|hl
  · left
    rw [← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (h.bound _ hx) (h.pos _).le).trans
      ((mul_div_assoc ..).le.trans
        (mul_le_mul_of_nonneg_left (h.ratio hx hy (by linarith only [hl])) hC))
  · exact .inr (down_right_germ hx hl)

theorem back_cost (k : ℕ) (C M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight k Ω C →
      ∀ y, y ≠ 0 → CdBall k (back M Ω y) K := by
  obtain ⟨D, _, hd⟩ := up_cost k
  let E := Real.exp (C * max 0 (M + 1))
  refine ⟨max 1 (2 ^ k * D * (C * E)), lt_max_of_lt_left one_pos, ?_⟩
  intro Ω h y hy
  have hC := h.nonneg
  refine (masked (hd _) (h.pos y).le (D := C * E) (by unfold E; positivity)
    (w := Ω⁻¹) (fun x hx => (h.reg x hx).inv (h.pos x).ne') ?_).mono (le_max_right ..)
  intro x hx
  rcases lt_or_ge (ell x) (ell y - M - 1) with hl|hl
  · exact .inr (up_left_germ hx hl)
  · left
    refine (mul_le_mul_of_nonneg_left (h.inv _ hx) (h.pos _).le).trans ?_
    rw [mul_left_comm, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h.ratio hy hx (by linarith only [hl])) hC

/-! ## Cd multiplier estimates -/

variable {e : Seed} {Z : Light × Tensor} {r : ℝ}

theorem launch_cd (h : CdBall k Ω C) : CdBall k (Ω ∘ tx 0) C := by
  let j : V 3 →L[ℝ] V 4 :=
    (txCLE 3).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have hj : ‖j‖ ≤ 1 := by
    refine j.opNorm_le_bound zero_le_one fun y => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · change ‖(0 : ℝ)‖ ≤ _
      simp
    · change ‖tx 0 y l.succ‖ ≤ _
      simpa using norm_le_pi_norm y l
  change CdBall k (Ω ∘ j) C
  refine ⟨⟨by simp [h.isCd.at_zero], fun hy =>
    (h.isCd.contDiffAt (launch_ne.mpr hy)).comp _ j.contDiff.contDiffAt⟩, h.nonneg, ?_⟩
  intro y hy
  have hy' : j y ≠ 0 := launch_ne.mpr hy
  have hr : rad (j y) = rad y := rad_launch y
  have hd : dir (j y) = j (dir y) := by rw [dir, dir, hr, map_smul]
  refine le_trans ?_ (h.bound hy')
  rw [cnorm, cnorm, hr, hd]
  have hu := h.isCd.unit hy'
  rw [hr, hd] at hu
  have hb := jnorm_comp_clm j hu
  rw [max_eq_left hj, one_pow, one_mul] at hb
  simp only [Function.comp_apply, map_smul]
  exact hb

theorem dress_src (h : CdBall k Ω C) (he : srcG 1 k e r) :
    srcG 1 k (dress Ω e) (2 ^ k * C * r) :=
  ⟨h.smul he.1, PhaseBall.lmul he.2 (launch_cd h)⟩

theorem mul_out (h : CdBall k Ω C) (hz : outG k Z r) :
    outG k (Ω • Z) (2 ^ k * C * r) :=
  ⟨PhaseBall.lmul hz.1 h, h.smul hz.2⟩

theorem Salty.soft (he : Salty e) (h : OutwardWeight 8 Ω C) (M : ℝ) (hy : y ≠ 0) :
    Salty (dress (Carve.soft M Ω y) e) := by
  obtain ⟨_, _, hb⟩ := soft_cost 8 C M
  obtain ⟨_, he⟩ := he
  exact ⟨_, dress_src (hb _ h _ hy) he⟩

/-! ## Window reduction -/

variable {B R : ℝ}

def trim (M : ℝ) (Ω : V 4 → ℝ) (y : V 4) (e : Seed) :=
  Ω y • dress (soft M Ω y) e

theorem Salty.trim (he : Salty e) (h : OutwardWeight 8 Ω C) (M : ℝ) (hy : y ≠ 0) :
    Salty (Carve.trim M Ω y e) :=
  srcG_valid.smul_mem _ (he.soft h M hy)

theorem same_trim (h : OutwardWeight k Ω C) (e : Seed) (hB : 0 ≤ B)
    (hR : Real.log R ≤ ell y + M) :
    SameOn B R (dress Ω e) (trim M Ω y e) := by
  have hv {x} (hx : x ∈ pocket B R) : Ω x = Ω y * soft M Ω y x := by
    rw [soft_apply, down_left hx.1 ((pocket_ell hB hx).le.trans hR)]
    rw [one_mul, mul_div_cancel₀ _ (h.pos _).ne']
  constructor
  · intro x hx
    change Ω x • e.1 x = Ω y • soft M Ω y x • e.1 x
    rw [hv hx, mul_smul]
  · intro z hz hr
    change Ω (tx 0 z) • e.2 z = Ω y • soft M Ω y (tx 0 z) • e.2 z
    rw [hv (launch_pocket.mpr ⟨hz, hr⟩), mul_smul]

theorem Salty.cuttable (he : Salty e) (h : OutwardWeight 8 Ω C) (hB : 0 ≤ B) :
    Cuttable B (dress Ω e) := by
  intro R
  obtain ⟨y, hy⟩ := exists_ne (0 : V 4)
  exact ⟨_, he.trim h (Real.log R - ell y) hy, same_trim h _ hB (by linarith)⟩

def window (B M : ℝ) (y : V 4) : Set (V 4) :=
  {x | x ≠ 0 ∧ Real.log (1 + B) + |ell x - ell y| < M}

theorem window_self (hm : Real.log (1 + B) < M) (hx : x ≠ 0) : x ∈ window B M x :=
  ⟨hx, by simpa⟩

theorem window_nhds (hx : x ∈ window B M y) : window B M y ∈ 𝓝 x :=
  (eventually_ne_nhds hx.1).and <|
    (continuousAt_const.add ((cont_ell hx.1).sub continuousAt_const).abs).eventually
      (gt_mem_nhds hx.2)

theorem window_pocket (hB : 0 ≤ B) :
    window B M y ⊆ pocket B (Real.exp (ell y + M)) := by
  intro x hx
  refine ⟨hx.1, (radius_le hB x).trans_lt ?_⟩
  rw [← Real.exp_log (show 0 < 1 + B by positivity), ← exp_ell hx.1, ← Real.exp_add]
  exact Real.exp_lt_exp.mpr (by linarith only [hx.2, le_abs_self (ell x - ell y)])

theorem window_back (hB : 0 ≤ B) (hx : x ∈ window B M y) :
    back M Ω y x = (Ω x)⁻¹ * Ω y := by
  have hn : 0 ≤ Real.log (1 + B) := Real.log_nonneg (by linarith)
  rw [back_apply, up_right hx.1 (by linarith [hx.2, neg_le_abs (ell x - ell y)]),
    one_mul, div_eq_inv_mul]

variable {k' n : ℕ} {d f : Seed}

def shard (M : ℝ) (Ω : V 4 → ℝ) (d e : Seed) (y : V 4) : Light × Tensor :=
  back M Ω y • dOutput 1 d (dress (soft M Ω y) e)

/-- Both components are locally copies of shards. -/
structure Faceted (B : ℝ) (Ω : V 4 → ℝ) (d e : Seed) (W : Light × Tensor) : Prop where
  zero : W.1 0 = 0 ∧ W.2 0 = 0
  agrees (M : ℝ) {y : V 4} : y ≠ 0 →
    EqOn W.1 (shard M Ω d e y).1 (window B M y) ∧
    EqOn W.2 (shard M Ω d e y).2 (window B M y)

section

variable [Damping.GasAPI] [StabilityAPI]

theorem Haven.exists_prism (hd : Haven k n d f)
    (h : OutwardWeight 8 Ω C) (he : Salty e) :
    ∃ Z, Prism d (dress Ω e) Z := by
  obtain ⟨B, hb⟩ := hd.retarded
  exact hd.patch hb (he.cuttable h hb.nonneg)

/-- Reduction on each window to a normalized unweighted response.
First trim (so the dressed inputs agree on a pocket), then factor
out Ω(y). This leaves only the bounded multipliers. -/
theorem Haven.facets (hd : Haven k n d f) (hb : Retarded d.1 B)
    (h : OutwardWeight 8 Ω C) (he : Salty e)
    (hz : Prism d (dress Ω e) Z) :
    Faceted B Ω d e (Ω⁻¹ • Z) where
  zero := by simp [hz.origin.1, hz.origin.2]
  agrees M y hy := by
    let V := dOutput 1 d (dress (soft M Ω y) e)
    have ht : Prism d (trim M Ω y e) (Ω y • V) := by
      have h' := hd.prism (he.trim h M hy)
      rw [trim, hd.dsmul (he.soft h M hy)] at h'
      exact h'
    have hs := same_trim h e hb.nonneg (Real.log_exp (ell y + M)).le
    constructor
    · intro x hx
      have hx' := hb.primary hz ht hs (window_pocket hb.nonneg hx)
      change Z.1 x = Ω y • V.1 x at hx'
      change (Ω x)⁻¹ • Z.1 x = back M Ω y x • V.1 x
      rw [hx', window_back hb.nonneg hx, mul_smul]
    · intro x hx
      have hx' := hb.secondary hz ht hs (window_pocket hb.nonneg hx)
      change Z.2 x = Ω y • V.2 x at hx'
      change (Ω x)⁻¹ • Z.2 x = back M Ω y x • V.2 x
      rw [hx', window_back hb.nonneg hx, mul_smul]

end

/-! ## Cd estimates -/

private theorem pnorm_germ {u v : Light} (he : u =ᶠ[𝓝 x] v) (p) :
    pnorm k u x p = pnorm k v x p := by
  have ht : Tendsto (fun z : V 4 × V 3 => rad x • z.1) (𝓝 (dir x, p)) (𝓝 x) := by
    simpa using! ((continuous_const (y := rad x)).smul continuous_fst).tendsto (dir x, p)
  exact jnorm_congr ((ht.eventually he).mono fun z h => congrFun h z.2)

theorem Faceted.germ (hf : Faceted B Ω d e Z) (hm : Real.log (1 + B) < M) (hx : x ≠ 0) :
    Z.1 =ᶠ[𝓝 x] (shard M Ω d e x).1 ∧ Z.2 =ᶠ[𝓝 x] (shard M Ω d e x).2 := by
  have hn := window_nhds (window_self hm hx)
  exact ⟨mem_of_superset hn (hf.agrees M hx).1, mem_of_superset hn (hf.agrees M hx).2⟩

theorem Faceted.out (hf : Faceted B Ω d e Z) (hm : Real.log (1 + B) < M)
    (hz : ∀ x, x ≠ 0 → outG k (shard M Ω d e x) r) :
    outG k Z r := by
  obtain ⟨y, hy⟩ := exists_ne (0 : V 4)
  have hr := (hz y hy).1.2
  refine ⟨⟨⟨hf.zero.1, ?_, ?_⟩, hr, ?_⟩, ⟨⟨hf.zero.2, ?_⟩, hr, ?_⟩⟩
  · intro x
    by_cases hx : x = 0
    · rw [hx, hf.zero.1]; exact Profile.zero
    rw [(hf.germ hm hx).1.eq_of_nhds]
    exact (hz x hx).1.1.profile _
  · intro x p hx
    exact ((hz x hx).1.1.contDiffAt hx).congr_of_eventuallyEq (uncur_germ (hf.germ hm hx).1)
  · intro x p hx
    rw [pnorm_germ (hf.germ hm hx).1]
    exact (hz x hx).1.3 hx
  · intro x hx
    exact ((hz x hx).2.1.contDiffAt hx).congr_of_eventuallyEq (hf.germ hm hx).2
  · intro x hx
    rw [cnorm_congr (hf.germ hm hx).2]
    exact (hz x hx).2.3 hx

namespace Haven

variable [Damping.GasAPI] [StabilityAPI] (hd : Haven k n d f)
include hd

private theorem prism_bound
    (j : ℕ) (hj : j + 8 ≤ k) (hj' : j + 8 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight (max 8 (j + 3)) Ω C →
      ∀ e r, Salty e → srcG 1 (j + 3) e r →
        ∀ Z, Prism d (dress Ω e) Z → outG j (Ω⁻¹ • Z) (K * r) := by
  obtain ⟨B, hb⟩ := hd.retarded
  obtain ⟨M, hm⟩ := exists_gt (Real.log (1 + B))
  obtain ⟨K₁, h₁, hsoft⟩ := soft_cost (j + 3) C M
  obtain ⟨K₂, h₂, hback⟩ := back_cost j C M
  obtain ⟨K₀, hout⟩ := hd.fake_bounds hj hj'
  have h₀ := hout.pos
  refine ⟨2 ^ j * K₂ * (K₀ * (2 ^ (j + 3) * K₁)), by positivity, ?_⟩
  intro Ω h e r he hr Z hz
  have hw := h.lower (le_max_left ..)
  refine (hd.facets hb hw he hz).out hm fun y hy => ?_
  have hcut := he.soft hw M hy
  rw [shard, hd.same_dOutput hcut, mul_assoc, mul_assoc K₀]
  exact mul_out (hback _ (h.lower (by omega)) _ hy)
    (hout.d_bound hcut (dress_src (hsoft _ (h.lower (by omega)) _ hy) hr))

theorem valid (h : OutwardWeight 8 Ω C) (he : Salty e) :
    SolRel Ω d e (halo Ω d e) := by
  obtain ⟨Z, hz⟩ := hd.exists_prism h he
  refine halo_spec (hz.solution h ?_)
  obtain ⟨_, _, hb⟩ := hd.prism_bound 1
    (le_trans (by decide) hd.high) (le_trans (by decide) hd.high') C
  obtain ⟨_, hr⟩ := he
  exact ⟨_, (hb Ω h e _ ⟨_, hr⟩ (srcG_lower (by decide) hr) Z hz).1⟩

theorem prism_pair (h : OutwardWeight 8 Ω C) (he : Salty e) :
    Prism d (dress Ω e) (Ω • pair Ω d e) :=
  pair_prism (hd.valid h he) h

theorem response_bound
    (j : ℕ) (hj : j + 8 ≤ k) (hj' : j + 8 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight (j + 8) Ω C →
      ∀ e r, Salty e → srcG 1 (j + 3) e r →
        outG j (halo Ω d e, dg Ω d e) (K * r) := by
  obtain ⟨K, hK, hb⟩ := hd.prism_bound j hj hj' C
  refine ⟨K, hK, ?_⟩
  intro Ω h e r he hr
  have hg := hb Ω (h.lower (by omega)) e r he hr _ (hd.prism_pair (h.lower (by omega)) he)
  rw [h.undo'] at hg
  exact hg

theorem pair_facets (hb : Retarded d.1 B) (h : OutwardWeight 8 Ω C) (he : Salty e) :
    Faceted B Ω d e (pair Ω d e) := by
  have hz := hd.facets hb h he (hd.prism_pair h he)
  rw [h.undo'] at hz
  exact hz

theorem dg_germ_shard (hb : Retarded d.1 B)
    (hm : Real.log (1 + B) < M) (h : OutwardWeight 8 Ω C) (he : Salty e) (hx : x ≠ 0) :
    dg Ω d e =ᶠ[𝓝 x] (shard M Ω d e x).2 :=
  ((hd.pair_facets hb h he).germ hm hx).2

theorem dg_center (hb : Retarded d.1 B)
    (hm : Real.log (1 + B) < M) (h : OutwardWeight 8 Ω C) (he : Salty e) (hx : x ≠ 0) :
    dg Ω d e x = (dOutput 1 d (dress (soft M Ω x) e)).2 x := by
  have hp : 0 ≤ M := le_trans
    (Real.log_nonneg (le_add_of_nonneg_right hb.nonneg)) hm.le
  rw [(hd.dg_germ_shard hb hm h he hx).eq_of_nhds, shard, Prod.smul_snd,
    Pi.smul_apply', h.back_middle hx hp, one_smul]

/-! ## Linearity and silence -/

theorem ordinary (h : OutwardWeight 8 Ω C) (he : Salty e) (he' : Salty (dress Ω e)) :
    Ω • dg Ω d e = dStressSeed d (dress Ω e) :=
  congrArg Prod.snd (hd.unique_prism (hd.prism_pair h he) (hd.prism he'))

theorem redress {Ω' : V 4 → ℝ} {C' : ℝ}
    (h : OutwardWeight 8 Ω C) (h' : OutwardWeight 8 Ω' C') {e' : Seed}
    (he : Salty e) (he' : Salty e') (heq : dress Ω e = dress Ω' e') :
    Ω • dg Ω d e = Ω' • dg Ω' d e' := by
  have hp := hd.prism_pair h he
  rw [heq] at hp
  exact congrArg Prod.snd (hd.unique_prism hp (hd.prism_pair h' he'))

theorem dg_add (h : OutwardWeight 8 Ω C) {e' : Seed} (he : Salty e) (he' : Salty e') :
    dg Ω d (e + e') = dg Ω d e + dg Ω d e' := by
  obtain ⟨B, hb⟩ := hd.retarded
  obtain ⟨M, hm⟩ := exists_gt (Real.log (1 + B))
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have add (m) : dress m (e + e') = dress m e + dress m e' :=
    Prod.ext (smul_add _ _ _) (smul_add _ _ _)
  rw [Pi.add_apply, hd.dg_center hb hm h (srcG_valid.add_mem he he') hx,
    hd.dg_center hb hm h he hx, hd.dg_center hb hm h he' hx, add,
    hd.dadd (he.soft h _ hx) (he'.soft h _ hx)]
  rfl

theorem dg_smul (h : OutwardWeight 8 Ω C) (he : Salty e) (c : ℝ) :
    dg Ω d (c • e) = c • dg Ω d e := by
  obtain ⟨B, hb⟩ := hd.retarded
  obtain ⟨M, hm⟩ := exists_gt (Real.log (1 + B))
  funext x
  by_cases hx : x = 0
  · simp [hx]
  have mul (m) : dress m (c • e) = c • dress m e :=
    Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)
  rw [Pi.smul_apply, hd.dg_center hb hm h (srcG_valid.smul_mem c he) hx,
    hd.dg_center hb hm h he hx, mul, hd.dsmul (he.soft h _ hx) c]
  rfl

theorem dg_dark (hs : Shoal B R d f) (h : OutwardWeight 8 Ω C)
    (he : Salty e) (hx : radius B x < R) : dg Ω d e x = 0 := by
  by_cases hx' : x = 0
  · simp [hx']
  obtain ⟨M, hm⟩ := exists_gt (Real.log (1 + B))
  rw [hd.dg_center (hd.shoal_retarded hs) hm h he hx']
  exact hd.dstress_zero hs (he.soft h _ hx') hx

theorem dg_unweighted (hs : Shoal B R d f) (h : OutwardWeight 8 Ω C)
    (hΩ : ∀ x, R / 2 < radius B x → Ω x = 1) (he : Salty e) :
    dg Ω d e = dStressSeed d e := by
  have hm (x) (hx : R / 2 < radius B x) : e.1 x = (dress Ω e).1 x := by
    simp [dress, hΩ x hx]
  have hb : dInput 1 d.2 e.2 = dInput 1 d.2 (dress Ω e).2 := by
    funext y
    rcases lt_or_ge (rad y) R with hy|hy
    · simp [dInput, hs.off y hy]
    have hy' : R / 2 < radius B (tx 0 y) :=
      ((half_lt_self hs.pos).trans_le hy).trans_le
        ((rad_launch y).symm.le.trans (rad_le_radius hs.speed.nonneg _))
    simp [dInput, dress, hΩ _ hy']
  have hp : Prism d (dress Ω e) (dOutput 1 d e) := by
    have hp := hd.prism he
    have hf := hd.force_blind hs hm
    exact {
      beam := by rw [← hb, ← hf]; exact hp.beam
      trace := by rw [← hb]; exact hp.trace
      forced := by rw [← hf]; exact hp.forced
      formula := hp.formula.trans (hd.dstress_blind hs hm _)
    }
  have hq : Ω • dg Ω d e = dStressSeed d e :=
    congrArg Prod.snd (hd.unique_prism (hd.prism_pair h he) hp)
  funext x
  rw [← hq, Pi.smul_apply']
  rcases lt_or_ge (radius B x) R with hx|hx
  · rw [hd.dg_dark hs h he hx, smul_zero]
  · rw [hΩ _ ((half_lt_self hs.pos).trans_le hx), one_smul]

theorem silence (hs : Shoal B R d f) : Silence B R d where
  stress _ := hd.stress_zero hs
  d_stress _ he _ := hd.dstress_zero hs he
  blind _ _ _ _ := hd.blind hs
  dg_eq _ _ h hΩ _ he := hd.dg_unweighted hs h hΩ he
  dg_zero _ _ h _ he _ := hd.dg_dark hs h he

end Haven

/-! ## Linear log growth -/

theorem LogBound.nonneg (h : LogBound k e r) : 0 ≤ r := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V 4)
  exact nonneg_of_mul_nonneg_left ((cnorm_nonneg ..).trans (h.1 x hx)) (by positivity)

private theorem local_mul {g : Tensor} (h : CdBall k Ω C) (hg : IsCd k g) (hx : x ≠ 0)
    (hb : cnorm k g x ≤ r * (1 + |ell x|)) :
    cnorm k (Ω • g) x ≤ 2 ^ k * C * r * (1 + |ell x|) := by
  rw [mul_assoc]
  exact (jnorm_smul (h.isCd.unit hx) (hg.unit hx)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (h.bound hx) (by positivity))
    hb (jnorm_nonneg ..) (mul_nonneg (by positivity) h.nonneg))

theorem LogBound.mask (he : LogBound k e r) (hr : (srcG 1 k).mem e)
    (h : CdBall k Ω C) : LogBound k (dress Ω e) (2 ^ k * C * r) := by
  obtain ⟨_, hr⟩ := hr
  refine ⟨fun _ hx => local_mul h hr.1.1 hx (he.1 _ hx), fun y p hy => ?_⟩
  have hb := launch_cd h
  rw [mul_assoc]
  exact (pnorm_lmul hr.2.1 (hb.isCd.contDiffAt hy) hy).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hb.bound hy) (by positivity))
      (he.2 _ _ hy) (jnorm_nonneg ..) (mul_nonneg (by positivity) h.nonneg))

private theorem fake_log [StabilityAPI] (hj : Gate 1 k f) :
    ∃ K : ℝ, 0 < K ∧ ∀ e r, (srcG 1 (k + 8)).mem e → LogBound (k + 8) e r →
      ∀ x, x ≠ 0 →
        cnorm k (dOutput 1 f e).2 x ≤ K * r * (1 + |ell x|) := by
  obtain ⟨N, hN, hp, _⟩ := exists_large_scale
  have hb : Ev (∀ e r, (srcG 1 (k + 8)).mem e → LogBound (k + 8) e r →
      ∀ x, x ≠ 0 →
        cnorm k (dOutput 1 f e).2 x ≤ N * r * (1 + |ell x|)) := by
    refine ev_forall.mpr fun e => ev_forall.mpr fun r =>
      ev_imp.mpr fun hr => ev_imp.mpr fun he =>
      ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have hg : SrcGrowth (k + 8) e r := by
      constructor
      · exact fun y hy => ⟨1, one_pos, filter_all _ => by
          rw [one_mul, abs_of_nonneg (cnorm_nonneg ..)]
          exact ((¡he).1 y ¡hy).trans (le_abs_self _)⟩
      · exact fun y p hy => ⟨1, one_pos, filter_all _ => by
          rw [one_mul, abs_of_nonneg (show 0 ≤ pnorm _ _ _ _ from jnorm_nonneg ..)]
          exact ((¡he).2 y p ¡hy).trans (le_abs_self _)⟩
    obtain ⟨c, _, hc⟩ := (hj.growth hr hg x hx).2
    filter_upwards [he, hc, hN c] with _ he hc hn
    have hn' : 0 ≤ r * (1 + |ell x|) := mul_nonneg he.nonneg (by positivity)
    rw [abs_of_nonneg hn'] at hc
    rw [mul_assoc]
    exact (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_right hn hn'))
  exact ev_const.mp (filter_all _ => ⟨N, ¡hp, ¡hb⟩)

theorem Haven.response_log [Damping.GasAPI] [StabilityAPI] (hd : Haven k n d f)
    (j : ℕ) (hj : j + 8 ≤ k) (hj' : j + 8 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight (j + 8) Ω C →
      ∀ e r, (srcG 1 (j + 8)).mem e → LogBound (j + 8) e r →
        ∀ x, x ≠ 0 → cnorm j (dg Ω d e) x ≤ K * r * (1 + |ell x|) := by
  obtain ⟨B, hb⟩ := hd.retarded
  obtain ⟨M, hm⟩ := exists_gt (Real.log (1 + B))
  obtain ⟨K₁, h₁, hsoft⟩ := soft_cost (j + 8) C M
  obtain ⟨K₂, h₂, hback⟩ := back_cost j C M
  obtain ⟨K₀, h₀, hlog⟩ := fake_log (hd.gate hj hj')
  obtain ⟨_, hbnd⟩ := hd.fake_bounds hj hj'
  refine ⟨2 ^ j * K₂ * (K₀ * (2 ^ (j + 8) * K₁)), by positivity, ?_⟩
  intro Ω h e r he hl x hx
  have hw := h.lower (show 8 ≤ _ by omega)
  have he8 : Salty e := he.imp fun _ => srcG_lower (by omega)
  have hc := he8.soft hw M hx
  obtain ⟨_, hr⟩ := he
  have hs := hsoft _ h x hx
  have hg := dress_src hs hr
  have hout := hbnd.d_bound hc (srcG_lower (by omega) hg)
  rw [cnorm_congr (hd.dg_germ_shard hb hm hw he8 hx), shard, hd.same_dOutput hc,
    Prod.smul_snd, mul_assoc (2 ^ j * K₂) _ r, mul_assoc K₀]
  exact local_mul (hback _ (h.lower (by omega)) x hx) hout.2.1 hx
    (hlog _ _ ⟨_, hg⟩ (hl.mask ⟨_, hr⟩ hs) x hx)

/-! ## Locality -/

theorem dilate_dress (a : ℝ) (Ω : V 4 → ℝ) (e : Seed) :
    dilate a (dress Ω e) = dress (dilate a Ω) (dilate a e) := by
  refine Prod.ext rfl ?_
  funext y
  change Ω (tx 0 (a • y)) • _ = Ω (a • tx 0 y) • e.2 (a • y)
  rw [← tx_smul, mul_zero]

theorem dilate_soft {a : ℝ} (ha : 0 < a) (hy : y ≠ 0) :
    dilate a (soft M Ω (a • y)) = soft M (dilate a Ω) y := by
  funext x
  by_cases hx : x = 0
  · simp [hx, dilate_apply]
  have hxa := smul_ne_zero ha.ne' hx
  have hd : down (ell (a • y) + M) (a • x) = down (ell y + M) x := by
    simp only [down, up, Pi.sub_apply, puncture_eq _ hxa, puncture_eq _ hx, Pi.one_apply,
      ell_scale ha hx, ell_scale ha hy, add_assoc, add_sub_add_left_eq_sub]
  rw [dilate_apply, soft_apply, soft_apply, hd, dilate_apply, dilate_apply]

theorem scroll_bound (he : srcG 1 k e r) (i) : srcG 1 k (scroll i e) r :=
  ⟨CdBall.recenter he.1 i, PhaseBall.scroll he.2 i⟩

theorem gate_scroll {e : Hy Seed} (h : Gate 1 k e) (i : Hy ℤ) :
    Gate 1 k (scroll i e) where
  kind := h.kind
  modeled j := by
    simpa only [scroll_fst, ← scroll_field, ← scroll_add] using h.modeled (j + i)
  src := h.src.map (.of_forall fun _ hr => scroll_bound hr i)

private theorem dress_close {e e' : Hy Seed} {w w' : Hy (V 4 → ℝ)}
    (he : Close e e') (he' : e' ≲g[srcG 1 8] 1)
    (hw : ∀ x : V 4, w x ≲ 1) (hc : ∀ x : V 4, w x - w' x ≺₀ 1) :
    Close (dress w e) (dress w' e') := by
  obtain ⟨K, _, hk⟩ := srcG_valid.evValid.bound_iff.mp he'
  simp only [abs_one, mul_one] at hk
  constructor
  · intro x
    have hg : ‖e'.1 x‖ ≲ 1 :=
      bound_one_iff.mpr ⟨K, hk.mono fun hk => by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact CdBall.eval hk.1 _⟩
    have h1 : ‖w x • (e.1 x - e'.1 x)‖ ≺₀ 1 := by
      have h := (hw x).mul_little (he.1 x)
      simp only [one_mul] at h
      exact (Bound.of_abs_le (.of_forall (by simp [norm_smul]))).trans_little h
    have h2 : ‖(w x - w' x) • e'.1 x‖ ≺₀ 1 := by
      have h := (hc x).mul_bound hg
      simp only [one_mul] at h
      exact (Bound.of_abs_le (.of_forall (by simp [norm_smul]))).trans_little h
    change ‖w x • e.1 x - w' x • e'.1 x‖ ≺₀ 1
    refine (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)).trans_little (h1.add h2)
    intro
    rw [smul_sub, sub_smul]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · intro y p
    have hg : e'.2 y p ≲ 1 :=
      bound_one_iff.mpr ⟨K, hk.mono fun hk => PhaseBall.abs_le hk.2⟩
    simpa [dress, mul_sub, sub_mul] using
      ((hw (tx 0 y)).mul_little (he.2 y p)).add ((hc (tx 0 y)).mul_bound hg)

theorem RaysMatch.soft {W W' : Hy (V 4 → ℝ)} (h : RaysMatch W W')
    (M : ℝ) (hy : y ≠ 0) (x : V 4) :
    soft M W y x - soft M W' y x ≺₀ 1 := by
  by_cases hx : x = 0
  · simp [hx, Little.zero]
  simp only [soft_apply, ← mul_sub]
  simpa only [one_mul] using (Bound.const _).mul_little (h x y hx hy)

namespace Haven

variable [Damping.GasAPI] [StabilityAPI]

/-- Prepare to compare outputs at a pair of windows. We use facets,
transfer to the auxiliary background, then scroll, so we can apply
the locality estimate at gates. -/
private theorem observe (hd : Haven k n d f)
    (hb : Retarded d.1 B) (hm : Real.log (1 + B) < M) (hx : x ≠ 0)
    (i : Hy ℤ) {W : Hy (V 4 → ℝ)} {u : Hy Seed}
    (hw : Ev (OutwardWeight 8 W C)) (hu : u ≲g[srcG 1 8] 1) :
    let m : Hy (V 4 → ℝ) := soft M (scroll i W) x
    let v : Hy Seed := dress m (scroll i u)
    Gate 1 0 (scroll i f) ∧
    scroll i u ≲g[srcG 1 8] 1 ∧
    (∀ z : V 4, m z ≲ 1) ∧
    v ≲g[srcG 1 8] 1 ∧
    Ev (scroll i (dg W d u) x = (dOutput 1 (scroll i f) v).2 x) := by
  intro m v
  obtain ⟨D, hD, hsoft⟩ := soft_cost 8 C M
  have hgu : scroll i u ≲g[srcG 1 8] 1 :=
    hu.map (.of_forall fun _ hr => scroll_bound hr i)
  have hdu : Ev (dy i x ≠ 0) := .of_forall (by simp [hx])
  have hdil : Ev (m = scroll i (soft M W (dy i x))) :=
    .of_forall (dilate_soft (show 0 < (2 : ℝ) ^ i by positivity) hx).symm
  have hcd : Ev (CdBall 8 m D) := by
    filter_upwards [hw, hdu, hdil] with _ hw hdu he
    rw [he]
    exact (hsoft _ hw _ hdu).recenter i
  refine ⟨gate_scroll (hd.gate (le_trans (by decide) hd.high)
    (le_trans (by decide) hd.high')) i, hgu, ?_, ?_, ?_⟩
  · exact fun z => bound_one_iff.mpr ⟨D, hcd.mono fun hb => hb.eval z⟩
  · obtain ⟨K, hK, hk⟩ := srcG_valid.evValid.bound_iff.mp hgu
    refine srcG_valid.evValid.bound_iff.mpr ⟨2 ^ 8 * D * K, by positivity, ?_⟩
    filter_upwards [hcd, hk] with _ hc hk
    rw [mul_assoc _ K]
    exact dress_src hc hk
  · filter_upwards [hw, hdu, hdil, hu.mem] with _ hw hdu he hu
    have hs := Salty.soft hu hw M hdu
    have hl : scroll i (dOutput 1 f (dress (soft M W (dy i x)) u)) =
        dOutput 1 (scroll i f) v := by
      rw [scroll, hd.fake_law.dilate_dOutput (by positivity) hs, dilate_dress]
      dsimp only [v]
      rw [he]
      rfl
    rw [scroll_apply, hd.dg_center hb hm hw hu hdu, hd.same_dOutput hs, ← hl]
    rfl

theorem response_locality {n' : ℕ} {d' f' : Seed}
    (hd : Haven k n d f) (hd' : Haven k' n' d' f')
    {i i' : Hy ℤ} {W W' : Hy (V 4 → ℝ)} {C C' : ℝ} {u u' : Hy Seed}
    (hw : Ev (OutwardWeight 8 W C)) (hw' : Ev (OutwardWeight 8 W' C'))
    (hu : u ≲g[srcG 1 8] 1) (hu' : u' ≲g[srcG 1 8] 1)
    (hf : Close (scroll i f) (scroll i' f'))
    (hr : RaysMatch (scroll i W) (scroll i' W'))
    (hc : Close (scroll i u) (scroll i' u'))
    (x : V 4) :
    ‖scroll i (dg W d u) x - scroll i' (dg W' d' u') x‖ ≺₀ 1 := by
  by_cases hx : x = 0
  · simp [hx, scroll_apply, Little.zero]
  obtain ⟨B, hb⟩ := hd.retarded
  obtain ⟨B', hb'⟩ := hd'.retarded
  obtain ⟨M, hm⟩ := exists_gt (max (Real.log (1 + B)) (Real.log (1 + B')))
  obtain ⟨hg, _, hv, he, heq⟩ := hd.observe hb (max_lt_iff.mp hm).1 hx i hw hu
  obtain ⟨hg', hgu', _, he', heq'⟩ := hd'.observe hb' (max_lt_iff.mp hm).2 hx i' hw' hu'
  have hl := (hg.matches_d hg' hf he he' (dress_close hc hgu' hv (hr.soft M hx))
    x (.of_forall hx) (.const _)).2
  refine (Bound.of_ev_eq ?_).trans_little hl
  filter_upwards [heq, heq'] with _ h h'
  rw [h, h', cnorm_zero]
  rfl

end Haven

end

variable {k n : ℕ} {d f e : Seed} {Ω : V 4 → ℝ} {a c B R C : ℝ}

/-! ## Dilation -/

namespace Haven

variable [Damping.GasAPI] [StabilityAPI] (hd : Haven k n d f)
include hd

omit [StabilityAPI] in
theorem uniqueness {b : Launch} {F U : Light} (hu : SolWith d.1 b F U) :
    ∃! U, SolWith d.1 b F U :=
  ⟨U, hu, fun _ hv => hd.unique (standard hv) (standard hu)⟩

theorem dilation (ha : 0 < a) : dilate a (output 1 d) = output 1 (dilate a d) :=
  dilate_output ha (hd.uniqueness hd.sol)

theorem dilation_d (ha : 0 < a) (he : Salty e) :
    dilate a (dOutput 1 d e) = dOutput 1 (dilate a d) (dilate a e) :=
  dilate_dOutput ha (hd.uniqueness hd.sol) (hd.uniqueness (hd.dsol he))

theorem dilation_dg (h : OutwardWeight 8 Ω C)
    (ha : 0 < a) (hd' : dilate a d = d) (hw : ∀ x, x ≠ 0 → Ω (a • x) = c * Ω x)
    (he : Salty e) :
    dilate a (dg Ω d e) = dg Ω d (dilate a e) := by
  have hs : Scales (srcG 1 8) := cdGauge_scales.prod phaseGauge_scales
  obtain ⟨B, hb⟩ := hd.retarded
  obtain ⟨M, hm⟩ := exists_gt (Real.log (1 + B))
  funext x
  by_cases hx : x = 0
  · simp [hx, dilate_apply]
  have hxa := smul_ne_zero ha.ne' hx
  have hc : c ≠ 0 := left_ne_zero_of_mul (hw x hx ▸ (h.pos (a • x)).ne')
  have heq : soft M (dilate a Ω) x = soft M Ω x := by
    funext z
    by_cases hz : z = 0
    · simp [hz]
    rw [soft_apply, soft_apply, dilate_apply, dilate_apply, hw x hx, hw z hz,
      mul_div_mul_left _ _ hc]
  rw [dilate_apply, hd.dg_center hb hm h he hxa, hd.dg_center hb hm h (hs.mem ha he) hx,
    ← dilate_apply a (dOutput _ _ _).2 x, ← dilate_snd, hd.dilation_d ha (he.soft h _ hxa), hd',
    dilate_dress, dilate_soft ha hx, heq]

end Haven

/-! ## Conservation -/

namespace Haven
variable [Damping.GasAPI] [StabilityAPI] (hd : Haven k n d f)
include hd

theorem dStress_cd (he : Salty e) : IsCd 1 (dStressSeed d e) := by
  obtain ⟨_, hb⟩ := hd.fake_bounds (j := 1) (le_trans (by decide) hd.high)
    (le_trans (by decide) hd.high')
  obtain ⟨_, hr⟩ := he
  change IsCd 1 (dOutput 1 d e).2
  rw [hd.same_dOutput ⟨_, hr⟩]
  exact (hb.d_bound ⟨_, hr⟩ (srcG_lower (by decide) hr)).2.1

variable [Conservation] [Gravity.API]

omit [Gravity.API] in
theorem conserved (he : Salty e) :
    divert d.1 (dStressSeed d e) + divertLin d.1 e.1 (stressSeed d) = 0 := by
  obtain ⟨_, hb⟩ := hd.fake_bounds_zero
  have hf := hb.sound.divert_dOutput (.inl rfl) (srcG_mem.mp hb.mem).2 he
  rw [← hd.same_dOutput he, ← hd.same_output] at hf
  change divert f.1 (dStressSeed d e) + divertLin f.1 e.1 (stressSeed d) = 0 at hf
  rcases hd.either with rfl | ⟨B, R, hs⟩
  · exact hf
  funext x
  rw [Pi.add_apply]
  by_cases hx : x = 0
  · simp [hx]
  rcases hs.split hx with hx|hx
  · have hu : stressSeed d =ᶠ[𝓝 x] 0 := pocket_germ (fun _ hy => hd.stress_zero hs hy.2) hx
    have hv : dStressSeed d e =ᶠ[𝓝 x] 0 :=
      pocket_germ (fun _ hy => hd.dstress_zero hs he hy.2) hx
    rw [divert_congr (.refl ..) hv, divertLin_congr (.refl ..) (.refl ..) hu,
      (divert_linear _).zero, (divertLin_linear_right ..).map_zero, Pi.zero_apply, add_zero]
  · rw [divert_congr (hs.germ hx) (.refl ..),
      divertLin_congr (hs.germ hx) (.refl ..) (.refl ..)]
    exact congrFun hf x

theorem ward_plain (he : Salty e) (hg : grav d.1 = stressSeed d) :
    divert d.1 (gravLin d.1 e.1 - dStressSeed d e) = 0 := by
  have h₁ : IsCd 3 d.1 := cd_of_mem (srcG_mem.mp hd.src).1
    (by exact_mod_cast (le_trans (by decide : 3 ≤ 20) hd.high'))
  have h₂ : IsCd 3 e.1 := cd_of_mem (srcG_mem.mp he).1 (by norm_num)
  have h := Gravity.API.bianchi_lin hd.base.good h₁ h₂
  rw [hg] at h
  rw [(divert_linear _).sub (gravLin_isCd hd.base.good h₁ h₂) (hd.dStress_cd he)]
  exact sub_eq_zero.mpr (add_right_cancel (h.trans (hd.conserved he).symm))

theorem ward (h : OutwardWeight 8 Ω C) (he : Salty e)
    (hg : grav d.1 = stressSeed d) :
    divert d.1 (gravLin d.1 (Ω • e.1) - Ω • dg Ω d e) = 0 := by
  obtain ⟨B, hb⟩ := hd.retarded
  funext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨R, hR⟩ := exists_gt (radius B x)
  obtain ⟨e', he', hs⟩ := he.cuttable h hb.nonneg R
  have hv : EqOn (Ω • dg Ω d e) (dStressSeed d e') (pocket B R) :=
    hb.secondary (hd.prism_pair h he) (hd.prism he') hs
  have hu : EqOn (gravLin d.1 (Ω • e.1)) (gravLin d.1 e'.1) (pocket B R) :=
    fun _ hy => gravLin_congr (.refl ..) (pocket_germ hs.metric hy)
  have hx' : x ∈ pocket B R := ⟨hx, hR⟩
  rw [divert_congr (.refl ..) ((pocket_germ hu hx').sub (pocket_germ hv hx')),
    hd.ward_plain he' hg]

theorem buildResponse (h : OutwardWeight 8 Ω C) : Response d Ω where
  solved _ := hd.valid h
  reading _ he := (hd.prism_pair h he).beam.toShellReading
  add _ _ := hd.dg_add h
  smul _ := hd.dg_smul h
  dilates _ ha hd' _ hw _ := hd.dilation_dg h ha hd' hw
  ordinary _ := hd.ordinary h
  ward _ := hd.ward h

theorem buildLaw : HavenLaw d f where
  output_eq := hd.same_output
  dOutput_eq _ := hd.same_dOutput
  dilate_output _ := hd.dilation
  dilate_dOutput _ ha _ := hd.dilation_d ha
  silence _ _ := hd.silence
  solved := hd.sol
  genuine := hd.genuine_eq
  unique _ _ _ _ := hd.compare
  response _ _ := hd.buildResponse
  redress _ _ _ _ h h' _ _ := hd.redress h h'

end Haven

/-! ## Smoothing -/

variable {M s t r : ℝ}

theorem fake_smooth [SmoothingAPI] (hg : SobGate s f) :
    ∃ C : ℝ, 0 < C ∧ ∀ e r, (srcG 1 12).mem e → srcH s e r →
      hLoc (s + 1 / 1000) (dStressSeed f e) (C * r) := by
  have hq : (hLoc (s + 1 / 1000) : Gauge Tensor).Valid := loc_valid _
  obtain ⟨C, hC, hb⟩ := hq.extract_bound
    (fun i : Seed × ℝ => (srcG 1 12).mem i.1 ∧ srcH s i.1 i.2)
    (fun i => dStressSeed f i.1) Prod.snd
    (fun _ hi => hg.linear (ev_and.mp hi).1 (.of_ball (ev_and.mp hi).2))
  refine ⟨C, hC, fun e r he hr => ?_⟩
  simpa only [abs_of_nonneg (phaseGauge_valid.nonneg hr.2)] using hb (e, r) ⟨he, hr⟩

section
variable [DilationAPI] [Micro.TorBoxAPI]

theorem mask_loc (ht : 0 ≤ t) (hle : t ≤ s + 1) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {w : V 4 → ℝ} {g : Tensor} {r},
      CdBall (⌈s⌉₊+40) w C → hLoc t g r → hLoc t (w • g) (K * r) := by
  have hp : Micro.SobProd 4 ↑(⌈s⌉₊+40 : ℕ) t t :=
    .inl (by push_cast; exact ⟨by positivity, by linarith [Nat.le_ceil s], le_rfl,
      by linarith [Nat.le_ceil s]⟩)
  obtain ⟨K, hK, hb⟩ := bilin_loc_bound (ContinuousLinearMap.lsmul ℝ (E := EAlg.Ten ℝ) ℝ) hp
  obtain ⟨D, hD, hd⟩ := cd_loc_bound (n := 4) (E := ℝ) (⌈s⌉₊+40)
  refine ⟨K * (D * C), by positivity, fun hw hg => ?_⟩
  rw [mul_assoc]
  exact hb (hd hw) hg

theorem dress_srcH (hs : 0 ≤ s) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {w : V 4 → ℝ} {e : Seed} {r},
      CdBall (⌈s⌉₊+40) w C → srcH s e r → srcH s (dress w e) (K * r) := by
  obtain ⟨K, hK, hb⟩ := mask_loc (s := s) (t := s + 1) (by positivity) le_rfl hC
  refine ⟨max K (2 ^ (⌈s⌉₊+15) * C), lt_max_of_lt_left hK, fun hw he => ?_⟩
  have hr := phaseGauge_valid.nonneg he.2
  exact ⟨(loc_valid _).mono (hb hw he.1) (mul_le_mul_of_nonneg_right (le_max_left ..) hr),
    phaseGauge_valid.mono (PhaseBall.lmul he.2 (launch_cd (hw.lower (by omega))))
      (mul_le_mul_of_nonneg_right (le_max_right ..) hr)⟩

end

def Covers (B M : ℝ) : Prop :=
  ∀ j : ℤ, ∃ y : V 4, y ≠ 0 ∧ ∀ x ∈ spotBand, dy j x ∈ window B M y

theorem exists_covers (B : ℝ) : ∃ M, Covers B M := by
  obtain ⟨y, hy⟩ := exists_ne (0 : V 4)
  obtain ⟨a, ha⟩ := exists_gt (max (shift (-3) - ell y) (ell y - shift (-6)))
  refine ⟨Real.log (1 + B) + a, fun j => ⟨dy j y, by simpa, fun x hx => ⟨by simpa using hx.1, ?_⟩⟩⟩
  rw [ell_dy hx.1, ell_dy hy, add_sub_add_right_eq_sub]
  obtain ⟨ha, ha'⟩ := max_lt_iff.mp ha
  gcongr
  exact abs_lt.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩

theorem Faceted.loc {Z : Light × Tensor}
    (hf : Faceted B Ω d e Z) (hm : Covers B M)
    (hz : ∀ y, y ≠ 0 → hLoc s (shard M Ω d e y).2 r) :
    hLoc s Z.2 r := by
  refine ⟨hf.zero.2, fun j => ?_⟩
  obtain ⟨y, hy, hc⟩ := hm j
  have he : spot j Z.2 = spot j (shard M Ω d e y).2 :=
    look_congr j (fun x hx => (hf.agrees M hy).2 (hc x (support_spotIn hx)))
  rw [he]
  exact (hz _ hy).bound j

variable [Damping.GasAPI] [StabilityAPI] [SmoothingAPI] [DilationAPI] [Micro.TorBoxAPI]

theorem Haven.response_smoothing (hd : Haven k n d f)
    (s : ℝ) (hs : 0 ≤ s) (hk : gasBudget ⌈s⌉₊ ≤ k) (hn : ⌈s⌉₊ + 15 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Ω, OutwardWeight (⌈s⌉₊+40) Ω C →
      ∀ e r, (srcG 1 12).mem e → srcH s e r →
        hLoc (s + 1 / 1000) (dg Ω d e) (K * r) := by
  obtain ⟨B, hb⟩ := hd.retarded
  obtain ⟨M, hm⟩ := exists_covers B
  obtain ⟨C₁, h₁, hsoft⟩ := soft_cost (⌈s⌉₊+40) C M
  obtain ⟨C₂, h₂, hback⟩ := back_cost (⌈s⌉₊+40) C M
  obtain ⟨K₁, hK₁, hin⟩ := dress_srcH hs h₁
  obtain ⟨K₂, hK₂, hout⟩ := mask_loc (s := s) (t := s + 1 / 1000) (by positivity) (by linarith only) h₂
  obtain ⟨K₀, hK₀, hfake⟩ := fake_smooth (.of_higher hs hd.modeled
    (srcG_valid.bound_const hd.src') hk hn)
  refine ⟨K₂ * (K₀ * K₁), by positivity, ?_⟩
  intro Ω h e r he hr
  have hw := h.lower (show 8 ≤ _ by omega)
  have he8 : Salty e := he.imp fun _ => srcG_lower (by decide)
  refine (hd.pair_facets hb hw he8).loc hm fun y hy => ?_
  obtain ⟨_, he⟩ := he
  have hs' := hsoft _ h y hy
  rw [shard, hd.same_dOutput (he8.soft hw _ hy), mul_assoc, mul_assoc K₀]
  exact hout (hback _ h y hy)
    (hfake _ _ ⟨_, dress_src (hs'.lower (by omega)) he⟩ (hin hs' hr))

theorem buildGasTheory [Conservation] [Gravity.API] : GasTheory where
  law h := h.buildLaw
  bound h := h.response_bound
  log_bound h := h.response_log
  smoothing h := h.response_smoothing
  locality h h' := h.response_locality h'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Carve.buildGasTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve
