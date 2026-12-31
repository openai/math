module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Faint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyStrip

/-!
# Small-jet calculus in a lab window

A window (slab around the observation time) will run for a few periods,
and we allow some leeway for moving samples around. We work in a slightly
larger slab (`Veil`), within a time of order d⁻⁴, up to subpower losses.

`Mist` estimates all jets of a field in a Veil by a given power,
with derivative losses on an allowed width scale.
Such estimates improve to the amplitude one can show for the zeroth order
values, by interpolation including at the wall.

We will use this for the slack estimates, *not* for terms at critical
order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

variable [Zoom]

structure Veil (s : Hy ℝ) (x : Hy (V 4)) : Prop where
  wall : Ev (0 ≤ defZ x)
  time : RPrice (-4) (x 0 - s)

namespace Veil
open Ultra.Extensions

variable {s t : Hy ℝ} {x y z : Hy (V 4)}

open Metric

omit [Zoom] in
theorem mem {x} : x ∈ tube ↔ rad (sp x) ≤ 1 := by
  rw [rad, Real.sqrt_le_iff, and_iff_right zero_le_one, one_pow]
  rfl

omit [Zoom] in
theorem convex : Convex ℝ tube := by
  intro x hx y hy a b ha hb he
  rw [mem, sp_add, sp_smul, sp_smul]
  refine (rad_add_le ..).trans ?_
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  simpa only [mul_one, he] using add_le_add (mul_le_mul_of_nonneg_left (mem.mp hx) ha)
    (mul_le_mul_of_nonneg_left (mem.mp hy) hb)

omit [Zoom] in
theorem near_sp (hx : Ev (0 ≤ defZ x)) : ∃ z, Near (𝓝 z) (sp x) := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall 0 1).exists_near (hx.mono fun hx =>
    mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans (mem.mp (Strip.tube_iff.mpr hx))))
  exact ⟨_, hz⟩

theorem space (hx : Veil s x) : RPrice 0 (sp x) :=
  let ⟨_, hz⟩ := near_sp hx.wall; .via_near hz

theorem recenter (hx : Veil s x) (h : RPrice (-4) (s - t)) : Veil t x :=
  ⟨hx.wall, hx.time.sub_trans h⟩

theorem anchor (hx : Veil s x) : RPrice (-4) (x - tx s 0) :=
  (RPrice.map (hx.time.pair (hx.space.mono (by norm_num))) (txCLE 3).toContinuousLinearMap).congr
    (.of_forall (show tx _ _ = _ by rw [← tx_sp x, ← tx_sub, sub_zero, sp_tx, tx_zero]))

theorem drift (hx : Veil s x) (hy : Ev (0 ≤ defZ y)) (h : RPrice (-4) (y - x)) :
    Veil s y :=
  ⟨hy, (h.of_norm_le (.of_forall (norm_le_pi_norm (y - x) 0))).sub_trans hx.time⟩

theorem seg (hx : Veil s x) (hy : Veil s y) (hz : Ev (z ∈ segment ℝ x y)) :
    Veil s z := by
  refine hx.drift ?_ ((hy.anchor.sub_trans hx.anchor.sub_symm).of_norm_le ?_)
  · filter_upwards [hx.wall, hy.wall, hz] with _ hx hy hz using
      Strip.tube_iff.mp (convex.segment_subset (Strip.tube_iff.mpr hx) (Strip.tube_iff.mpr hy) hz)
  · exact hz.mono fun hz => (mem_closedBall_iff_norm.mp
      (segment_subset_closedBall_left x y hz)).trans_eq (dist_eq_norm' ..)

theorem cone (hx : Veil s x) : InterpCone thin (Veil s) x 1 := by
  have hc : Continuous (fun v : V 4 => rad (sp v)) :=
    continuous_rad.comp (continuous_pi (fun _ => continuous_apply _))
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds (show rad (sp (0 : V 4)) < 1 by
      rw [sp_zero, rad_zero]; exact zero_lt_one)))
  have he' : 1 ≲[thin] ε := by
    simpa only [inv_mul_cancel₀ hε.ne', one_mul] using
      (Budget.Bound.const ε⁻¹).mul (Budget.Bound.refl ε)
  let o : Hy (V 4) := tx (x 0) 0
  let D : Hy (Set (V 4)) := tube ∩ closedBall o (1 + ε)
  have hxo : Ev (‖x - o‖ ≤ 1) := hx.wall.mono fun hx => by
    rw [show x - o = tx 0 (sp x) by
      calc
        _ = tx (x 0) (sp x) - tx (x 0) 0 := by rw [tx_sp]
        _ = _ := by rw [← tx_sub, sub_zero, sub_self],
      norm_tx, norm_zero]
    exact max_le zero_le_one ((norm_le_rad _).trans (mem.mp (Strip.tube_iff.mpr hx)))
  have hi : InterpCone thin (fun z => Ev (z ∈ D)) x ε := by
    refine .of_convex (.of_forall (fun [UIdx] => convex.inter (convex_closedBall ..))) (.of_forall hε.le)
      ?_ (x := o) ?_ ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) hxo).trans he')
    · filter_upwards [hx.wall, hxo] with _ hx ho using
        ⟨Strip.tube_iff.mpr hx, mem_closedBall_iff_norm.mpr (ho.trans (le_add_of_nonneg_right hε.le))⟩
    · refine .of_forall fun [UIdx] {y} hy => ⟨mem.mpr ?_, (mem_ball.mp hy).le.trans (le_add_of_nonneg_left zero_le_one)⟩
      have : rad (sp (y - o)) < 1 := he (mem_ball_zero_iff.mpr (mem_ball_iff_norm.mp hy))
      simpa only [o, sp_sub, sp_tx, sub_zero] using this.le
  have ho : RPrice 0 (x - o) := .of_le (by simp only [stepR_zero]; exact hxo)
  refine (hi.scale he').mono fun y hy => hx.drift (hy.mono fun h => Strip.tube_iff.mp h.1) ?_
  have : RPrice 0 (y - o) :=
    (RPrice.const _).of_le_real (hy.mono fun h => mem_closedBall_iff_norm.mp h.2)
  exact (this.sub_trans ho.sub_symm).mono (by norm_num)

end Veil

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- All jets in the slab, at cost r per derivative. -/
def Mist (s : Hy ℝ) (r p : ℝ) (f : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Veil s x → Faint p r f x

namespace Mist

variable {s t : Hy ℝ} {r p q : ℝ} {f g h : Hy (V 4 → E)} {x y : Hy (V 4)}

theorem val (hf : Mist s r p f) (hx : Veil s x) : RPrice p (f x) := (hf _ hx).val

theorem smooth (hf : Mist s r p f) (hx : Veil s x) :
    Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) := (hf _ hx).smooth

theorem congr (hf : Mist s r p f)
    (he : ∀ x : Hy (V 4), Veil s x → Ev (g =ᶠ[𝓝 x] f)) : Mist s r p g :=
  fun x hx => (hf _ hx).congr (he x hx)

theorem eq (hf : Mist s r p f) (he : Ev (f = g)) : Mist s r p g :=
  hf.congr fun _ _ => he.mono fun h => h ▸ EventuallyEq.rfl

theorem recenter (hf : Mist s r p f) (h : RPrice (-4) (s - t)) : Mist t r p f :=
  fun _ hx => hf _ (hx.recenter h.sub_symm)

theorem mono (hf : Mist s r p f) (le : q ≤ p) : Mist s r q f :=
  fun _ hx => (hf _ hx).mono le

theorem narrow (hf : Mist s r p f) (le : r ≤ q) : Mist s q p f :=
  fun _ hx => (hf _ hx).narrow le

theorem add (hf : Mist s r p f) (hg : Mist s r p g) : Mist s r p (f + g) :=
  fun _ hx => (hf _ hx).add (hg _ hx)

theorem sub (hf : Mist s r p f) (hg : Mist s r p g) : Mist s r p (f - g) :=
  fun _ hx => (hf _ hx).sub (hg _ hx)

theorem const {c : Hy E} (hc : RPrice p c) : Mist s r p (fun _ => c) :=
  fun _ _ => .const hc

theorem zero : Mist s r p (E := E) 0 := const RPrice.zero

theorem neg (hf : Mist s r p f) : Mist s r p (-f) :=
  (zero.sub hf).eq (.of_forall (zero_sub _))

theorem sub_symm (hf : Mist s r p (f - g)) : Mist s r p (g - f) :=
  hf.neg.eq (.of_forall (neg_sub _ _))

theorem sub_trans (hf : Mist s r p (f - g)) (hg : Mist s r p (g - h)) : Mist s r p (f - h) :=
  (hf.add hg).eq (.of_forall (sub_add_sub_cancel ..))

theorem map (hf : Mist s r p f) (L : E →L[ℝ] F) : Mist s r p (fun y => L (f y)) :=
  fun _ hx => (hf _ hx).map L

protected theorem fderiv (hf : Mist s r p f) : Mist s r (p - r) (fderiv ℝ f) :=
  fun _ hx => (hf _ hx).fderiv

theorem pair {g : Hy (V 4 → F)} (hf : Mist s r p f) (hg : Mist s r p g) :
    Mist s r p (fun y => (f y, g y)) :=
  fun _ hx => (hf _ hx).pair (hg _ hx)

theorem bilinear {g : Hy (V 4 → F)} (hf : Mist s r p f) (hg : Mist s r q g)
    (L : E →L[ℝ] F →L[ℝ] G) :
    Mist s r (p + q) (fun y => L (f y) (g y)) :=
  fun _ hx => (hf _ hx).bilinear (hg _ hx) L

theorem smul {a : Hy (V 4 → ℝ)} (ha : Mist s r p a) (hf : Mist s r q f) :
    Mist s r (p + q) (a • f) :=
  fun _ hx => (ha _ hx).smul (hf _ hx)

theorem scale {c : Hy ℝ} (hf : Mist s r q f) (hc : RPrice p c) :
    Mist s r (p + q) (c • f) :=
  (const hc).smul hf

theorem interp (hf : Mist s r p f) (hr : 0 ≤ r)
    (hb : ∀ x : Hy (V 4), Veil s x → RPrice q (f x)) : Mist s r q f := by
  intro x hx
  have : stepR r ≲[thin] 1 := by simpa only [stepR_zero] using stepR_thin_iff.mpr hr
  exact .interpolate (hx.cone.scale this) hf hb

theorem mvt (hf : Mist s r p f) (hx : Veil s x) (hy : Veil s y)
    (h : RPrice q (y - x)) : RPrice (p - r + q) (f y - f x) :=
  Faint.mvt (fun _ hz => hf _ (hx.seg hy hz)) (.of_forall (fun [UIdx] => convex_segment ..))
      (.of_forall (left_mem_segment ..)) (.of_forall (right_mem_segment ..)) h

theorem deviation (hf : Mist s r p f) (hx : Veil s x) (hy : Veil s y)
    (h : RPrice q (y - x)) :
    RPrice (p - r - r + q + q) (f y - f x - fderiv ℝ f x (y - x)) :=
  Faint.deviation (fun _ hz => hf _ (hx.seg hy hz)) (.of_forall (fun [UIdx] => convex_segment ..))
    (.of_forall (left_mem_segment ..)) (.of_forall (right_mem_segment ..)) (fun _ hz =>
      h.of_norm_le (hz.mono fun hz =>
        (mem_closedBall_iff_norm.mp (segment_subset_closedBall_left x y hz)).trans_eq
        (dist_eq_norm' ..)))

omit [Zoom] in
private theorem exists_cap (s : ℝ) : ∃ c : V 4 → V 4, ContDiff ℝ ∞ c ∧
    (∀ y, defZ (c y) = defZ y) ∧ (∀ y, |(c y) 0 - s| ≤ 2) ∧
    ∀ y, y 0 = s → c =ᶠ[𝓝 y] id := by
  let b := fun z : V 4 => 2 - (z 0 - s)^2
  have h₀ : ContDiff ℝ ∞ (fun z : V 4 => z 0 - s) :=
    (contDiff_apply ℝ ℝ 0).sub contDiff_const
  have hb : ContDiff ℝ ∞ b := contDiff_const.sub (h₀.pow _)
  refine ⟨fun z => tx (s + Real.smoothTransition (b z) * (z 0 - s)) (sp z),
    (txCLE 3).contDiff.comp ((contDiff_const.add
      ((Real.smoothTransition.contDiff.comp hb).mul h₀)).prodMk contDiff_sp),
    fun _ => by rw [defZ, sp_tx]; rfl, fun y => ?_, fun y hy => ?_⟩
  · dsimp only
    rw [tx_zero, add_sub_cancel_left]
    by_cases h : b y ≤ 0
    · rw [Real.smoothTransition.zero_of_nonpos h, zero_mul, abs_zero]; exact zero_le_two
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_two, sq_abs]
    exact (show (y 0 - s)^2 < 2 from sub_pos.mp (not_le.mp h)).le.trans (by norm_num)
  · have : 1 < b y := by unfold b; rw [hy]; norm_num
    filter_upwards [hb.continuous.continuousAt.eventually (lt_mem_nhds this)] with z hz
    rw [Real.smoothTransition.one_of_one_le hz.le, one_mul, add_sub_cancel, tx_sp]
    rfl

/-- Strip powers of the defining function. -/
theorem strip (hf : Mist s r p f) (hr : 0 ≤ r)
    (hg : ∀ x : Hy (V 4), Veil s x → Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y)) (n : ℕ)
    (he : ∀ x : Hy (V 4), Veil s x → Ev (defZ x ^ n • g x = f x)) :
    Mist s r (p - n * r) g := by
  intro x hx
  refine ⟨hg _ hx, fun k => RPrice.close fun u hu => ?_⟩
  have hu : u < p - ((k+n : ℕ) : ℝ)*r := by
    rwa [Nat.cast_add, add_mul, sub_add_eq_sub_sub_swap]
  obtain ⟨C, _, hC⟩ := exists_jnorm_strip n k E
  refine RPrice.of_le_real (show RPrice u (C * stepR u) by
    simpa only [zero_add] using (RPrice.const C).mul (RPrice.step u)) ?_
  have he : Ev (∀ y ∈ tube, |y 0 - x 0| ≤ 2 →
      ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ g y ∧
      defZ y ^ n • g y = f y ∧ jnorm (k+n) f y ≤ stepR u) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun ht => ?_
    have hy : Veil s y := ⟨hy.mono Strip.tube_iff.mp,
      (((RPrice.const 2).of_le_real ht).mono (by norm_num)).sub_trans hx.time⟩
    filter_upwards [(hf _ hy).cd, hg _ hy, he _ hy, ((hf _ hy).jnorm hr _).le hu]
      with _ hf hg he hb using ⟨hf, hg.self_of_nhds, he, le_trans (le_abs_self _) hb⟩
  filter_upwards [hx.wall, he] with _ hx he
  obtain ⟨c, hc, hz, ht, hi⟩ := exists_cap (x 0)
  have hw y (hy : y ∈ tube) : c y ∈ tube :=
    Strip.tube_iff.mpr (by rw [hz]; exact Strip.tube_iff.mp hy)
  have hj y hy := he (c y) (hw y hy) (ht y)
  have le : ((k+n : ℕ) : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine (iteratedFDeriv_le_jnorm le_rfl).trans ?_
  rw [← jnorm_congr (show g ∘ c =ᶠ[𝓝 x] g from (hi _ rfl).fun_comp g)]
  refine hC (f ∘ c) _
    (fun y hy => ((hj y hy).1.comp _ hc.contDiffAt).of_le le)
    (fun y hy => ((hj y hy).2.1.comp _ hc.contDiffAt).of_le le)
    (fun y hy => by rw [← hz]; exact (hj y hy).2.2.1) _ (Strip.tube_iff.mpr hx) _ ?_
  intro y hy ht
  rw [jnorm_congr (show f ∘ c =ᶠ[𝓝 y] f from (hi _ ht).fun_comp f)]
  exact (he _ hy (by rw [ht, sub_self, abs_zero]; exact zero_le_two)).2.2.2

theorem via (hf : Mist s r p f) (hr : 0 ≤ r)
    (hg : ∀ x : Hy (V 4), Veil s x → Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y))
    (he : ∀ x : Hy (V 4), Veil s x → Ev (f x = g x)) :
    Mist s r p g := by
  simpa only [Nat.cast_zero, zero_mul, sub_zero] using hf.strip hr hg 0
    (fun x hx => (he x hx).mono fun h => by rw [pow_zero, one_smul, h])

end Mist

/-! ### Postcomposition with fixed smooth maps -/

omit [NormedSpace ℝ E] in
theorem RPrice.near_of_sub {x y : Hy E} {a : E} {p : ℝ}
    (h : RPrice p (x - y)) (hy : Near (𝓝 a) y) (hp : 0 < p) :
    Near (𝓝 a) x := by
  simpa only [zero_add, sub_add_cancel] using (h.near_zero hp).add hy

theorem RPrice.smooth {x y : Hy E} {a : E} {p : ℝ}
    (h : RPrice p (x - y)) (hy : Near (𝓝 a) y) (hp : 0 < p)
    {f : E → F} (hf : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z) :
    RPrice p (f x - f y) := by
  have hz (z : Hy E) (hz : Ev (z ∈ segment ℝ y x)) : Near (𝓝 a) z := by
    have : RPrice p (z - y) := h.of_norm_le (hz.mono fun hz =>
      (mem_closedBall_iff_norm.mp (segment_subset_closedBall_left y x hz)).trans_eq (dist_eq_norm' ..))
    exact this.near_of_sub hy hp
  simpa only [sub_zero, zero_add] using
    Faint.mvt (fun z h => .of_near hf (hz z h)) (.of_forall (fun [UIdx] => convex_segment ..))
      (.of_forall (left_mem_segment ..)) (.of_forall (right_mem_segment ..)) h

structure Shade (r : ℝ) (f : Hy (E → F)) (x : Hy E) (a : F) : Prop where
  near : Near (𝓝 a) (f x)
  faint : Faint 0 r f x

namespace Shade

variable {x : Hy E} {f : Hy (E → F)} {a : F} {p r : ℝ}

theorem const {c : Hy F} (hc : Near (𝓝 a) c) : Shade r (fun _ => c) x a :=
  ⟨hc, .const (.via_near hc)⟩

theorem pair {g : Hy (E → G)} {b : G} (hf : Shade r f x a) (hg : Shade r g x b) :
    Shade r (fun y => (f y, g y)) x (a, b) :=
  ⟨hf.near.prodMk hg.near, hf.faint.pair hg.faint⟩

theorem comp {g : F → G} (hf : Shade r f x a)
    (hg : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ g z) :
    Shade r (fun y => g (f y)) x (g a) :=
  ⟨hf.near.map hg.self_of_nhds.continuousAt, (.of_near hg hf.near : Faint ..).comp hf.faint⟩

theorem small (hf : Faint p r f x) (hp : 0 < p) : Shade r f x 0 :=
  ⟨hf.val.near_zero hp, hf.mono hp.le⟩

theorem of_sub {g : Hy (E → F)} (hf : Shade r f x a)
    (hg : Faint p r (g - f) x) (hp : 0 < p) : Shade r g x a :=
  ⟨hg.val.near_of_sub hf.near hp,
    (hf.faint.add (hg.mono hp.le)).congr
      (.of_forall (.of_forall fun _ => (add_sub_cancel ..).symm))⟩

end Shade

variable {r p q : ℝ} {s : Hy ℝ}

theorem Faint.of_shift {f : Hy (E → F)} {x : Hy E} (hv : RPrice p (f x))
    (hs : Faint p r (fun y => f y - f x) x) : Faint p r f x :=
  (hs.add (.const hv)).congr (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

theorem Faint.translate {x c : Hy E} : Faint r r (fun y => (y + c) - (x + c)) x := by
  simp only [add_sub_add_right_eq_sub]
  exact shift

theorem Faint.linear {x : Hy E} (L : E →L[ℝ] F) :
    Faint r r (fun y => L y - L x) x := by
  simpa only [map_sub] using (shift (r := r) (x := x)).map L

theorem Shade.space {x : Hy (V 4)} {z : V 3} (hx : Near (𝓝 z) (sp x)) (hr : 0 ≤ r) :
    Shade r (fun y => sp y) x z :=
  ⟨hx, .of_shift (.via_near hx) ((Faint.linear (spCLM 3)).mono hr)⟩

theorem Mist.time (hr : 0 ≤ r) : Mist s r (-4) (fun y => y 0 - s) := by
  intro x hx
  refine .of_shift hx.time ?_
  simp only [sub_sub_sub_cancel_right]
  exact (Faint.linear (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ)).mono (le_trans (by norm_num) hr)

/-! ### Pullback -/

local notation "Ten" => Mat 4 4
local notation "Field" => V 4 → Ten

def jacLin : (V 4 →L[ℝ] V 4) →L[ℝ] Ten :=
  LinearMap.toContinuousLinearMap {
    toFun L := Matrix.of fun j i => L (Pi.single i 1) j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

/-- Linear map used in pullback at a point (compact metric). -/
def lever (z : Ten × ℝ) : Ten →L[ℝ] Ten :=
  LinearMap.toContinuousLinearMap {
    toFun g := (z.2 ^ 2)⁻¹ • pull g z.1
    map_add' _ _ := by simp only [pull, Matrix.mul_add, Matrix.add_mul, smul_add]
    map_smul' c _ := by
      simp only [pull, Matrix.mul_smul, Matrix.smul_mul]
      exact smul_comm _ c _ }

def tug (φ : V 4 → V 4) (a : V 4 → ℝ) (g : Field) : Field := fun x =>
  lever (jacmat φ x, a x) (g (φ x))

section
open SmoothBranching.Extensions
omit [Zoom]

theorem lever_app (z) (g) : lever z g = (z.2 ^ 2)⁻¹ • pull g z.1 := rfl

theorem lever_smooth : ∀ᶠ z in 𝓝 (1, 1), ContDiffAt ℝ ∞ lever z := by
  have ho : IsOpen {z : Ten × ℝ | z.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hc : ContDiffOn ℝ ∞ lever {z | z.2 ≠ 0} := by
    refine contDiffOn_clm_apply.mpr fun g => ?_
    simp only [lever_app, pull]
    exact (((contDiff_snd.pow _).contDiffOn.inv (fun _ hz => pow_ne_zero _ hz))).smul
      (((contDiff_fst.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_fst).contDiffOn)
  exact (ho.eventually_mem (show (1, 1) ∈ _ from one_ne_zero)).mono
    fun _ hz => hc.contDiffAt (ho.mem_nhds hz)

variable (φ : V 4 → V 4) (a : V 4 → ℝ) (g h : Field)

theorem tug_add : tug φ a (g + h) = tug φ a g + tug φ a h := funext fun _ => map_add ..

theorem tug_sub : tug φ a (g - h) = tug φ a g - tug φ a h := funext fun _ => map_sub ..

theorem tug_smul (c : ℝ) : tug φ a (c • g) = c • tug φ a g := by
  funext x
  exact map_smul (lever _) c (g (φ x))

theorem tug_id : tug id 1 g = g := by
  funext x
  simp [tug, jacmat_id, lever_app, pull]

end

/-- A near identity pull with weight a⁻². -/
structure Fleck (s : Hy ℝ) (r p : ℝ) (φ : Hy (V 4 → V 4)) (a : Hy (V 4 → ℝ)) : Prop where
  width : 0 ≤ r
  gap : r < p
  drift : Mist s r p (φ - id)
  gain : Mist s r p (a - 1)
  maps {x : Hy (V 4)} : Veil s x → Ev (0 ≤ defZ (φ x))

variable {x : Hy (V 4)}
variable {φ ψ : Hy (V 4 → V 4)} {a b : Hy (V 4 → ℝ)} {g : Hy (Field)}

namespace Fleck

variable (h : Fleck s r p φ a)

include h

theorem pos : 0 < p := h.width.trans_lt h.gap

theorem veil (hx : Veil s x) : Veil s (φ x) :=
  hx.drift (h.maps hx) ((h.drift.val hx).mono (le_trans (by norm_num) h.pos.le))

theorem smooth (hx : Veil s x) : Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y) :=
  (h.drift.smooth hx).mono fun h => h.mono fun _ h => by
    simpa only [Pi.sub_apply, sub_add_cancel] using h.add contDiffAt_id

theorem shift (hx : Veil s x) : Faint r r (fun y => φ y - φ x) x := by
  have h := (h.drift _ hx).mono h.gap.le
  refine ((h.sub (.const h.val)).add Faint.shift).congr (.of_forall (.of_forall fun y => ?_))
  simp only [Pi.sub_apply, id_eq]
  rw [sub_sub_sub_comm, sub_add_cancel]

theorem comp {f : Hy (V 4 → E)} (hf : Mist s r q f) :
    Mist s r q (fun y => f (φ y)) := fun _ hx => (hf _ (h.veil hx)).comp_sub (h.shift hx)

theorem jac_sub {u : ℝ} (k : Fleck s r q ψ b) (hd : Mist s r u (φ - ψ)) :
    Mist s r (u - r) (jacmat φ - jacmat ψ) := by
  refine (hd.fderiv.map jacLin).congr fun x hx => ?_
  filter_upwards [h.smooth hx, k.smooth hx] with _ hf hg
  filter_upwards [hf, hg] with y hf hg
  rw [fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)), map_sub]
  rfl

omit h in
theorem refl (hr : 0 ≤ r) (hp : r < p) : Fleck s r p id 1 where
  width := hr
  gap := hp
  drift := by simp only [sub_self]; exact .zero
  gain := by simp only [sub_self]; exact .zero
  maps hx := hx.wall

theorem jac : Mist s r (p - r) (jacmat φ - 1) := by
  refine (h.jac_sub (refl h.width h.gap) h.drift).eq ?_
  exact .of_forall (congrArg _ (funext fun _ => jacmat_id))

theorem shade (hx : Veil s x) : Shade r (fun y => (jacmat φ y, a y)) x (1, 1) :=
  ((Shade.const (.const _)).of_sub (h.jac _ hx) (sub_pos.mpr h.gap)).pair
    ((Shade.const (.const _)).of_sub (h.gain _ hx) h.pos)

theorem pull (hg : Mist s r q g) : Mist s r q (tug φ a g) := by
  intro x hx
  have hl := (h.shade hx).comp lever_smooth
  simpa only [zero_add] using! hl.faint.bilinear (h.comp hg _ hx)
    (ContinuousLinearMap.id ℝ (Ten →L[ℝ] Ten))

theorem pull_sub {u v : ℝ} (k : Fleck s r v ψ b) (hg : Mist s r q g)
    (hd : Mist s r u (φ - ψ)) (ha : Mist s r u (a - b)) (hu : r < u) :
    Mist s r (q + (u - r)) (tug φ a g - tug ψ b g) := by
  refine ((h.pull hg).sub (k.pull hg)).interp h.width fun x hx => ?_
  have hgap := hg.mvt (k.veil hx) (h.veil hx) (hd.val hx)
  have hlever := (((h.jac_sub k hd).val hx).pair ((ha.val hx).mono (sub_le_self _ h.width)))
  have hz : RPrice (u-r) ((jacmat φ x, a x) - (jacmat ψ x, b x)) := hlever
  refine RPrice.sub_trans (y := lever (jacmat ψ x, b x) (g (φ x))) ?_ ?_
  · rw [add_comm]
    exact (hz.smooth (k.shade hx).near (sub_pos.mpr hu) lever_smooth).app (hg.val (h.veil hx))
  · simpa only [zero_add, sub_add_eq_add_sub, add_sub_assoc, map_sub] using!
      ((k.shade hx).comp lever_smooth).faint.val.app hgap

theorem pull_err (hg : Mist s r q g) : Mist s r (q + (p - r)) (tug φ a g - g) := by
  simpa only [tug_id] using h.pull_sub (refl h.width h.gap) hg h.drift h.gain h.gap

end Fleck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
