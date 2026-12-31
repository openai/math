module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Rolling pulses

Ordinary lemmas for `roll` (locally finite periodization in the time variable).
Twist identities. Estimates: a fundamental-slab jet bound extends to an
exponential envelope on the whole chamber; conversely pulse jet bounds with
that envelope give bounds on the roll. Used to replay solutions to the
finite feedback circuit (PRS III.E, IV.C). Also basic estimates for
testing against a patch, and global smooth bounds for the time taper.

Here the spikes (singular waves at the focus) are *not* themselves rolled.
Pulse sources in the replay will have such a pole part split off; rolling
applies to the regular remainder. This is important for a smooth, negligible
wave residual even after windowing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay

set_option autoImplicit false

@[expose] public section

noncomputable section

open Extensions

open Stab.Laser Ultra
open _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology

/-! ## Time echoes -/

/-- Echo-shift by an integer number of periods. -/
def echo (d : ℝ) (k : ℤ) (x : V 4) : V 4 := x + tx (k * d) 0

section
variable (d : ℝ) (k l : ℤ) (x : V 4)

lemma echo_zero : echo d 0 x = x := by
  rw [echo, Int.cast_zero, zero_mul, tx_zero_zero, add_zero]

lemma echo_one : echo d 1 x = x + tx d 0 := by rw [echo, Int.cast_one, one_mul]

lemma echo_echo : echo d l (echo d k x) = echo d (k + l) x := by
  rw [echo, echo, echo, Int.cast_add, add_mul, add_assoc, ← tx_add, add_zero]

lemma echo_time : echo d k x 0 = x 0 + k * d := rfl

lemma echo_sp : sp (echo d k x) = sp x := by rw [echo, sp_add, sp_tx, add_zero]

lemma echo_cd : ContDiff ℝ ∞ (echo d k) :=
  contDiff_id.add contDiff_const
end

section twist
variable {d : ℝ} {z : ℂ}

lemma periodic_echo {E : Type*} {p : V 4 → E}
    (h : ∀ x, p (x + tx d 0) = p x) (x : V 4) (k : ℤ) :
    p (echo d k x) = p x := by
  induction k using Int.induction_on with
  | zero => rw [echo_zero]
  | succ i ih => rw [← echo_echo, echo_one, h, ih]
  | pred i ih => rw [← h, ← echo_one, echo_echo, sub_add_cancel, ih]

lemma fundamental_echo (hd : 0 < d) (x : V 4) :
    ∃ k : ℤ, ∃ y : V 4, y 0 ∈ Ico 0 d ∧ echo d k y = x := by
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico hd (x 0) 0).exists
  rw [zsmul_eq_mul, zero_add] at hi
  refine ⟨-i, echo d i x, hi, ?_⟩
  rw [echo_echo, add_neg_cancel, echo_zero]

namespace Interlace

variable {f g : CF}

lemma twist_echo (h : Interlace d z f) (hz : z ≠ 0) (v : ℂ) (x : V 4) (k : ℤ) :
    f v (echo d k x) = f (v * z ^ k) x := by
  induction k using Int.induction_on generalizing v with
  | zero => rw [echo_zero, zpow_zero, mul_one]
  | succ i ih =>
    rw [← echo_echo, echo_one, h.twist, ih, mul_assoc,
      add_comm (i : ℤ) 1, zpow_add₀ hz, zpow_one]
  | pred i ih =>
    have e := (h.twist (v * z⁻¹) (echo d (-(i : ℤ) - 1) x)).symm
    rw [mul_assoc, inv_mul_cancel₀ hz, mul_one, ← echo_one, echo_echo,
      sub_add_cancel, ih] at e
    rw [e, sub_eq_add_neg, zpow_add₀ hz, zpow_neg_one, mul_assoc, mul_comm z⁻¹]

lemma ext_fundamental (h : Interlace d z f) (hg : Interlace d z g)
    (hd : 0 < d) (hz : z ≠ 0) (e : ∀ v x, x 0 ∈ Ico 0 d → f v x = g v x) :
    f = g := by
  refine Cx.ext fun v => funext fun x => ?_
  obtain ⟨k, y, hy, rfl⟩ := fundamental_echo hd x
  rw [h.twist_echo hz, hg.twist_echo hz]
  exact e _ _ hy

lemma zero : Interlace d z 0 :=
  ⟨fun _ => contDiff_const, fun _ _ e => (e rfl).elim, fun _ _ => rfl⟩

lemma add (h : Interlace d z f) (hg : Interlace d z g) : Interlace d z (f + g) := by
  refine ⟨fun v => (h.cd v).add (hg.cd v), fun v x e => ?_, fun v x => ?_⟩
  · by_cases he : f v x = 0
    · rw [Cx.add_apply, Pi.add_apply, he, zero_add] at e
      exact hg.support v x e
    exact h.support v x he
  · rw [Cx.add_apply, Pi.add_apply, h.twist, hg.twist]
    rfl

lemma smul (h : Interlace d z f) (c : ℂ) : Interlace d z (c • f) :=
  ⟨fun _ => h.cd _, fun _ => h.support _,
    fun v x => by rw [Cx.smul_apply, h.twist, Cx.smul_apply, mul_right_comm]⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → CF}
    (h : ∀ i ∈ s, Interlace d z (f i)) :
    Interlace d z (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Interlace
end twist

/-! ## Roll formulae -/

section
variable {d : ℝ} {z : ℂ} {w : Wave}

/-- Finite roll formula at a point. Requires only a support cutoff, not smoothness. -/
lemma roll_eq {s : Finset ℤ} {x : V 4}
    (h : ∀ l ∉ s, w (echo d l x) = 0) (v : ℂ) :
    roll d z w v x = ∑ l ∈ s, (v * z ^ (-l)).re • w (echo d l x) := by
  have cut (a : ℂ) :
      ∑' l : ℤ, (a * z ^ (-l)).re • w (echo d l x) =
        ∑ l ∈ s, (a * z ^ (-l)).re • w (echo d l x) :=
    tsum_eq_sum fun l hl => by rw [h l hl, smul_zero]
  change v.re • (∑' l : ℤ, (1 * z ^ (-l)).re • w (echo d l x)) -
    v.im • (∑' l : ℤ, (-Complex.I * z ^ (-l)).re • w (echo d l x)) = _
  rw [cut, cut, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, smul_smul, ← sub_smul, one_mul]
  rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.mul_re]

lemma roll_single {x : V 4}
    (h : ∀ l : ℤ, l ≠ 0 → w (echo d l x) = 0) (v : ℂ) :
    roll d z w v x = v.re • w x := by
  rw [roll_eq (s := {0}), Finset.sum_singleton, echo_zero,
      neg_zero, zpow_zero, mul_one]
  exact fun l hl => h l (fun e => hl (Finset.mem_singleton.mpr e))

lemma roll_none {x : V 4} (h : ∀ l : ℤ, w (echo d l x) = 0) (v : ℂ) :
    roll d z w v x = 0 :=
  (roll_eq (s := ∅) (fun _ _ => h _) v).trans Finset.sum_empty

lemma roll_zero : roll d z 0 = 0 :=
  Cx.ext fun _ => funext fun _ => roll_none (fun _ => rfl) _

/-- On the closed fundamental slab, a rolled patch equals the patch (on the
real channel; the imaginary channel is zero). -/
lemma Band.Patch.fund (h : Band.Patch d w) {x : V 4}
    (hx : x 0 ∈ Icc 0 d) (v : ℂ) :
    roll d z w v x = v.re • w x := by
  refine roll_single (fun l hl => ?_) v
  by_contra he
  have e := h.span _ he
  rw [echo_time] at e
  have hd := hx.1.trans hx.2
  rcases lt_or_gt_of_ne hl with hl | hl
  · have hl' : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
    apply e.1.not_ge
    calc
      _ ≤ d + (-1) * d :=
        add_le_add hx.2 (mul_le_mul_of_nonneg_right hl' hd)
      _ = 0 := by rw [neg_one_mul, add_neg_cancel]
  · have hl' : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    apply e.2.not_ge
    exact (le_mul_of_one_le_left hd hl').trans (le_add_of_nonneg_left hx.1)
end

/-! ## Parcels

Smooth pulses confined in a time window. -/

structure Parcel (a b : ℝ) (w : Wave) : Prop where
  cd : ContDiff ℝ ∞ w
  support : Confined w
  span : ∀ x, w x ≠ 0 → x 0 ∈ Icc a b

section
variable {a b d t : ℝ}

/-- A finite set suitable for expanding the roll near time `t`. -/
def Tray (d a b t : ℝ) (s : Finset ℤ) : Prop :=
  ∀ l : ℤ, a - (t + 1) ≤ l * d → l * d ≤ b - (t - 1) → l ∈ s

namespace Tray

lemma exists_tray (hd : 0 < d) (a b t : ℝ) :
    ∃ s, Tray d a b t s :=
  ⟨Finset.Icc ⌈(a - (t + 1)) / d⌉ ⌊(b - (t - 1)) / d⌋,
    fun _ hlo hhi => Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr ((div_le_iff₀ hd).mpr hlo),
       Int.le_floor.mpr ((le_div_iff₀ hd).mpr hhi)⟩⟩

lemma slab {n : ℕ} (hd : 1 ≤ d) (ha : 0 ≤ a)
    (hb : b + 1 ≤ n) (ht : t ∈ Icc 0 d) :
    Tray d a b t (Finset.Icc (-2) n) := by
  intro l hlo hhi
  have dp : 0 < d := one_pos.trans_le hd
  have hl : (-2 : ℝ) ≤ l :=
    le_of_mul_le_mul_right (by linarith only [hlo, ht.2, hd, ha]) dp
  have hr : (l : ℝ) ≤ n := by
    refine le_of_mul_le_mul_right
      (le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)) dp
    linarith only [hhi, hb, ht.1]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

lemma mem {s : Finset ℤ} (h : Tray d a b t s)
    {r : ℝ} (hr : r ∈ Ioo (t - 1) (t + 1)) {l : ℤ}
    (hl : r + l * d ∈ Icc a b) : l ∈ s :=
  h l ((sub_le_iff_le_add').mpr (hl.1.trans (add_le_add_left hr.2.le _)))
    ((le_sub_iff_add_le').mpr ((add_le_add_left hr.1.le _).trans hl.2))

lemma mem_self {s : Finset ℤ} (h : Tray d a b t s) {l : ℤ}
    (hl : t + l * d ∈ Icc a b) : l ∈ s :=
  h.mem ⟨sub_lt_self t one_pos, lt_add_of_pos_right _ one_pos⟩ hl

end Tray

variable {w : Wave} {z : ℂ}

lemma Band.Patch.parcel (h : Band.Patch d w) : Parcel 0 d w :=
  ⟨h.cd, h.support, fun x hx => Ioo_subset_Icc_self (h.span x hx)⟩

namespace Parcel

/-- Locally around any point, the rolled wave is a finite sum of
translations. One can thus differentiate through that sum. -/
lemma near_roll (h : Parcel a b w) {x : V 4} {s : Finset ℤ}
    (hs : Tray d a b (x 0) s) (v : ℂ) :
    roll d z w v =ᶠ[𝓝 x] ∑ l ∈ s, (v * z ^ (-l)).re • (w ∘ echo d l) := by
  have e : ∀ᶠ y in 𝓝 x, y 0 ∈ Ioo (x 0 - 1) (x 0 + 1) :=
    (continuous_apply 0).continuousAt.eventually
      (Ioo_mem_nhds (sub_lt_self _ one_pos) (lt_add_of_pos_right _ one_pos))
  filter_upwards [e] with y hy
  rw [Finset.sum_apply]
  exact roll_eq (fun l hl => of_not_not fun hn => hl (hs.mem hy (h.span _ hn))) v

lemma tsum_roll (h : Parcel a b w) (hd : 0 < d) (v : ℂ) (x : V 4) :
    roll d z w v x = ∑' l : ℤ, (v * z ^ (-l)).re • w (echo d l x) := by
  obtain ⟨s, hs⟩ := Tray.exists_tray hd a b (x 0)
  have off : ∀ l ∉ s, w (echo d l x) = 0 :=
    fun _ hl => of_not_not fun hn => hl (hs.mem_self (h.span _ hn))
  rw [roll_eq off, tsum_eq_sum]
  exact fun l hl => by rw [off l hl, smul_zero]

lemma interlace (h : Parcel a b w) (hd : 0 < d) (hz : z ≠ 0) :
    Interlace d z (roll d z w) := by
  constructor
  · intro v
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨s, hs⟩ := Tray.exists_tray hd a b (x 0)
    refine ContDiffAt.congr_of_eventuallyEq ?_ (h.near_roll hs v)
    rw [Finset.sum_fn]
    exact ContDiffAt.sum fun l _ =>
      ((h.cd.comp (echo_cd d l)).const_smul (v * z ^ (-l)).re).contDiffAt
  · intro v x he
    by_contra hn
    refine he (roll_none (fun l => ?_) _)
    by_contra e
    apply hn
    rw [← echo_sp d l x]
    exact h.support _ e
  · intro v x
    rw [h.tsum_roll hd, h.tsum_roll hd, ← echo_one]
    refine Eq.trans ?_ ((Equiv.addLeft (1 : ℤ)).tsum_eq _)
    refine tsum_congr fun l => ?_
    rw [echo_echo, show Equiv.addLeft 1 l = 1 + l from rfl,
      mul_assoc, neg_add, zpow_add₀ hz, zpow_neg_one, mul_inv_cancel_left₀ hz]

end Parcel
end

/-! ## Exponential envelopes and reduction -/

/-- Growth rate of the twist (we only need the case `‖z‖ ≥ 1`). -/
structure Slope (d : ℝ) (z : ℂ) (β : ℝ) : Prop where
  pos : 0 < d
  up : 0 ≤ β
  eqn : Real.exp (β * d) = ‖z‖

section
variable {d β : ℝ} {z : ℂ}

namespace Slope

lemma ne (h : Slope d z β) : z ≠ 0 :=
  norm_pos_iff.mp (h.eqn ▸ (Real.exp_pos _))

lemma exp_echo (h : Slope d z β) (x : V 4) (l : ℤ) :
    Real.exp (β * echo d l x 0) = Real.exp (β * x 0) * ‖z ^ l‖ := by
  have p : 0 < ‖z‖ := norm_pos_iff.mpr h.ne
  have b : Real.log ‖z‖ = β * d := by rw [← h.eqn, Real.log_exp]
  rw [echo_time, mul_add, mul_left_comm β, Real.exp_add, norm_zpow, ← b,
    ← Real.log_zpow, Real.exp_log (zpow_pos p _)]

lemma exp_le (h : Slope d z β) {t : ℝ} (ht : t ≤ d) :
    Real.exp (β * t) ≤ ‖z‖ :=
  h.eqn ▸ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht h.up)

lemma pow_le (h : Slope d z β) {x : V 4} (hx : 0 ≤ x 0) (l : ℤ) :
    ‖z ^ l‖ ≤ Real.exp (β * echo d l x 0) := by
  rw [h.exp_echo]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg h.up hx))

end Slope

lemma echo_jet (j : ℕ) (w : Wave) (l : ℤ) (x : V 4) :
    jnorm j (w ∘ echo d l) x = jnorm j w (echo d l x) :=
  jnorm_comp_add_right j w _ x

private lemma jet_cd {w : Wave} (h : ContDiff ℝ ∞ w) {x : V 4} {j : ℕ} :
    ContDiffAt ℝ j w x :=
  h.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma Parcel.roll_bound {w : Wave} {a b : ℝ} (h : Parcel a b w)
    (slope : Slope d z β)
    {x : V 4} {s : Finset ℤ} (hs : Tray d a b (x 0) s)
    {j : ℕ} {C : ℝ}
    (hb : ∀ y, jnorm j w y ≤ C * Real.exp (β * y 0))
    {v : ℂ} (hv : ‖v‖ ≤ 1) :
    jnorm j (roll d z w v) x ≤ s.card * (C * Real.exp (β * x 0)) := by
  rw [jnorm_congr (h.near_roll hs v)]
  refine (jnorm_sum (a := fun l => (v * z ^ (-l)).re • (w ∘ echo d l)) (fun l _ =>
    (jet_cd (h.cd.comp (echo_cd d l))).const_smul (v * z ^ (-l)).re)).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
  rw [jnorm_const_smul _ (jet_cd (h.cd.comp (echo_cd _ _))),
    Real.norm_eq_abs, echo_jet]
  have r : |(v * z ^ (-l)).re| ≤ ‖z ^ (-l)‖ :=
    (Complex.abs_re_le_norm _).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hv))
  refine (mul_le_mul r (hb _) (jnorm_nonneg ..) (norm_nonneg _)).trans_eq ?_
  rw [slope.exp_echo, zpow_neg, norm_inv, ← mul_assoc C,
    mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (zpow_ne_zero _ slope.ne)), mul_one]

lemma Interlace.unit_jet {f : CF} (h : Interlace d z f)
    (j : ℕ) (v : ℂ) (x : V 4) :
    ∃ u : ℂ, ‖u‖ ≤ 1 ∧ jnorm j (f v) x = ‖v‖ * jnorm j (f u) x := by
  by_cases hv : v = 0
  · subst v
    refine ⟨1, norm_one.le, ?_⟩
    rw [map_zero, jnorm_zero_fun, norm_zero, zero_mul]
  have p : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have he : f v = ‖v‖ • f u := by
    rw [← map_smul, show ‖v‖ • u = v from smul_inv_smul₀ p.ne' v]
  refine ⟨u, ?_, ?_⟩
  · exact (norm_smul_inv_norm (𝕜 := ℝ) hv).le
  rw [he, jnorm_const_smul _ (jet_cd (h.cd _)), Real.norm_of_nonneg p.le]

lemma Interlace.reduce {f : CF} (h : Interlace d z f)
    (s : Slope d z β) (j : ℕ) (v : ℂ) (x : V 4) :
    ∃ y : V 4, ∃ u : ℂ, y 0 ∈ Icc 0 d ∧ ‖u‖ ≤ 1 ∧
      jnorm j (f v) x ≤ ‖v‖ * Real.exp (β * x 0) * jnorm j (f u) y := by
  obtain ⟨k, y, hy, rfl⟩ := fundamental_echo s.pos x
  obtain ⟨u, hu, e⟩ := h.unit_jet j (v * z ^ k) y
  refine ⟨y, u, Ico_subset_Icc_self hy, hu, ?_⟩
  have he : f v ∘ echo d k = f (v * z ^ k) := funext fun _ => h.twist_echo s.ne ..
  rw [← echo_jet, he, e, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.pow_le hy.1 k) (norm_nonneg _)) (jnorm_nonneg ..)

end

section
open scoped Ultra.Grow
variable {Ω : Scale} {d β : Hy ℝ} {z : Hy ℂ} {f : Hy CF}

private lemma ev_reduce (hf : Ev (Interlace d z f)) (hs : Ev (Slope d z β))
    (j : ℕ) (v : Hy ℂ) (x : Hy (V 4)) :
    ∃ (y : Hy (V 4)) (u : Hy ℂ), Ev (y 0 ∈ Icc 0 d) ∧ Ev (‖u‖ ≤ 1) ∧
      jnorm j (f v) x ≲ ‖v‖ * Real.exp (β * x 0) * jnorm j (f u) y := by
  obtain ⟨y, hy⟩ := ev_exists.mp ((hf.and hs).mono fun h => h.1.reduce h.2 j v x)
  obtain ⟨u, hu⟩ := ev_exists.mp hy
  exact ⟨y, u, hu.left, hu.right.left,
    .of_le (.of_forall (jnorm_nonneg ..)) hu.right.right⟩

/-- Extend a fundamental-slab bound everywhere with the exponential envelope. -/
lemma Twined.envelope (h : Twined Ω d z f) (s : Ev (Slope d z β))
    (j : ℕ) (v : Hy ℂ) (x : Hy (V 4)) (hv : ‖v‖ ≲[Ω.sub] 1) :
    jnorm j (f v) x ≲[Ω.sub] Real.exp (β * x 0) := by
  obtain ⟨y, u, hy, hu, e⟩ := ev_reduce h.interlace s j v x
  exact (Ω.sub.of_bound e).trans ((hv.mul_left .rfl).mul_right (h.jets j u y hu hy))

lemma Vanishing.envelope (h : Vanishing Ω d z f) (s : Ev (Slope d z β))
    (j : ℕ) (v : Hy ℂ) (x : Hy (V 4)) (hv : ‖v‖ ≲[Ω.poly] 1) :
    jnorm j (f v) x ≺[Ω.poly] Real.exp (β * x 0) := by
  obtain ⟨y, u, hy, hu, e⟩ := ev_reduce h.interlace s j v x
  have hp : Ev (0 < Real.exp (β * x 0)) := .of_forall (Real.exp_pos _)
  ugrow [hp, e, hv, h.negl j u y hu hy]

end

/-! ## NSA bounds and superposition -/

/-- Like `Twined`, with slab size controlled relative to a specified amplitude. -/
structure Knitted (Ω : Scale) (d : Hy ℝ) (z : Hy ℂ) (a : Hy ℝ)
    (f : Hy CF) : Prop where
  interlace : Ev (Interlace d z f)
  jets (j : ℕ) (v : Hy ℂ) (x : Hy (V 4)) :
    Ev (‖v‖ ≤ 1) → Ev (x 0 ∈ Icc 0 d) → jnorm j (f v) x ≲[Ω.sub] a

section
variable {Ω : Scale} {d : Hy ℝ} {z : Hy ℂ} {A : Hy ℝ} {f g : Hy CF}

lemma Twined.knit (h : Twined Ω d z f) : Knitted Ω d z 1 f :=
  ⟨h.interlace, h.jets⟩

namespace Knitted

lemma twined (h : Knitted Ω d z 1 f) : Twined Ω d z f :=
  ⟨h.interlace, h.jets⟩

lemma vanish (h : Knitted Ω d z A f) (hA : A ≺[Ω.poly] 1) :
    Vanishing Ω d z f := by
  have hb : A ≲[Ω.sub] 1 := Ω.sub.of_bound hA.strict.bound
  exact { interlace := h.interlace
          jets := fun j v x hv hx => (h.jets j v x hv hx).trans hb
          negl := fun j v x hv hx e => hA (e.trans ((h.jets j v x hv hx).mono Ω.sub_le)) }

lemma congr (h : Knitted Ω d z A f) (e : Ev (f = g)) :
    Knitted Ω d z A g := by
  constructor
  · filter_upwards [h.interlace, e] with i hf he
    exact he ▸ hf
  · intro j v x hv hx
    refine Budget.Bound.trans (.of_ev_eq ?_) (h.jets j v x hv hx)
    filter_upwards [e] with i he
    rw [he]

lemma jets' (h : Knitted Ω d z A f) (j : ℕ) (v : Hy ℂ) (x : Hy (V 4))
    (hv : ‖v‖ ≲[Ω.sub] 1) (hx : Ev (x 0 ∈ Icc 0 d)) :
    jnorm j (f v) x ≲[Ω.sub] A := by
  obtain ⟨u, hu⟩ := ev_exists.mp (h.interlace.mono fun hf => hf.unit_jet j v x)
  exact Budget.Bound.trans (.of_ev_eq hu.right) (hv.mul_left (h.jets j u x hu.left hx))

lemma zero : Knitted Ω d z A 0 := by
  refine ⟨.of_forall Interlace.zero, fun _ _ _ _ _ => ?_⟩
  simp only [Cx.zero_apply, jnorm_zero_fun]
  exact .zero

lemma add (hf : Knitted Ω d z A f) (hg : Knitted Ω d z A g) :
    Knitted Ω d z A (f + g) := by
  refine ⟨(hf.interlace.and hg.interlace).mono fun h => h.1.add h.2, ?_⟩
  intro j v x hv hx
  refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    ((hf.jets j v x hv hx).add (hg.jets j v x hv hx))
  filter_upwards [hf.interlace, hg.interlace] with i hf hg
  exact jnorm_add (jet_cd (hf.cd v)) (jet_cd (hg.cd v))

lemma smul (hf : Knitted Ω d z A f) {c : Hy ℂ} (hc : ‖c‖ ≲[Ω.sub] 1) :
    Knitted Ω d z A (c • f) := by
  refine ⟨hf.interlace.mono fun h => h.smul c, ?_⟩
  intro j v x hv hx
  apply hf.jets' j (v * c) x _ hx
  simp only [norm_mul]
  exact Budget.Bound.mul_right (.of_le (.of_forall (norm_nonneg _)) hv) hc

lemma sum {ι : Type*} [Nonempty ι] {s : Hy (Finset ι)} {g : Hy (ι → CF)}
    (hs : Nat.cast s.card ≲[Ω.sub] 1)
    (hg : ∀ i : Hy ι, Ev (i ∈ s) → Knitted Ω d z A (g i)) :
    Knitted Ω d z A (∑ i ∈ s, g i) := by
  have hi : Ev (∀ i ∈ s, Interlace d z (g i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun h => (hg i h).interlace
  refine ⟨hi.mono (fun h => Interlace.sum h), ?_⟩
  intro j v x hv hx
  obtain ⟨C, hc, -, hC⟩ := Ω.sub.uniform (α := ι)
    (fun i => i ∈ s) (fun i => jnorm j (g i v) x) (fun _ => A)
    (fun i hi => (hg i hi).jets j v x hv hx)
  refine Ω.sub.of_at (Ω.sub.mul (Ω.sub.bound_one.mp hs) hc) ?_
  filter_upwards [hi, hC] with k hi hC
  rw [Cx.sum_apply, abs_of_nonneg (jnorm_nonneg ..), mul_assoc, ← nsmul_eq_mul]
  refine (jnorm_sum (a := fun i => g i v)
    (fun i he => jet_cd ((hi i he).cd v))).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun i he =>
    (le_abs_self _).trans (hC i he)

end Knitted

lemma Twined.zero : Twined Ω d z 0 := Knitted.zero.twined

lemma Twined.congr (h : Twined Ω d z f) (e : Ev (f = g)) :
    Twined Ω d z g :=
  (h.knit.congr e).twined

end

/-! ## The rolling estimate -/

private lemma slab_tray {d : ℝ} (hd : 1 ≤ d) (b : ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 d) :
    ∃ s, Tray d 0 b t s ∧ s.card ≤ |b| + 5 := by
  let n := ⌈|b| + 1⌉₊
  have hl : b + 1 ≤ (n : ℝ) := (add_le_add_left (le_abs_self b) 1).trans (Nat.le_ceil _)
  have hu : (n : ℝ) < |b| + 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨_, Tray.slab hd le_rfl hl ht, ?_⟩
  have : ((n : ℤ) + 1 - -2).toNat = n + 3 := by omega
  rw [Int.card_Icc, this, Nat.cast_add, Nat.cast_ofNat]
  linarith only [hu]

lemma Parcel.off {a b : ℝ} {w : Wave} (h : Parcel a b w)
    {x : V 4} (hx : x 0 ∉ Icc a b) : w =ᶠ[𝓝 x] 0 := by
  have e : ∀ᶠ y in 𝓝 x, y 0 ∉ Icc a b :=
    (continuous_apply 0).continuousAt.eventually
      (show ∀ᶠ t in 𝓝 (x 0), t ∈ (Icc a b)ᶜ from isClosed_Icc.isOpen_compl.mem_nhds hx)
  filter_upwards [e] with y hy
  exact of_not_not fun he => hy (h.span _ he)

/-- Rolling estimate. Each pulse jet through the window grows within
the twist envelope up to budget losses. After periodization it still does:
on the fundamental slab we need only budget-many terms in the roll, all
carrying the right exponential weight. -/
lemma knit_roll {Ω : Scale} {d β A b : Hy ℝ} {z : Hy ℂ} {w : Hy Wave}
    (s : Ev (Slope d z β)) (hd : Ev (1 ≤ d))
    (hz : ‖z‖ ≲[Ω.sub] 1) (hb : b ≲[Ω.sub] 1)
    (hw : Ev (Parcel 0 b w))
    (hj : ∀ (j : ℕ) (x : Hy (V 4)), Ev (x 0 ∈ Icc 0 b) →
      jnorm j w x ≲[Ω.sub] A * Real.exp (β * x 0)) :
    Knitted Ω d z A (roll d z w) := by
  have hj' (j : ℕ) (x : Hy (V 4)) :
      jnorm j w x ≲[Ω.sub] A * Real.exp (β * x 0) := by
    by_cases hx : Ev (x 0 ∈ Icc 0 b)
    · exact hj j x hx
    refine Budget.Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [hw, ev_not.mpr hx] with i hw hx
    rw [jnorm_congr (hw.off hx), jnorm_zero_fun]
  refine ⟨(hw.and s).mono fun h => h.1.interlace h.2.pos h.2.ne, ?_⟩
  intro j v x hv hx
  obtain ⟨C, hc, hp, hC⟩ := Ω.sub.uniform (α := V 4)
    (fun _ => True) (jnorm j w) (fun y => A * Real.exp (β * y 0)) (fun y _ => hj' j y)
  have hC' := Ω.sub.bound_one.mpr hc
  refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_)
    ((hb.abs.add (.const 5)).mul_left ((hC'.mul_left (.abs .rfl)).mul_right hz))
  filter_upwards [s, hd, hw, hC, hp, hv, hx] with i s hd hw hC hp hv hx
  have bound (y : V 4) : jnorm j w y ≤ C * |A| * Real.exp (β * y 0) := by
    simpa only [abs_of_nonneg (jnorm_nonneg ..), abs_mul, abs_of_pos (Real.exp_pos _),
      mul_assoc] using hC y trivial
  obtain ⟨r, hr, hcard⟩ := slab_tray hd b hx
  refine (hw.roll_bound s hr bound hv).trans (mul_le_mul hcard ?_ ?_ (by positivity))
  · exact mul_le_mul_of_nonneg_left (s.exp_le hx.2) (by positivity)
  · positivity

lemma knit_patch {Ω : Scale} {d β : Hy ℝ} {z : Hy ℂ} {w : Hy Wave}
    (s : Ev (Slope d z β)) (hd : Ev (1 ≤ d))
    (hz : ‖z‖ ≲[Ω.sub] 1) (hb : d ≲[Ω.sub] 1)
    (hw : Ev (Band.Patch d w))
    (hj : ∀ (j : ℕ) (x : Hy (V 4)), jnorm j w x ≲[Ω.sub] 1) :
    Knitted Ω d z 1 (roll d z w) := by
  refine knit_roll s hd hz hb (hw.mono fun h => h.parcel) (fun j x hx =>
    (hj j x).trans (.of_le (.of_forall zero_le_one) ?_))
  filter_upwards [hx, s] with i hx s
  rw [one_mul]
  exact Real.one_le_exp (mul_nonneg s.up hx.1)

/-! ## Integrals against a patch -/

open MeasureTheory

lemma Band.Patch.tsupport {d : ℝ} {o : Wave} (h : Band.Patch d o) {x : V 4}
    (hx : x ∈ tsupport o) :
    x 0 ∈ Icc 0 d ∧ rad (sp x) ≤ 0.12 := by
  constructor
  · refine closure_minimal ?_ (isClosed_Icc.preimage (continuous_apply 0)) hx
    exact fun y hy => Ioo_subset_Icc_self (h.span y hy)
  · exact closure_minimal h.support
      (isClosed_le (continuous_rad.comp continuous_sp) continuous_const) hx

private lemma Band.Patch.integral_le {d : ℝ} {o w : Wave}
    (h : Band.Patch d o) {C : ℝ} (hC : ∀ x, |o x ⬝ᵥ w x| ≤ C) :
    |∫ x, o x ⬝ᵥ w x| ≤ C * (2 * (|d| + 1)) ^ 4 := by
  let s : Set (V 4) := Metric.closedBall 0 (|d| + 1)
  have off (x) (hx : x ∉ s) : o x ⬝ᵥ w x = 0 := by
    suffices o x = 0 by rw [this, zero_dotProduct]
    by_contra e
    apply hx
    obtain ⟨hl, hu⟩ := h.span x e
    unfold s
    rw [Metric.mem_closedBall, dist_zero_right]
    conv_lhs => rw [← tx_sp x, norm_tx]
    refine max_le ?_ (((norm_le_rad _).trans (h.support x e)).trans ?_)
    · rw [Real.norm_eq_abs, abs_of_pos hl]
      exact (hu.le.trans (le_abs_self d)).trans (le_add_of_nonneg_right zero_le_one)
    · exact le_trans (by norm_num : (0.12 : ℝ) ≤ 1) (le_add_of_nonneg_left (abs_nonneg d))
  have vol : volume.real s = (2 * (|d| + 1)) ^ 4 := by
    unfold s
    rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
  rw [← vol, ← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  exact norm_setIntegral_le_of_norm_le_const
    (isCompact_closedBall ..).measure_lt_top fun x _ => hC x

section
variable {d : Hy ℝ} {o w : Hy Wave} {b : Hy Band} {B : Budget} {a : Hy ℝ}

private lemma rad_bound {n : ℕ} (x : Hy (V n)) : rad x ≲[B] ‖x‖ :=
  Budget.Bound.trans (.of_le (.of_forall (rad_nonneg _)) (.of_forall (rad_le _)))
    (.mul_left (.const _) .rfl)

/-- A patch of bounded duration and test size (on the budget scale)
measures no more than the size of the wave on it, with budget losses. -/
lemma integral_bound (h : Ev (Band.Patch d o)) (hd : d ≲[B] 1)
    (ho : ∀ x : Hy (V 4), ‖o x‖ ≲[B] 1)
    (hw : ∀ x : Hy (V 4), Ev (o x ≠ 0) → ‖w x‖ ≲[B] a) :
    (∫ x, o x ⬝ᵥ w x) ≲[B] a := by
  have dot (x : Hy (V 4)) : o x ⬝ᵥ w x ≲[B] a := by
    by_cases hx : Ev (o x = 0)
    · refine Budget.Bound.trans (.of_ev_eq ?_) .zero
      filter_upwards [hx] with i hx
      rw [hx, zero_dotProduct]
    refine Budget.Bound.trans (.of_abs_le ?_)
      (((rad_bound (o x)).trans (ho x)).mul_left
        ((rad_bound (w x)).trans (hw x (ev_not.mpr hx))))
    exact .of_forall ((abs_dotProduct_le _ _).trans (le_abs_self _))
  obtain ⟨C, hc, -, hC⟩ := B.uniform (α := V 4)
    (fun _ => True) (fun x => o x ⬝ᵥ w x) (fun _ => a) (fun x _ => dot x)
  have hv : (2 * (|d| + 1)) ^ 4 ≲[B] 1 := by
    simpa only [one_pow] using (Budget.Bound.mul_left (.const 2) (hd.abs.add .rfl)).pow 4
  refine B.of_at (B.mul hc (B.bound_one.mp hv)) ?_
  filter_upwards [h, hC] with i h hC
  rw [mul_right_comm _ _ |a|]
  exact h.integral_le fun x => hC x trivial

lemma integral_strict (h : Ev (Band.Patch d o)) (hd : d ≲[B] 1)
    (ho : ∀ x : Hy (V 4), ‖o x‖ ≲[B] 1)
    (hw : ∀ x : Hy (V 4), Ev (o x ≠ 0) → ‖w x‖ ≺[B] 1) :
    (∫ x, o x ⬝ᵥ w x) ≺[B] 1 := by
  obtain ⟨C, hc, -, hC⟩ := B.uniform_little (α := V 4)
    (fun x => o x ≠ 0) (fun x => ‖w x‖) (fun _ => 1) (fun x hx => .inr (hw x hx))
  refine fun e => hc (e.trans (integral_bound h hd ho ?_))
  intro x hx
  refine Budget.Bound.of_abs_le ?_
  filter_upwards [hC, hx] with i hC hx
  exact (hC x hx).trans (by rw [abs_one, mul_one]; exact le_abs_self _)

private lemma peek_ev (h : Ev (b.Nice d))
    (hc : Ev (∀ x ∈ tsupport b.sense, ContinuousAt w x)) :
    Ev (b.peek w = ∫ x, b.sense x ⬝ᵥ w x) :=
  (h.and hc).mono fun hi => b.peek_eq (hi.1.integrable hi.2)

lemma peek_bound (h : Ev (b.Nice d)) (hd : d ≲[B] 1)
    (ho : ∀ x : Hy (V 4), ‖b.sense x‖ ≲[B] 1)
    (hc : Ev (∀ x ∈ tsupport b.sense, ContinuousAt w x))
    (hw : ∀ x : Hy (V 4), Ev (b.sense x ≠ 0) → ‖w x‖ ≲[B] a) :
    b.peek w ≲[B] a :=
  Budget.Bound.trans (.of_ev_eq (peek_ev h hc))
    (integral_bound (h.mono fun h => h.sense) hd ho hw)

lemma peek_strict (h : Ev (b.Nice d)) (hd : d ≲[B] 1)
    (ho : ∀ x : Hy (V 4), ‖b.sense x‖ ≲[B] 1)
    (hc : Ev (∀ x ∈ tsupport b.sense, ContinuousAt w x))
    (hw : ∀ x : Hy (V 4), Ev (b.sense x ≠ 0) → ‖w x‖ ≺[B] 1) :
    b.peek w ≺[B] 1 :=
  fun e => integral_strict (h.mono fun h => h.sense) hd ho hw
    (e.trans (.of_ev_eq (peek_ev h hc)))

end

/-! ## Taper bounds -/

lemma veil_pow_jet (j : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∃ C, ∀ k t, jnorm j (fun s => veil k s ^ n) t ≤ C := by
  let f : ℝ → ℝ := fun s => veil 0 s ^ n
  have h : ContDiff ℝ j f :=
    ((veil_cd 0).pow n).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := Cyl.shift 0) (b := Cyl.shift 0 + 0.01)).bddAbove_image
    h.continuous_jnorm.continuousOn
  refine ⟨max 1 C, fun k t => ?_⟩
  have e : (fun s => veil k s ^ n) = fun s => f (s + Cyl.shift (-k)) :=
    funext fun s => congrArg (· ^ n) (by
      simpa only [add_neg_cancel] using (veil_add k (-k) s).symm)
  rw [e, jnorm_comp_add_right]
  -- Jet bound: constant off a compact transition.
  generalize t + Cyl.shift (-k) = x
  rcases lt_or_ge x (Cyl.shift 0) with hx | hx
  · have he : f =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_lt_nhds hx).mono fun y h => by
        change veil 0 y ^ n = _
        rw [veil_one h.le, one_pow]
    rw [jnorm_congr he, jnorm_const, norm_one]
    exact le_max_left ..
  rcases lt_or_ge (Cyl.shift 0 + 0.01) x with hx' | hx'
  · have he : f =ᶠ[𝓝 x] 0 :=
      (eventually_gt_nhds hx').mono fun y h => by
        change veil 0 y ^ n = 0
        rw [veil_zero h.le, zero_pow hn]
    rw [jnorm_congr he, jnorm_zero_fun]
    exact zero_le_one.trans (le_max_left ..)
  exact (hC ⟨x, ⟨hx, hx'⟩, rfl⟩).trans (le_max_right ..)

lemma veil_pow_bound (j : ℕ) {n : ℕ} (hn : n ≠ 0) (k : Hy ℤ) (t : Hy ℝ) :
    jnorm j (fun s => veil k s ^ n) t ≲ 1 := by
  obtain ⟨C, hC⟩ := veil_pow_jet j hn
  exact Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) (.of_forall (hC k t))) (.const C)

lemma veil_jet (j : ℕ) : ∃ C, ∀ k t, jnorm j (veil k) t ≤ C := by
  simpa only [pow_one] using veil_pow_jet j (n := 1) one_ne_zero

lemma veil_bound (j : ℕ) (k : Hy ℤ) (t : Hy ℝ) : jnorm j (veil k) t ≲ 1 := by
  simpa only [pow_one] using veil_pow_bound j (n := 1) one_ne_zero k t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay
