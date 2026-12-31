module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.StitchGantry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.PulseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Probe.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Keeping power at launch

Reversal for reflecting black hole formation (ADS). Upgrade `Expedition`
to preserve power. We exhibit the pulse at launch by a quantitative lower
bound on the measured density. Instead of tracking the main emissions we
get a possibly much weaker bound for free from the probe.

We in fact use one more odd paint, independent of all the reversal paint.
We use the launch-and-signal theorem on this larger dial and **then**
freeze this one extracurricular channel, very close to zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Fire

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealLinear

open Set Filter Matrix Ultra Exit Align Launch Years Wave.WStable
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Sideband profile

Here is the extra channel: a test function allowed as an extra paint,
which takes value 1 somewhere *where every original paint vanishes*.

For finite construction with high moment cancellation, combine translated
bumps. Centers can go moderately far out (the maps themselves have global
derivative bounds).
-/

section
open MeasureTheory

lemma cin (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def shift (b : ℝ) : ℝ → ℝ := fun x => bump (x - b)

lemma shift_cd (b) : ContDiff ℝ ∞ (shift b) :=
  bump.contDiff.comp (contDiff_id.sub contDiff_const)

lemma bump_zero {x : ℝ} (h : 1 ≤ |x|) : bump x = 0 :=
  bump.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])

def note (b : ℝ) : ℝ → ℝ := shift b - shift (-b)

lemma note_cd (b) : ContDiff ℝ ∞ (note b) := (shift_cd _).sub (shift_cd _)

lemma note_odd (b) : Function.Odd (note b) := by
  intro x
  change bump (-x - b) - bump (-x - -b) = -(bump (x - b) - bump (x - -b))
  rw [show -x - b = -(x - -b) by ring, show -x - -b = -(x - b) by ring, bump.neg, bump.neg, neg_sub]

lemma note_cost (n : ℕ) : ∃ C, ∀ b x, |iteratedDeriv n (note b) x| ≤ C := by
  have cp : HasCompactSupport (iteratedDeriv n (bump : ℝ → ℝ)) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact bump.hasCompactSupport
    | succ n h => rw [iteratedDeriv_succ]; exact h.deriv
  have d : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
  obtain ⟨C, t⟩ := (d.continuous_iteratedDeriv n (cin n)).bounded_above_of_compact_support cp
  refine ⟨C + C, fun b x => ?_⟩
  have c v := ((shift_cd v).of_le (cin n)).contDiffAt (x := x)
  rw [note, iteratedDeriv_sub (c _) (c _)]
  unfold shift
  rw [iteratedDeriv_comp_sub_const, iteratedDeriv_comp_sub_const]
  exact (abs_sub _ _).trans (add_le_add (t _) (t _))

lemma note_large {b x : ℝ} (hb : 1 ≤ b) (h : b + 1 ≤ |x|) : note b x = 0 := by
  change bump (x - b) - bump (x - -b) = 0
  rw [bump_zero (by rlinear [hb, h]), bump_zero (by rlinear [hb, h]), sub_self]

lemma note_sample {b x : ℝ} (hb : 1 ≤ b) (hx : 1 ≤ x) : note b x = bump (x - b) := by
  rw [note, Pi.sub_apply, shift, shift, bump_zero (x := x - -b) (by rlinear [hb, hx]), sub_zero]

lemma note_int {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    Integrable (fun x => x ^ n * note b x) := by
  refine ((continuous_id'.pow n).mul (note_cd b).continuous).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (K := Icc (-(b + 1)) (b + 1)) isCompact_Icc ?_)
  intro x h
  by_contra g
  exact h (by rw [Pi.mul_apply, note_large hb (by rlinear [g]), mul_zero])

lemma rest {k : ℕ} (M : Matrix (Fin k) (Fin (k + 1)) ℝ) :
    ∃ (f : Fin (k + 1) → ℝ) (i : Fin (k + 1)), M *ᵥ f = 0 ∧ (∀ j, |f j| ≤ 1) ∧ f i = 1 := by
  have h : M.mulVecLin.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i, _, g⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have vi : v i ≠ 0 := by
    intro eq
    refine n (funext fun j => ?_)
    have b := g j (Finset.mem_univ _)
    simp [eq] at b; exact b
  refine ⟨(v i)⁻¹ • v, i, M.mulVecLin.ker.smul_mem _ hv, fun j => ?_, inv_mul_cancel₀ vi⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  exact (mul_le_mul_of_nonneg_left (g j (Finset.mem_univ _)) (by positivity)).trans_eq
    (inv_mul_cancel₀ (abs_ne_zero.mpr vi))

def song {I : Type} [Fintype I] (b f : I → ℝ) : ℝ → ℝ := ∑ i, f i • note (b i)

section
variable {I : Type} [Fintype I] (b f : I → ℝ)

lemma song_cd : ContDiff ℝ ∞ (song b f) := by
  change ContDiff ℝ ∞ (fun x => song b f x)
  simp only [song, Finset.sum_apply, Pi.smul_apply]
  exact ContDiff.sum fun i _ => (note_cd (b i)).const_smul (f i)

lemma song_odd : Function.Odd (song b f) := by
  intro x
  rw [song, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply, note_odd _ _, smul_neg]; rfl

def peak (n : ℕ) : ℝ := Classical.choose (note_cost n)

lemma song_cost (hf : ∀ i, |f i| ≤ 1) (n : ℕ) (x) :
    |iteratedDeriv n (song b f) x| ≤ Fintype.card I * peak n := by
  have v i := ((note_cd (b i)).of_le (cin n)).contDiffAt (x := x)
  rw [song, iteratedDeriv_sum (f := fun i => f i • note (b i)) (fun i _ => (v i).const_smul (f i))]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [iteratedDeriv_const_smul (v i), smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans ((note_cost n).choose_spec _ _)

variable (pos : ∀ i, 1 ≤ b i)
include pos

lemma song_vanish {x} (h : ∀ i, b i + 1 ≤ |x|) : song b f x = 0 := by
  rw [song, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [Pi.smul_apply, note_large (pos i) (h i), smul_zero]

lemma song_sample (gap : ∀ i j, i ≠ j → 1 ≤ |b i - b j|) (i) :
    song b f (b i) = f i := by
  rw [song, Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.smul_apply, note_sample (pos i) (pos i), sub_self,
      bump.one_of_mem_closedBall (by simp [bump]), smul_eq_mul, mul_one]
  · intro j _ h
    rw [Pi.smul_apply, note_sample (pos j) (pos i), bump_zero (gap i j (Ne.symm h)), smul_zero]

lemma song_moment (n : ℕ) :
    (∫ x, x ^ n * song b f x) = ∑ i, (∫ x, x ^ n * note (b i) x) * f i := by
  have e : (fun x => x ^ n * song b f x) =
           fun x => ∑ i, f i * (x ^ n * note (b i) x) := by
    ext x
    rw [song, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [e, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, mul_comm]
  · intro i _
    exact (note_int (pos i) n).const_mul _
end

lemma silent (K : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ Function.Odd w ∧
    (∃ x ≥ r, w x = 1) ∧ (∀ x, r + K + 1 ≤ |x| → w x = 0) ∧
    (∀ n : ℕ, ∀ x, |iteratedDeriv n w x| ≤ (K + 1 : ℝ) * peak n) ∧
    (∀ n < K, ∫ x, x ^ n * w x = 0) := by
  let b (i : Fin (K + 1)) := r + (i.val : ℝ)
  have lo i : r ≤ b i := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have p i : 1 ≤ b i := hr.trans (lo i)
  have gap i j (h : i ≠ j) : 1 ≤ |b i - b j| := by
    have : (i.val : ℝ) + 1 ≤ j.val ∨ (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast (show i.val + 1 ≤ j.val ∨ j.val + 1 ≤ i.val by omega)
    unfold b
    rlinear [this]
  let M := Matrix.of fun (n : Fin K) i => ∫ x, x ^ n.val * note (b i) x
  obtain ⟨f, i, zero, size, hit⟩ := rest M
  refine ⟨song b f, song_cd .., song_odd b f, ⟨b i, lo i, (song_sample b f p gap i).trans hit⟩, ?_, ?_, ?_⟩
  · intro x h
    refine song_vanish b f p fun j => le_trans ?_ h
    exact add_le_add_left (add_le_add_right (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) _) _
  · intro n x
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using song_cost b f size n x
  · intro n hn
    rw [song_moment b f p]
    exact congrFun zero ⟨n, hn⟩
end

variable [Request] [Design] [Scene]

def charge (k : ℕ) := (1 : ℝ) / (k + 2)

section
variable [Dial] [Paint]

structure Trial [UIdx] (k : ℕ) (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w ∧ Function.Odd w
  sample : ∃ x, w x = 1 ∧ ∀ i, palette i x = 0
  support (x) : d ^ (-charge k) ≤ |x| → w x = 0
  cost (n : ℕ) : n ≤ k → ∀ x, |iteratedDeriv n w x| ≤ d ^ (-charge k)
  vanish : ∫ x, x ^ k * w x = 0

structure Sideband (w : Hy (ℝ → ℝ)) : Prop where
  ok (k : ℕ) : Ev (Trial k w)

lemma sideband [PaintOK] : ∃ w : Hy (ℝ → ℝ), Sideband w := by
  suffices ∃ w : Hy (ℝ → ℝ), ∀ k : ℕ, Ev (Trial k w) by
    exact ⟨_, ⟨this.choose_spec⟩⟩
  apply sat
  intro K
  let r : Hy ℝ := d ^ (-charge K / 2)
  have pos : 0 < charge K := by unfold charge; positivity
  have supp : Ev (∀ i x, r ≤ |x| → palette i x = 0) := by
    simp only [r, neg_div]
    exact PaintOK.supp _ (half_pos pos)
  have room : Ev (1 ≤ r ∧ r + (↑(K + 1) : ℝ) + 1 ≤ d ^ (-charge K)) := by unfold r; price [pos]
  have paid : Ev (∀ n ∈ Iic K, (↑(K + 1) + 1 : ℝ) * peak n ≤ d ^ (-charge K)) := by
    apply (eventually_all_finite (finite_Iic K)).mpr
    intro n _
    change Ev ((↑(K + 1) + 1 : ℝ) * peak n ≤ d ^ (-charge K))
    price [pos]
  filter_upwards [supp, room, paid] with _ s u a
  obtain ⟨w, c, o, ⟨x, hx, g⟩, t, v, z⟩ := silent (K + 1) r u.1
  refine ⟨w, fun k hk => ?_⟩
  have fee : charge K ≤ charge k :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hk) _)
  have q : d ^ (-charge K) ≤ d ^ (-charge k) :=
    Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le (neg_le_neg fee)
  exact {
    smooth := ⟨c, o⟩
    sample := ⟨x, g, fun i => s i x (hx.trans (le_abs_self x))⟩
    support := fun y hy => t y (u.2.trans (q.trans hy))
    cost := fun n hn y => (v n y).trans ((a n (hn.trans hk)).trans q)
    vanish := z k (Nat.lt_succ_of_le hk) }

namespace Sideband
variable {w : Hy (ℝ → ℝ)} (h : Sideband w)
include h

lemma fee (n : ℕ) (q : ℝ) (pq : 0 < q) :
    Ev ( (∀ x, d ^ (-q) ≤ |x| → w x = 0) ∧
         (∀ x, |iteratedDeriv n w x| ≤ d ^ (-q))) := by
  obtain ⟨K, c⟩ := exists_nat_gt (1 / q)
  have e : charge (n + K) ≤ q := by
    have : 1 / q ≤ ↑(n + K) + 2 := by push_cast; linarith only [c, Nat.cast_nonneg (α := ℝ) n]
    rwa [charge, div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ pq]
  filter_upwards [h.ok (n + K)] with _ u
  have p : d ^ (-charge (n + K)) ≤ d ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le (neg_le_neg e)
  exact ⟨fun x hx => u.support x (p.trans hx),
         fun x => (u.cost n (by omega) x).trans p⟩

lemma size : Ev (∀ x, |w x| ≤ d⁻¹) := by
  filter_upwards [(h.fee 0 1 zero_lt_one).right] with _ t
  simpa [Real.rpow_neg d_pos.le] using t

end Sideband

@[instance_reducible] def wider : Dial := ⟨Dial.size + 1⟩
@[instance_reducible] def mask (w : Hy (ℝ → ℝ)) : @Paint wider :=
  @Paint.mk wider (Fin.cases (motive := fun _ => ℝ → ℝ) w palette)

lemma Sideband.valid [PaintOK] {w : Hy (ℝ → ℝ)} (h : Sideband w) :
    @PaintOK _ _ _ wider (mask w) := by
  refine @PaintOK.mk _ _ _ wider (mask w) ?_ ?_ ?_ ?_
  · filter_upwards [PaintOK.smooth, h.ok 0] with _ s u
    exact Fin.cases u.smooth s
  · intro q pq
    filter_upwards [PaintOK.supp q pq, h.fee 0 q pq] with _ s u
    exact Fin.cases u.1 s
  · intro q pq n
    filter_upwards [PaintOK.tame q pq n, h.fee n q pq] with _ s u
    exact Fin.cases u.2 s
  · intro n
    filter_upwards [PaintOK.vanish n, h.ok n] with _ s u
    exact Fin.cases u.vanish s

omit [Request] [Design] [Scene] [Dial] [Paint] in
lemma coordinate {r : ℝ} (u : |r| ≤ 1) : ∃ θ : V 3, rad θ = 1 ∧ θ 2 = r := by
  let v : V 3 := ![√(1 - r ^ 2), 0, r]
  refine ⟨v, ?_, rfl⟩
  have h : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg r) u 2)
  have : rad v ^ 2 = 1 := by
    rw [rad_sq, dotProduct, Fin.sum_univ_three]
    change √(1 - r ^ 2) * √(1 - r ^ 2) + 0 * 0 + r * r = _
    rw [← sq, Real.sq_sqrt h]
    ring
  exact (sq_eq_sq₀ (rad_nonneg v) zero_le_one).mp (by rwa [one_pow])

lemma Sideband.angle {w : Hy (ℝ → ℝ)} (h : Sideband w) :
    Ev (∃ θ : V 3, rad θ = 1 ∧ w (θ 2 / belt) = 1 ∧ ∀ i, palette i (θ 2 / belt) = 0) := by
  have room : Ev (d ^ (-charge 1) * belt ≤ 1) := by
    unfold belt Wave.a₀ charge; price []
  filter_upwards [h.ok 1, room] with _ u c
  obtain ⟨x, a, b⟩ := u.sample
  have sm : |x| ≤ d ^ (-charge 1) := by
    by_contra! g
    exact one_ne_zero (a.symm.trans (u.support x g.le))
  have v : |x * belt| ≤ 1 := by
    rw [abs_mul, abs_of_pos belt_pos]
    exact (mul_le_mul_of_nonneg_right sm belt_pos.le).trans c
  obtain ⟨θ, r, e⟩ := coordinate v
  refine ⟨θ, r, ?_⟩
  rw [e, mul_div_cancel_right₀ _ belt_pos.ne']
  exact ⟨a, b⟩

end

/-! ## Dial restriction

Having obtained a whole expedition for the wider dial, we can freeze the
side channel to any low volume. We compose with
`p ↦ (q,p/2)`. We can do it *after* all wave propagation; only continuity
and the launch-level reading are at stake.
-/

variable [Dial]

section
omit [Request] [Design] [Scene]

abbrev Panel := EuclideanSpace ℝ (Fin (Dial.size + 1))

def feed (q : ℝ) (p : Dial.V) : Panel :=
  WithLp.toLp _ (Fin.cases q (fun i => p i / 2))

lemma feed_cont (q : ℝ) : Continuous (feed q) := by
  refine (PiLp.continuous_toLp ..).comp (continuous_pi ?_)
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact (PiLp.continuous_apply 2 _ i).div_const _

lemma feed_energy (q p) : ‖feed q p‖ ^ 2 = q ^ 2 + ‖p‖ ^ 2 / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  change ‖q‖ ^ 2 + ∑ i, ‖p i / 2‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, Finset.sum_div]
  simp [Real.norm_eq_abs, sq_abs, div_pow]
  norm_num

lemma feed_safe {q p} (hq : |q| ≤ 1 / 2) (hp : ‖p‖ ≤ 1) : ‖feed q p‖ ≤ 1 := by
  have h : q ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hq 2
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, feed_energy]
  linarith only [h, pow_le_pow_left₀ (norm_nonneg _) hp 2]

lemma feed_ball {q} (hq : |q| ≤ 1 / 2) (p : Dial.V) :
    Tendsto (feed q) (𝓝[Metric.closedBall 0 1] p)
      (𝓝[Metric.closedBall 0 1] (feed q p)) := by
  refine (feed_cont q).continuousAt.continuousWithinAt.tendsto_nhdsWithin ?_
  simpa [MapsTo, Metric.mem_closedBall] using (fun p => @feed_safe _ q p hq)

lemma feed_mix [Paint] (w : Hy (ℝ → ℝ)) [UIdx] (q p x) :
    @Palette.mix wider (@palette _ (mask w) _) (feed q p) x =
    q * w x + Palette.mix palette p x / 2 := by
  unfold Palette.mix
  change (∑ i : Fin (Dial.size + 1), _ ) = _
  rw [Fin.sum_univ_succ, Finset.sum_div]
  change q * w x + (∑ i, p i / 2 * palette i x) = _
  simp_rw [div_mul_eq_mul_div]

variable (F : @Flotilla wider)

@[instance_reducible] def freeze (q : Hy ℝ) : Flotilla :=
  ⟨fun p => @flagshipZ _ F _ (feed q p)⟩

end

variable [Arenas] {F : @Flotilla wider} {q : Hy ℝ}

lemma retains_base (old : @FlotillaBase wider _ _ _ _ F) (hq : Ev (|q| ≤ 1 / 2)) :
    @FlotillaBase _ _ _ _ _ (freeze F q) := by
  refine @FlotillaBase.mk _ _ _ _ _ (freeze F q) ?_ ?_
  · intro p hp
    exact @FlotillaBase.spark _ _ _ _ _ F old (feed q p)
      ((hq.and hp).mono fun k => feed_safe k.1 k.2)
  · filter_upwards [@FlotillaBase.tends _ _ _ _ _ F old, hq] with _ v b p hp x hx
    exact (v (feed q p) (feed_safe b hp) x hx).reindex (feed_ball b p)

lemma retains_anchor (old : @FlotillaAnchor _ _ _ _ wider F) (hq : Ev (|q| ≤ 1 / 2)) :
    @FlotillaAnchor _ _ _ _ _ (freeze F q) := by
  refine @FlotillaAnchor.mk _ _ _ _ _ (freeze F q) ?_
  exact ((@FlotillaAnchor.arcs _ _ _ _ _ F old).and hq).mono
    fun k p hp => k.1 (feed q p) (feed_safe k.2 hp)

omit [Dial] [Arenas] in
lemma huge : Huge 0 d⁻¹ := by
  intro t ht
  obtain ⟨v, e⟩ := std_zero_iff.mp ht
  price [e]

variable [Paint]

/-! Extra odd signal at very low volume. The new soap scale is half
the old one. -/
section
open scoped Ultra.Auction Ultra.Grow
variable [Soap] {w : Hy (ℝ → ℝ)}
  (foam : @Foam _ _ _ wider (mask w) _ F _)
include foam

lemma read {p : Hy Dial.V} {s : Hy ℝ} {θ : Hy (V 3)}
    (hq : Ev (|q| ≤ 1 / 2))
    (hp : Ev (‖p‖ ≤ 1 ∧ |s - r0| ≤ r0 / 10 ∧ rad θ = 1)) :
    letI := freeze F q
    (launchDensity (flagshipZ p) arena.fill s θ - launchDensity (flagshipZ p) arena.fill s (-θ)) / 2 -
      fluorScale * (q * w (θ 2 / belt) + Palette.mix palette p (θ 2 / belt) / 2)
      ≺[Telegram.gel] fluorScale := by
  simp_rw [← feed_mix]
  exact @Foam.signal _ _ _ _ _ _ _ _ foam (feed q p) s θ
    ((hq.and hp).mono fun k => ⟨feed_safe k.1 k.2.1, k.2.2⟩)

omit foam [Paint] [Arenas] [Dial] in
@[instance_reducible] def half : Soap := ⟨fluorScale / 2⟩

lemma retains_foam (tone : Sideband w) (hq : Ev (|q| ≤ 1 / 2))
    (quiet : q ≺[Telegram.gel] 1) :
    @Foam _ _ _ _ _ _ (freeze F q) half := by
  have old := @Foam.pos _ _ _ _ _ _ _ _ foam
  refine @Foam.mk _ _ _ _ _ _ (freeze F q) half
    (old.mono fun a => half_pos a) ?_ ?_ ?_ ?_
  · change fluorScale / 2 ≺[Telegram.gel] 1
    ugrow [@Foam.weak _ _ _ _ _ _ _ _ foam]
  · change 1 ≲[Telegram.fog] fluorScale / 2
    ugrow [@Foam.strength _ _ _ _ _ _ _ _ foam]
  · intro p s θ hp
    exact @Foam.bound _ _ _ _ _ _ _ _ foam (feed q p) s θ
      ((hq.and hp).mono fun k => ⟨feed_safe k.1 k.2.1, k.2.2⟩)
  · intro p s θ hp
    let := freeze F q
    let x : Hy ℝ := θ 2 / belt
    let delta : Hy ℝ :=
      (launchDensity (flagshipZ p) arena.fill s θ - launchDensity (flagshipZ p) arena.fill s (-θ)) / 2
    have y : delta - fluorScale * (q * w x + Palette.mix palette p x / 2) ≺[Telegram.gel] fluorScale :=
      read foam hq hp
    have b : Ev (|w x| ≤ d⁻¹) := tone.size.mono fun t => t x
    change delta - fluorScale / 2 * Palette.mix palette p x ≺[Telegram.gel] fluorScale / 2
    have t : delta - fluorScale * (q * w x + Palette.mix palette p x / 2)
        + fluorScale * (q * w x) ≺[Telegram.gel] fluorScale / 2 := by
      ugrow [old, y, b, quiet, huge.same_poly]
    convert t using 1
    funext; ring

/-! ## Density detection

First, freeze to any nonnegative low volume q that pays power losses
in d (isn't too quiet). Then we can see energy in this channel,
regardless of p. The argument: in that direction, this is the only
contribution to asymmetry above noise level. It forces a strictly
positive density even at p=0.

Saturate: it still works at *some* q smaller than any power of d.
Thus we can keep this feature while the old signal contract itself
can't even tell that we modified the paint.
-/

omit [Dial] [Paint] [Soap] [Arenas] foam in
lemma radius_low : r0 ≺[Telegram.fog] 1 := by
  have x : Huge 0 h⁻¹ := by
    intro t ht
    obtain ⟨v, e⟩ := std_zero_iff.mp ht
    price [e]
  ugrow [x.one_strict, show Ev (0 < r0 ∧ r0 < h) from .of_forall ⟨r0_pos, r0_lt_h⟩]

lemma radius_budget : r0 ≺[Telegram.gel] fluorScale := by
  simpa only [sub_zero] using Telegram.receive (y := 0) (x := r0)
    (by simpa only [sub_zero] using radius_low) (@Foam.strength _ _ _ _ _ _ _ _ foam)
    (@Foam.weak _ _ _ _ _ _ _ _ foam)

/-- Visible deep within the old noise tolerance, once q chosen. -/
def Visible (G : @Flotilla wider) [UIdx] (c : ℝ) : Prop :=
  |c| ≤ 1 / 2 ∧
  ∀ p : Dial.V, ‖p‖ ≤ 1 → ∃ θ, rad θ = 1 ∧
    r0 ≤ launchDensity (@flagshipZ _ G _ (feed c p)) arena.fill r0 θ

lemma detectable (tone : Sideband w) (hq : Ev (|q| ≤ 1 / 2)) (pq : Ev (0 < q))
    (loud : 1 ≲[Telegram.gel] q) :
    Ev (Visible F q) := by
  obtain ⟨θ, t⟩ := ev_exists.mp tone.angle
  refine ev_and.mpr ⟨hq, ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_exists.mpr ⟨θ, t.left.and ?_⟩⟩
  let := freeze F q
  let front : Hy ℝ := launchDensity (flagshipZ p) arena.fill r0 θ
  let back : Hy ℝ := launchDensity (flagshipZ p) arena.fill r0 (-θ)
  let color : Hy ℝ := q * w (θ 2 / belt) + Palette.mix palette p (θ 2 / belt) / 2
  have same : Ev (color = q) := t.mono fun s => by
    unfold color
    rw [s.2.1, mul_one]
    have e : Palette.mix palette p (θ 2 / belt) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [s.2.2 i, mul_zero]
    rw [e, zero_div, add_zero]
  have a : (front - back) / 2 - fluorScale * color ≺[Telegram.gel] fluorScale :=
    read foam hq (hp.and ((show Ev (|r0 - r0| ≤ r0 / 10) from
        .of_forall (by intro; rlinear [r0_pos])).and t.left))
  change Ev (r0 ≤ front)
  have b : Ev (0 ≤ back) := .of_forall (launchDensity_nonneg ..)
  aprice [radius_budget foam, @Foam.pos _ _ _ _ _ _ _ _ foam, pq, loud, same, a, b]

lemma volume (tone : Sideband w) :
    ∃ q : Hy ℝ, q ≺[Telegram.gel] 1 ∧ Ev (Visible F q) := by
  suffices ∃ q : Hy ℝ, ∀ k : ℕ, Ev (Visible F q ∧ |q| ≤ d ^ k) by
    obtain ⟨c, t⟩ := this
    refine ⟨c, huge.strict_poly_iff.mpr ?_, (t 0).left⟩
    intro p hp
    obtain ⟨v, e⟩ := std_zero_iff.mp hp
    obtain ⟨n, h⟩ := exists_nat_gt v
    price [(t n).right, h, e]
  apply sat (fun k q => Visible F q ∧ |q| ≤ d ^ k)
  intro K
  have v : Ev (Visible F (d ^ (K + 1))) := by
    refine detectable foam tone (by price []) (by price []) ?_
    have t : 1 ≲[Telegram.gel] d := by ugrow [huge.same_poly, show Ev (0 < d) from .of_forall d_pos]
    simpa only [one_pow] using t.pow (K + 1)
  exact v.mono fun g =>
    ⟨_, fun _ h => ⟨g, by
      rw [abs_of_pos (pow_pos d_pos _)]
      exact pow_le_pow_of_le_one d_pos.le d_lt_one.le (Nat.le_succ_of_le h)⟩⟩
end

/-! ## Trip with power -/

public class Cruise [Request] [Design] [Scene] [Dial] [Paint] [Arenas] where
  ship : Expedition
  power : @PowerAPI _ _ _ _ _ (@Expedition.forFleet _ _ _ _ _ _ ship)

section
variable [Cruise]

@[instance_reducible, expose] public def forExpedition : Expedition := Cruise.ship

public theorem forPower : @PowerAPI _ _ _ _ _ (@Expedition.forFleet _ _ _ _ _ _ forExpedition) :=
  Cruise.power
end

lemma upgrade {w : Hy (ℝ → ℝ)} (h : Sideband w)
    (wide : @Expedition _ _ _ wider (mask w) _) :
    Nonempty Cruise := by
  obtain ⟨F, S, base, anchor, foam⟩ := wide
  obtain ⟨q, quiet, ok⟩ := volume foam h
  have small : Ev (|q| ≤ 1 / 2) := ok.mono fun u => u.1
  refine ⟨⟨⟨freeze F q, half, retains_base base small, retains_anchor anchor small,
      retains_foam foam h small quiet⟩, ?_⟩⟩
  exact @PowerAPI.mk _ _ _ _ _ (freeze F q)
    (fun hp => (ok.and hp).mono fun u => u.1.2 _ u.2)

open CEFE
variable [SlabAPI] [TransformAPI] [BridgeAPI] [DivAPI] [InitialAPI] [Sparse]
  [Tube.Continuation] [PadAPI] [EditAPI] [LadingAPI] [RigAPI] [Cartan.GeometryAPI] [EndAPI]
  [CoastAPI] [FillAPI] [CassetteAPI] [RayAPI] [OverlayAPI] [HitsAPI] [FrameAPI] [SignalAPI]
  [FluorAPI] [FerryAPI] [ArenaChamberAPI]
  [PaintOK] [CEFE.Wave.LiftAPI] [CEFE.Wave.KineticAPI]

public lemma overdrive : Nonempty Cruise := by
  have wide : ∀ [Dial] [Paint] [PaintOK], Expedition := by
    intro D P t
    have : ProbeAPI := Probe.makeProbe
    exact makeExpedition
  obtain ⟨w, h⟩ := sideband
  exact upgrade h (@wide wider (mask w) h.valid)

@[instance_reducible, expose] public def makeCruise : Cruise := overdrive.some

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Fire.forExpedition SmoothBranching.ADS.Seed.Fire.forPower
  SmoothBranching.ADS.Seed.Fire.makeCruise

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Fire
