module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRepresent

-- internal

/-!
# Sobolev estimates on the torus

The torus scale `tor d` is simply the weighted sequence model, on the ambient
type `D d` of all coefficient data. Here:

* The algebra of periodic distributions meets the Sobolev scale. E.g.:
  * regularity shifts and recursion for (distributional) derivatives;
  * having `Slow` (`Fast`) coefficients iff of some (every) Sobolev level;
  * Sobolev embedding;
  * absolute convergence in `mulD` and `pair` at complementary levels.
* Duality for the bilinear distribution pairing.

See next: `Plancherel` for `L²`, `Sob.Products.Mul` for products.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Real ComplexConjugate

open Torus

variable {d : ℕ} {u v : D d} {s t a b : ℝ}

namespace Torus

theorem bd_tor_iff : (tor d).Bd s u a ↔ HScale.Sq wt s u a := /-impl-/
  ⟨fun h => h.toSq, fun h => ⟨h, trivial⟩⟩

theorem norm_tor (s : ℝ) (u : D d) :
    (tor d).norm s u = √(∑' k, (wt k ^ s * ‖u k‖)^2) := /-impl-/ by
  rfl

theorem proper_tor (d : ℕ) : (tor d).Proper := /-impl-/
  finite_wt

theorem bd_single (s : ℝ) (k : Z d) (z : ℂ) :
    (tor d).Bd s (Pi.single k z) (wt k ^ s * ‖z‖) := /-impl-/ by
  refine bd_tor_iff.mpr ⟨by positivity, fun F => ?_⟩
  by_cases hk : k ∈ F <;> simp [Pi.single_apply, apply_ite, hk, sq_nonneg]

/-! ## Multipliers -/

theorem op_multiplier (hu : ∀ k, ‖u k‖ ≤ a * wt k ^ (s-t)) :
    (tor d).Op s (tor d) t (u * ·) a := /-impl-/ by
  have ha : 0 ≤ a := (norm_nonneg _).trans (by simpa using hu 0)
  exact (tor d).model_mult_op ha hu

theorem op_dp (s : ℝ) (i : Fin d) :
    (tor d).Op s (tor d) (s-1) (dp i) 1 := /-impl-/ by
  change (tor d).Op _ _ _ (fun v => (fun k : Z d => Complex.I * k i) * v) _
  exact op_multiplier (fun k => by simpa using abs_apply_le_wt k i)

theorem op_transD (s : ℝ) (x : X d) :
    (tor d).Op s (tor d) s (transD x) 1 := /-impl-/
  op_multiplier (u := fun k => wave (lat k) x) (by simp)

end Torus

theorem HScale.Bd.tor_shift (hu : (tor d).Bd s u a) (hb : 0 ≤ b)
    (hv : ∀ k, ‖v k‖ ≤ b * wt k ^ (s-t) * ‖u k‖) : (tor d).Bd t v (b*a) := /-impl-/ by
  refine bd_tor_iff.mpr ((bd_tor_iff.mp hu).dom_weight one_le_wt hb fun k => ?_)
  refine (mul_le_mul_of_nonneg_left (hv k) (by positivity)).trans ?_
  rw [mul_assoc b, mul_left_comm, ← mul_assoc (wt k ^ t), ← Real.rpow_add (wt_pos _), add_sub_cancel]

theorem HScale.Bd.tor_mono (hu : (tor d).Bd s u a) (hv : ∀ k, ‖v k‖ ≤ ‖u k‖) :
    (tor d).Bd s v a := /-impl-/
  bd_tor_iff.mpr ((bd_tor_iff.mp hu).dom one_le_wt hv)

theorem HScale.Bd.tor_multiplier (hu : (tor d).Bd s u a)
    (hv : ∀ k, ‖v k‖ ≤ b * wt k ^ (s-t)) : (tor d).Bd t (v*u) (b*a) := /-impl-/
  (op_multiplier hv).bd hu

theorem HScale.Bd.dp (hu : (tor d).Bd s u a) (i : Fin d) :
    (tor d).Bd (s-1) (dp i u) a := /-impl-/ by
  simpa using (op_dp s i).bd hu

theorem HScale.Has.dp (hu : (tor d).Has s u) (i : Fin d) :
    (tor d).Has (s-1) (dp i u) := /-impl-/
  (hu.bd.dp i).has

theorem HScale.Bd.dps (hu : (tor d).Bd s u a) (w : List (Fin d)) :
    (tor d).Bd (s-w.length) (dps w u) a := /-impl-/ by
  rw [← one_mul a]
  exact hu.tor_shift zero_le_one fun k => by simpa using norm_dps_le w u k

theorem HScale.Has.dps (hu : (tor d).Has s u) (w : List (Fin d)) :
    (tor d).Has (s-w.length) (dps w u) := /-impl-/
  (hu.bd.dps w).has

theorem HScale.Bd.transD (hu : (tor d).Bd s u a) (x : X d) :
    (tor d).Bd s (transD x u) a := /-impl-/ by
  simpa using (op_transD s x).bd hu

theorem HScale.Has.transD (hu : (tor d).Has s u) (x : X d) :
    (tor d).Has s (transD x u) := /-impl-/
  (hu.bd.transD x).has

theorem HScale.Bd.conjD (hu : (tor d).Bd s u a) :
    (tor d).Bd s (conjD u) a := /-impl-/
  hu.bar

theorem HScale.Has.conjD (hu : (tor d).Has s u) :
    (tor d).Has s (conjD u) := /-impl-/
  hu.bar

theorem HScale.Bd.tor_reflect (hu : (tor d).Bd s u a) :
    (tor d).Bd s (fun k => u (-k)) a := /-impl-/
  hu.conjD.tor_mono (fun k => by simp [Torus.conjD])

theorem HScale.Has.tor_reflect (hu : (tor d).Has s u) :
    (tor d).Has s (fun k => u (-k)) := /-impl-/
  hu.bd.tor_reflect.has

theorem HScale.Has.tor_norm (hu : (tor d).Has s u) :
    (tor d).Has s (fun k => (‖u k‖ : ℂ)) := /-impl-/
  (hu.bd.tor_mono fun _ => by simp).has

/-! ## Comparison with polynomial growth -/

namespace Torus

/-- The point mass (unit sequence). -/
theorem bd_one (hs : s < -(d : ℝ) / 2) :
    ∃ C, 0 < C ∧ (tor d).Bd s 1 C := /-impl-/ by
  have h : Summable fun k : Z d => (wt k ^ s * ‖(1 : D d) k‖)^2 := by
    simpa only [Pi.one_apply, norm_one, mul_one, pow_two, ← Real.rpow_add (wt_pos _)] using
      summable_wt (d := d) (s := s+s) (by linarith)
  have hb := bd_tor_iff.mpr (HScale.sq_of_summable h)
  exact ⟨_, add_pos_of_nonneg_of_pos hb.nonneg zero_lt_one, hb.mono (le_add_of_nonneg_right zero_le_one)⟩

/-- Pointwise decay to Sobolev bound (uniform in Sobolev level). -/
theorem bd_of_decay (d : ℕ) {r : ℝ} (hr : d / 2 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) {u : D d} {a : ℝ},
      (∀ k, ‖u k‖ ≤ a * wt k ^ (-s-r)) →
      (tor d).Bd s u (C*a) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := bd_one (d := d) (s := -r) (by linarith)
  refine ⟨C, hC, fun s {u a} hu => ?_⟩
  rw [mul_comm, ← mul_one u]
  exact h.tor_multiplier (by rwa [show -r - s = -s - r by ring])

theorem HasOrder.has (hu : HasOrder u t) (h : t + s < -(d : ℝ) / 2) :
    (tor d).Has s u := /-impl-/ by
  obtain ⟨a, _, hb⟩ := hu
  obtain ⟨_, _, he⟩ := bd_of_decay d (r := -s-t) (by linarith)
  exact (he s (a := a) (by simpa)).has

theorem Slow.reg (hu : Slow u) : (tor d).Reg u := /-impl-/ by
  obtain ⟨t, h⟩ := hu
  exact ⟨-t-d-1, h.has (by linarith)⟩

theorem Fast.has (hu : Fast u) (s : ℝ) : (tor d).Has s u := /-impl-/
  (hu (-s-d-1)).has (by linarith)

theorem Test.has {f : X d → ℂ} (hf : Test f) (s : ℝ) : (tor d).Has s (fc f) := /-impl-/
  hf.fast.has _

end Torus

theorem HScale.Has.hasOrder (hu : (tor d).Has s u) : HasOrder u (-s) := /-impl-/ by
  refine ⟨_, hu.bd.nonneg, fun k => ?_⟩
  rw [mul_comm]
  exact hu.bd.coord_le k

theorem HScale.Has.slow (hu : (tor d).Has s u) : Slow u := /-impl-/
  hu.hasOrder.slow

theorem HScale.Reg.slow (hu : (tor d).Reg u) : Slow u := /-impl-/ by
  obtain ⟨_, h⟩ := hu; exact h.slow

theorem HScale.Fast.torus (hu : (tor d).Fast u) : Torus.Fast u := /-impl-/ by
  intro s; simpa using (hu (-s)).hasOrder

namespace Torus

/-! ## Derivative recursion -/

-- begin internal

private def energy (s : ℝ) (u : D d) (k : Z d) : ℝ := (wt k ^ s * ‖u k‖)^2

private lemma energy_succ (s : ℝ) (u : D d) (k : Z d) :
    energy (s+1) u k = energy s u k + ∑ i, energy s (dp i u) k := by
  unfold energy
  rw [Real.rpow_add (wt_pos _), Real.rpow_one, mul_comm _ (wt k), mul_assoc, mul_pow, sq_wt,
    add_mul, one_mul, Finset.sum_mul]
  congr 1; apply Finset.sum_congr rfl; intro i _
  simp only [mul_pow, dp, Complex.norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul, sq_abs]
  ring

private lemma energy_hasSum (hu : (tor d).Has s u) : HasSum (energy s u) ((tor d).norm s u ^ 2) := by
  rw [HScale.norm_sq]; exact hu.summable.hasSum

-- end internal

theorem bd_of_dp {b : Fin d → ℝ} (hu : (tor d).Bd s u a)
    (hd : ∀ i, (tor d).Bd s (dp i u) (b i)) :
    (tor d).Bd (s+1) u (√(a^2 + ∑ i, b i ^ 2)) := /-impl-/ by
  refine bd_tor_iff.mpr ⟨by positivity, fun F => ?_⟩
  change ∑ k ∈ F, energy (s+1) u k ≤ _
  simp only [energy_succ, Finset.sum_add_distrib]
  rw [Real.sq_sqrt (by positivity), Finset.sum_comm]
  exact add_le_add (hu.sums F) (Finset.sum_le_sum fun i _ => (hd i).sums F)

theorem bd_of_dp_uniform (hu : (tor d).Bd s u a) (hd : ∀ i, (tor d).Bd s (dp i u) a) :
    (tor d).Bd (s+1) u (√(d+1 : ℝ) * a) := /-impl-/ by
  rw [add_comm (d : ℝ)]
  simpa [← one_add_mul, Real.sqrt_mul (by positivity : 0 ≤ (1+d : ℝ)),
    Real.sqrt_sq hu.nonneg] using bd_of_dp hu hd

theorem has_dp_iff :
    (tor d).Has (s+1) u ↔ (tor d).Has s u ∧ ∀ i, (tor d).Has s (dp i u) := /-impl-/ by
  constructor
  · exact fun h => ⟨h.lower (by linarith), fun i => by simpa using h.dp i⟩
  · exact fun h => (bd_of_dp h.1.bd (fun i => (h.2 i).bd)).has

theorem bd_of_dps (n : ℕ) (hu : ∀ w : List (Fin d), w.length ≤ n → (tor d).Bd s (dps w u) a) :
    (tor d).Bd (s+n) u ((d+1 : ℝ)^n * a) := /-impl-/ by
  induction n generalizing u with
  | zero => simpa using hu [] le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    have h := ih (fun w hw => hu w (by omega))
    have hd (i : Fin d) := ih (u := dp i u) (fun w hw => by
      rw [dps_dp]; exact hu (i::w) (by simpa))
    refine (bd_of_dp_uniform h hd).mono ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (by simp) (by decide)⟩) h.nonneg

theorem norm_sq_dp (hu : (tor d).Has (s+1) u) :
    (tor d).norm (s+1) u ^ 2 =
      (tor d).norm s u ^ 2 + ∑ i, (tor d).norm s (dp i u) ^ 2 := /-impl-/ by
  obtain ⟨h, hd⟩ := has_dp_iff.mp hu
  apply (energy_hasSum hu).unique
  rw [funext (energy_succ s u)]
  exact (energy_hasSum h).add (hasSum_sum fun i _ => energy_hasSum (hd i))

/-! ## Sobolev embedding -/

-- begin internal

private lemma cauchy (hu : (tor d).Bd s u a) (hv : (tor d).Bd t v b) :
    SumBd (fun k => (wt k ^ s * ‖u k‖) * (wt k ^ t * ‖v k‖)) (a*b) := by
  refine .of_nonneg (fun _ => by positivity) (fun F => ?_)
  refine le_of_sq_le_sq ?_ (mul_nonneg hu.nonneg hv.nonneg)
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul (hu.sums F) (hv.sums F) (by positivity) (sq_nonneg _))

-- end internal

/-- Sobolev to weighted ℓ¹. -/
theorem sumBd_of_bd (d : ℕ) {s t : ℝ} (h : t + d/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u a}, (tor d).Bd s u a →
      SumBd (fun k => wt k ^ t * ‖u k‖) (C*a) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := bd_one (d := d) (s := t-s) (by linarith)
  refine ⟨C, hC, fun hu => ?_⟩
  simpa [← mul_assoc, ← Real.rpow_add (wt_pos _)] using cauchy h hu

theorem cBd_syn_of_bd (d k : ℕ) {s : ℝ} (h : k + d/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u a}, (tor d).Bd s u a → CBd k (syn u) (C*a) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := sumBd_of_bd d h
  exact ⟨C, hC, fun hu => cBd_syn (by simpa using h hu)⟩

end Torus

theorem HScale.Has.tor_summable_wt (hu : (tor d).Has s u) (h : t + d/2 < s) :
    Summable fun k => wt k ^ t * ‖u k‖ := /-impl-/ by
  obtain ⟨_, _, hc⟩ := sumBd_of_bd d h
  exact (hc hu.bd).summable

theorem HScale.Has.tor_summable (hu : (tor d).Has s u) (h : d/2 < s) :
    Summable u := /-impl-/
  .of_norm (by simpa using hu.tor_summable_wt (t := 0) (by simpa))

theorem HScale.Has.contDiff_syn (hu : (tor d).Has s u) {k : ℕ} (h : k + d/2 < s) :
    ContDiff ℝ k (syn u) := /-impl-/ by
  obtain ⟨_, _, hc⟩ := cBd_syn_of_bd d k h
  exact (hc hu.bd).reg

theorem Torus.cBdD_of_bd (d k : ℕ) {s : ℝ} (h : k + d/2 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u a}, (tor d).Bd s u a → CBdD k u (C*a) := /-impl-/ by
  obtain ⟨_, hC, hc⟩ := cBd_syn_of_bd d k h
  exact ⟨_, hC, fun hu => ⟨_, per_syn _, hc hu, fc_syn (hu.has.tor_summable (by linarith))⟩⟩

/-! ## Pairing and absolute convergence -/

theorem HScale.Bd.sumBd_pair (hu : (tor d).Bd s u a) (hv : (tor d).Bd (-s) v b) :
    SumBd (fun k => u k * v (-k)) (a*b) := /-impl-/ by
  refine (cauchy hu hv.tor_reflect).mono (fun k => ?_)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_mul_mul_comm, ← Real.rpow_add (wt_pos _)]
  simp

theorem HScale.Bd.tor_pair_le (hu : (tor d).Bd s u a) (hv : (tor d).Bd (-s) v b) :
    ‖Torus.pair u v‖ ≤ a*b := /-impl-/
  (hu.sumBd_pair hv).le

theorem HScale.Has.tor_pair_le (hu : (tor d).Has s u) (hv : (tor d).Has (-s) v) :
    ‖Torus.pair u v‖ ≤ (tor d).norm s u * (tor d).norm (-s) v := /-impl-/
  hu.bd.tor_pair_le hv.bd

theorem HScale.Bd.freq_shift (hu : (tor d).Bd s u a) (i : Z d) :
    (tor d).Bd s (fun k => u (k-i)) ((2 * wt i)^|s| * a) := /-impl-/ by
  let c := (2 * wt i)^|s|
  have hc : ‖c‖ = c := Real.norm_of_nonneg (by unfold c; positivity)
  have h := bd_tor_iff.mp (hu.smul_real c)
  rw [← Real.norm_eq_abs, hc] at h
  refine bd_tor_iff.mpr (h.comp_inj (Equiv.subRight i).injective fun k => ?_)
  rw [Pi.smul_apply, norm_smul, hc, Equiv.subRight_apply, ← mul_assoc]
  have : wt k ^ s ≤ wt (k-i) ^ s * c := by
    rw [mul_comm]
    simpa only [sub_sub_cancel] using wt_shift k (k-i) s
  gcongr

theorem HScale.Bd.sumBd_conv (hu : (tor d).Bd s u a) (hv : (tor d).Bd (-s) v b)
    (k : Z d) :
    SumBd (fun l => u l * v (k-l)) ((2 * wt k) ^ |s| * a * b) := /-impl-/ by
  rw [mul_comm _ a, mul_assoc]
  simpa only [neg_sub_neg, wt_neg, abs_neg] using hu.sumBd_pair (hv.freq_shift (-k))

theorem HScale.Has.compat (hu : (tor d).Has s u) (hv : (tor d).Has t v)
    (h : 0 ≤ s+t) : Compat u v := /-impl-/
  fun k => (hu.bd.sumBd_conv (hv.bd.lower (by linarith)) k).summable

theorem HScale.Has.order_mulD (hu : (tor d).Has s u) (hv : (tor d).Has t v)
    (h : 0 ≤ s+t) : HasOrder (mulD u v) |s| := /-impl-/ by
  obtain ⟨a, hu⟩ := hu
  obtain ⟨b, hv⟩ := hv.lower (t := -s) (by linarith)
  refine ⟨2^|s| * a * b, mul_nonneg (mul_nonneg (by positivity) hu.nonneg) hv.nonneg, fun k => ?_⟩
  refine (hu.sumBd_conv hv k).le.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (wt_nonneg _)]
  ring

theorem HScale.Has.compat₃_fast (hu : (tor d).Has s u) (hv : (tor d).Has t v)
    (h : 0 ≤ s+t) {w : D d} (hw : Torus.Fast w) : Compat₃ u v w := /-impl-/
  ((hu.compat hv h).compat₃ (hw.compat (hu.tor_norm.order_mulD hv.tor_norm h).slow)).rotate

/-! ## Duality

One argument suffices for several forms: extend a real functional defined
on a chosen subspace, then rewrite the Riesz representation as the real
part of `pair` with a representative at the dual level. Indeed the level
zero (Hermitian) `HScale.pair` is the inner product in ℓ² on the encoded
data from dual levels (the weights cancel); see also `tor_pair` in
`OffsetAPI` on the two conventions.
-/

namespace Torus

-- begin internal

private lemma inner_pair (x : (tor d).Space s) :
    ∃ v, (tor d).Bd (-s) v ‖x‖ ∧ ∀ u : (tor d).Space s, inner ℝ u x = (pair u.val v).re := by
  let z := (tor d).encode s x
  let v := (tor d).unweight (-s) z
  have hv : (tor d).Bd (-s) v ‖z‖ := bd_tor_iff.mpr ((tor d).sq_unweight (-s) z)
  refine ⟨conjD v, hv.conjD.mono (((tor d).encode s).norm_map x).le, fun u => ?_⟩
  let y : (tor d).Space (-s) := ⟨v, hv.has⟩
  have hy : (tor d).encode (-s) y = z := lp.ext (HScale.weight_right (tor d).one_le)
  have he : pair u.val (conjD v) = conj ((tor d).pair u.val y.val) := by
    change _ = conj (∑' k, conj (u.val k) * v k)
    simp [pair, conjD, Complex.conj_tsum]
  rw [he, (tor d).pair_inner u y, hy]
  rfl

private lemma dual_aux (P : D d → Prop) (L : D d → ℝ)
    (h0 : P 0) (ha : ∀ {u v}, P u → P v → P (u+v)) (hs : ∀ (c : ℝ) {u}, P u → P (c • u))
    (hp : ∀ {u}, P u → (tor d).Has s u)
    (hadd : ∀ u v, P u → P v → L (u+v) = L u + L v)
    (hmul : ∀ (c : ℝ) u, P u → L (c • u) = c * L u)
    (h : ∀ u, P u → (tor d).Bd s u 1 → |L u| ≤ a) :
    ∃ v, (tor d).Bd (-s) v a ∧ ∀ u, P u → L u = (pair u v).re := by
  let S : Submodule ℝ ((tor d).Space s) :=
    { carrier := {x | P x.val}
      zero_mem' := h0
      add_mem' := fun h k => ha h k
      smul_mem' := fun c _ h => hs c h }
  let F : S →ₗ[ℝ] ℝ :=
    { toFun := fun x => L x.val.val
      map_add' := fun x y => hadd _ _ x.property y.property
      map_smul' := fun c x => hmul c _ x.property }
  obtain ⟨x, hx, he⟩ := represent_on S F (fun y hy => h _ y.property (y.val.bd.mono hy))
  obtain ⟨v, hv, hv'⟩ := inner_pair x
  exact ⟨v, hv.mono hx, fun u hu => (he ⟨⟨u, hp hu⟩, hu⟩).symm.trans (hv' _)⟩

private lemma re_ext {x y : ℂ} (h : ∀ c : ℂ, (c*x).re = (c*y).re) : x = y :=
  Complex.ext (by simpa using h 1) (by simpa using h Complex.I)

-- end internal

/-- Dual norm formula: test on finite sequences. -/
theorem bd_of_pair_finite (h : ∀ v, (Function.support v).Finite →
    (tor d).Bd (-s) v 1 → ‖pair u v‖ ≤ a) : (tor d).Bd s u a := /-impl-/ by
  obtain ⟨w, hw, he⟩ := dual_aux (fun v => (Function.support v).Finite) (fun v => (pair u v).re)
    (by simp) (fun hv hv' => (hv.union hv').subset (Function.support_add ..))
    (fun c _ hv => hv.subset (Function.support_smul_subset_right (fun _ => c) _))
    (fun hv => (Fast.of_finite hv).has (-s))
    (fun v z hv hz => by rw [pair_add (.of_finite _ hv) (.of_finite _ hz)]; rfl)
    (fun c v _ => by simp [pair_smul])
    (fun v hv hb => (Complex.abs_re_le_norm _).trans (h v hv hb))
  have hh : u = w := by
    funext k
    refine re_ext (fun c => ?_)
    have h' := he (Pi.single (-k) c) ((Set.finite_singleton _).subset Pi.support_single_subset)
    rw [pair_comm _ w] at h'
    simpa [pair_single, mul_comm] using h'
  simpa [hh] using hw

theorem bd_of_pair (h : ∀ v, Fast v → (tor d).Bd (-s) v 1 → ‖pair u v‖ ≤ a) :
    (tor d).Bd s u a := /-impl-/
  bd_of_pair_finite (fun v hv => h v (.of_finite hv))

/-- Dual of level `s`; `L` need only be defined on more regular inputs. -/
theorem dual (L : D d → ℂ) (hst : s ≤ t) (ha : 0 ≤ a)
    (hadd : ∀ u v, (tor d).Has t u → (tor d).Has t v → L (u+v) = L u + L v)
    (hmul : ∀ (c : ℂ) u, (tor d).Has t u → L (c • u) = c * L u)
    (h : ∀ u, (tor d).Has t u → ‖L u‖ ≤ a * (tor d).norm s u) :
    ∃ v, (tor d).Bd (-s) v a ∧ ∀ u, (tor d).Has t u → L u = pair u v := /-impl-/ by
  obtain ⟨v, hv, he⟩ := dual_aux ((tor d).Has t) (fun u => (L u).re)
    ((tor d).has_zero _) (fun hu => hu.add) (fun c _ hu => hu.smul_real c)
    (fun hu => hu.lower hst)
    (fun u v hu hv => by rw [hadd u v hu hv]; rfl)
    (fun c u hu => by simpa using congrArg Complex.re (hmul c u hu))
    (fun u hu hb => ((Complex.abs_re_le_norm _).trans (h u hu)).trans
      (mul_le_of_le_one_right ha hb.norm_le))
  exact ⟨v, hv, fun u hu => re_ext fun c => by
    simpa [hmul c u hu, smul_pair] using he _ (hu.smul c)⟩

/-- Real version of `dual` (real distributions in physical space). -/
theorem dual_real (L : D d → ℝ) (hst : s ≤ t) (ha : 0 ≤ a)
    (hadd : ∀ u v, (tor d).Has t u → conjD u = u →
      (tor d).Has t v → conjD v = v → L (u+v) = L u + L v)
    (hmul : ∀ (c : ℝ) u, (tor d).Has t u → conjD u = u → L (c • u) = c * L u)
    (h : ∀ u, (tor d).Has t u → conjD u = u → |L u| ≤ a * (tor d).norm s u) :
    ∃ v, (tor d).Bd (-s) v a ∧ conjD v = v ∧
      ∀ u, (tor d).Has t u → conjD u = u → L u = (pair u v).re := /-impl-/ by
  obtain ⟨v, hv, he⟩ := dual_aux (fun u => (tor d).Has t u ∧ conjD u = u) L
    ⟨(tor d).has_zero _, conjD_zero⟩
    (fun hu hv => ⟨hu.1.add hv.1, by rw [conjD_add, hu.2, hv.2]⟩)
    (fun c _ hu => ⟨hu.1.smul_real c, by rw [conjD_real_smul, hu.2]⟩)
    (fun hu => hu.1.lower hst)
    (fun u v hu hv => hadd u v hu.1 hu.2 hv.1 hv.2)
    (fun c u hu => hmul c u hu.1 hu.2)
    (fun u hu hb => (h u hu.1 hu.2).trans (mul_le_of_le_one_right ha hb.norm_le))
  refine ⟨(2⁻¹ : ℝ) • (v + conjD v), ?_, ?_, fun u hu hc => ?_⟩
  · exact ((hv.add hv.conjD).smul_real _).mono (by simp [← two_mul])
  · rw [conjD_real_smul, conjD_add, conjD_conjD, add_comm]
  · have he' : pair u (conjD v) = conj (pair u v) := by rw [conj_pair, hc]
    have h : 0 ≤ t + -s := sub_nonneg.mpr hst
    rw [he u ⟨hu, hc⟩, pair_smul, pair_add (hu.compat hv.has h)
      (hu.compat hv.conjD.has h), he', Complex.real_smul, Complex.re_ofReal_mul,
      Complex.add_re, Complex.conj_re]
    ring

end Torus

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
