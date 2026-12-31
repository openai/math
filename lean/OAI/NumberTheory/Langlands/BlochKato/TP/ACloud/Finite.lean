module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Temperature
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Melt
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Slope

/-!
# Temperature of a finite-rank cloud

For a fixed cloud of finite rank, transferred balls are insensitive
to positive factors whose log is negligible compared to N. Indeed
the base of an exponential bound for these can be taken arbitrarily
close to one, and the fee for passing back to the smaller ball
becomes arbitrarily small after transfer.

Consequently the temperature is literally the quotient of the
transferred unit ball by the transferred ball at 1/Q, and has
length the rank.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ACloud
open scoped _root_.OAI.Analysis.Langlands

open Scale

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  (A : ACloud E X) (T : Zoom E)

private theorem weighted {a : ℝ≥0} (ha : 1 < a) :
    Tendsto (fun n => weight n * A.H (a^(n+1))) uf.f
      (𝓝 (ENNReal.ofReal ((Real.log 2)⁻¹) * A.rank * ENNReal.ofReal (Real.log a))) := by
  rw [mul_assoc]
  have t : Tendsto (fun n : ℕ => n+1) uf.f atTop :=
    (tendsto_add_atTop_nat 1).mono_left uf_le
  convert ENNReal.Tendsto.const_mul ((A.tendsto_power ha).comp t)
    (Or.inr ENNReal.ofReal_ne_top) using 1
  funext n
  simp [melt_weight, mul_assoc, ENNReal.div_eq_inv_mul]

local notation "aX" => (fun _ : ℕ => A)
variable (hf : A.rank ≠ ⊤) {k : HR}
include hf

private theorem melt_sub (hk : 0 < k) (h : k.log ≺ₙ N) (r : HR) :
    T.floe aX (k*r) ⊆ T.floe aX r := by
  rcases le_or_gt r 0 with hr|hr
  · rw [T.floe_nonpos aX (mul_nonpos_of_nonneg_of_nonpos hk.le hr),
      T.floe_nonpos aX hr]
  rw [T.floe_as aX (show uf.cls (fun n => k.rep n * r.rep n) = k*r by ultra; simp)]
  have stable (g : ℕ → ℝ) : ∀ᶠ n in uf.f, E.Stable (A.ball (g n).toNNReal) :=
    Eventually.of_forall fun _ => A.stable _
  have big := stable (fun n => k.rep n * r.rep n)
  have small := stable r.rep
  have full := T.full_stone_zoom (X := fun _ => X) (Eventually.of_forall fun _ => A.stone)
  refine full.stone.reflect (full.compact small) ?_
  refine melt_vanish (ENNReal.mul_ne_top
    (show ENNReal.ofReal ((Real.log 2)⁻¹) ≠ ⊤ from ENNReal.ofReal_ne_top) hf) ?_
  intro b hb
  let a : ℝ≥0 := ⟨b, zero_le_one.trans hb.le⟩
  refine le_of_tendsto_of_tendsto (T.tendsto_h big small) (A.weighted (a := a) hb) ?_
  have m := melt_rate hk h hb
  ultra at hk
  ultra at hr
  filter_upwards [m, hk, hr] with n i j p
  apply mul_le_mul_right
  rw [Real.toNNReal_mul j.le, mul_comm (k.rep n).toNNReal, A.h_mul (Real.toNNReal_pos.mpr p)]
  apply A.H_mono
  rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_pow]
  exact i

theorem floe_eq_of_mul (hk : 0 < k) (h : k.log ≺ₙ N) (r : HR) :
    T.floe aX (k*r) = T.floe aX r := by
  apply Subset.antisymm (A.melt_sub T hf hk h r)
  simpa only [inv_mul_cancel_left₀ hk.ne'] using
    (A.melt_sub T hf (inv_pos.mpr hk) (melt_rate_inv h) (k*r))

theorem ice_eq_floe (r : HR) : (T.ice aX r : Set _) = T.floe aX r := by
  refine Subset.antisymm ?_ (fun _ => T.ice_of_floe aX)
  rintro x ⟨l, p, h, t⟩
  rcases le_total 1 l with ge|le
  · exact A.melt_sub T hf p (qp_melt_rate ge h) r t
  rcases le_total 0 r with hr|hr
  · exact T.floe_mono aX (mul_le_of_le_one_left hr le) t
  rwa [T.floe_nonpos aX (mul_nonpos_of_nonneg_of_nonpos p.le hr), ← T.floe_nonpos aX hr] at t

theorem ice_eq_of_mul (hk : 0 < k) (h : k.log ≺ₙ N) (r : HR) :
    T.ice aX (k*r) = T.ice aX r := by
  apply SetLike.coe_injective
  rw [A.ice_eq_floe T hf, A.ice_eq_floe T hf, A.floe_eq_of_mul T hf hk h]

theorem warm_eq : (A.warm T : Set _) = T.set fun _ => A.ball 1 := by
  rw [warm, A.ice_eq_floe T hf,
    T.floe_as aX (show uf.cls (fun _ => (1:ℝ)) = 1 by ultra; simp)]
  simp

theorem cold_eq_mul {δ : ℝ≥0} (hδ : 0 < δ) :
    (A.cold T : Set _) = T.set fun n => A.ball (δ * 2⁻¹^(n+1)) := by
  have p : 0 < uf.std (δ:ℝ) := by ultra; exact Eventually.of_forall fun _ => hδ
  have l : (uf.std (δ:ℝ)).log ≺ₙ N := by
    have h : (uf.std (δ:ℝ)).log = uf.std (Real.log δ) := by ultra; simp
    rw [h]
    growth [huge_N]
  have m : uf.cls (fun n => ((δ * 2⁻¹^(n+1) : ℝ≥0):ℝ)) =
      uf.std (δ:ℝ) * Q.intReal⁻¹ := by
    unfold Q
    ultra
    simp [q]
  rw [cold, ← A.ice_eq_of_mul T hf p l, A.ice_eq_floe T hf, T.floe_as aX m]
  simp only [Real.toNNReal_coe]

theorem cold_eq : (A.cold T : Set _) = T.set fun n => A.ball (2⁻¹^(n+1)) := by
  simpa using A.cold_eq_mul T hf one_pos

omit hf in
include A in
theorem zoom_full : T.Full (fun _ => X) :=
  T.full_stone_zoom (Eventually.of_forall fun _ => A.stone)

theorem ice_compact (r : HR) : T.target.Compact (T.ice aX r : Set (T.Obj (fun _ => X))) := by
  rw [A.ice_eq_floe T hf]
  exact (A.zoom_full T).compact (Eventually.of_forall fun _ => A.stable _)

theorem warm_stone : T.target.Stone (A.warm T) :=
  (A.zoom_full T).stone.submodule (A.ice_compact T hf 1)

theorem temp_stone : T.target.Stone (A.Temp T) :=
  (A.warm_stone T hf).module_quotient
    ((A.warm_stone T hf).comap (A.zoom_full T).stone (A.ice_compact T hf _) _)

omit hf in
theorem temp_length_eq_h :
    T.target.length (A.Temp T) = T.target.h (A.warm T : Set (T.Obj (fun _ => X))) (A.cold T) := by
  unfold Temp
  rw [Point.length_quotient]
  have i : ((A.warm T).subtype '' univ) = (A.warm T : Set _) := by
    rw [image_univ]; exact Subtype.range_coe
  exact ((T.target.equivar_linearMap (A.warm T).subtype).h_preimage univ (A.cold T)).trans
    (by rw [i])

omit hf in
private theorem weighted_two :
    Tendsto (fun n => weight n * E.h (A.ball 1) (A.ball (2⁻¹^(n+1)))) uf.f (𝓝 A.rank) := by
  have t := A.weighted (a := 2) (by norm_num)
  push_cast at t
  rw [mul_comm _ A.rank, mul_assoc, ← ENNReal.ofReal_mul
    (inv_nonneg.mpr melt_log_two_pos.le), inv_mul_cancel₀ melt_log_two_pos.ne',
    ENNReal.ofReal_one, mul_one] at t
  apply t.congr
  intro n
  rw [A.h_eq (by positivity)]
  simp

theorem temp_length : T.target.length (A.Temp T) = A.rank := by
  rw [A.temp_length_eq_h, A.warm_eq T hf, A.cold_eq T hf]
  exact tendsto_nhds_unique (T.tendsto_h (Eventually.of_forall fun _ => A.stable _)
    (Eventually.of_forall fun _ => A.stable _)) A.weighted_two

end OAI.NumberTheory.Langlands.BlochKato.TP.ACloud
