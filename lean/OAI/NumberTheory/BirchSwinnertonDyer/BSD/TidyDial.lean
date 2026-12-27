module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global

/-!
# Tidy dials

Tidiness of interpolation operators needs control on the number of terms
and the pole widths. For the last rewrite we use the estimate after
precomposition, so can charge just the tariff of the product.

Also here: the same estimates for the composite jumps and recoup operators
used in continuation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 P3 P3.Odd Pole Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace P3.Odd

lemma Ruler.count_le (r : Ruler) : r.count ≤ 2 * (r.m + 1 : ℝ) * (r.s / r.e) + 1 := by
  refine (r.half.mesh_bound r.e_pos).trans (add_le_add ?_ le_rfl)
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ r.e_pos.le
  have h := r.w_le
  unfold top at h
  change r.w/2 - 0 ≤ _
  linarith

variable {I : Type} {b : Budget I} {r : I → Ruler}
  (hm : ScaledModerate b.v b.T (fun i => (r i).m))
  (hs : ScaledModerate b.v b.T (fun i => (r i).s))

include hm hs

lemma toll_ok : WidthOK b (fun i => ((r i).s • toll (r i).m)⁺) :=
  .of_bound (hs.mul ((ScaledModerate.const _ _ 1000).mul
    ((hm.add (.const _ _ 1)).pow 3))) fun i => by
      rw [posPart_eq_self.mpr (smul_nonneg (r i).s_pos.le (toll_nonneg _))]
      change Pole.width (_ • _) ≤ _
      rw [width_smul]
      exact mul_le_mul_of_nonneg_left (width_toll_le _) (r i).s_pos.le

lemma tariff_ok {J : I → NonemptyInterval ℝ} {z : I → Qbar}
    (hi : ∀ i, J i ≤ (r i).band)
    (h : ScaledModerate b.v b.T (fun i => (r i).s * hgt (z i))) :
    WidthOK b (fun i => ((r i).tariff (J i) (z i))⁺) := by
  have m := hm.add (.const _ _ 1)
  refine .of_bound ((hs.mul ((ScaledModerate.const _ _ 1000).mul (m.pow 3))).add (m.mul h))
    fun i => ((r i).width_tariff_le (hi i)).trans ?_
  rw [mul_assoc (_ + 1)]

end P3.Odd

namespace P2.Realization

variable (R : Realization) [R.World] {I : Type} {b : Budget I} (x : I → ℝ)

/-- Summation of a varying number of tidy operators. -/
lemma tidy_sum_op {n : I → ℕ}
    (f : ∀ i, Fin (n i) → R.Operator (x i))
    (hn : ScaledModerate b.v b.T (fun i => n i))
    (h : TidyMotion R.plot (b.comp Sigma.fst) (fun ij : Σ i, Fin (n i) => f ij.1 ij.2)) :
    TidyMotion R.plot b (fun i => ∑ j, f i j) :=
  TidyMotion.sum (R.tidy_sWire ..) (R.tidy_sWire ..) _ (by simpa using hn) h

lemma tidy_nsmul_op {f : ∀ i, R.Operator (x i)} (h : TidyMotion R.plot b f)
    {n : I → ℕ} (hn : ScaledModerate b.v b.T (fun i => n i)) :
    TidyMotion R.plot b (fun i => n i • f i) :=
  h.nsmul (R.tidy_sWire ..) (R.tidy_sWire ..) hn

section
variable {r : I → Ruler}

lemma tidy_sample
    (hm : ScaledModerate b.v b.T (fun i => (r i).m))
    (hs : ScaledModerate b.v b.T (fun i => (r i).s))
    (c) (j : ∀ i, Fin (r i).count) (k : ∀ i, Fin (r i).m) :
    TidyMotion R.plot b (fun i =>
      ((r i).sample Qbar (j i)).term (R.ops (x i)) ((r i).ori c) (k i)) := by
  refine R.estimates.tidy_term (fun i => (r i).valid _ _) _ (toll_ok hm hs) fun i =>
    ((R.costs _).term_admits ((r i).valid _ _) ((r i).sample_box _) _).mono ?_
  exact (le_add_of_nonneg_right
    (smul_nonneg (mul_nonneg (by norm_num) (r i).w_pos.le) H_nonneg)).trans (r i).cost_le

lemma tidy_drift
    (hm : ScaledModerate b.v b.T (fun i => (r i).m))
    (hs : ScaledModerate b.v b.T (fun i => (r i).s))
    (c) (j : ∀ i, Fin (r i).count) :
    TidyMotion R.plot b (fun i => (r i).drift (R.ops (x i)) c (j i)) := by
  refine R.tidy_sum_op x _ hm ?_
  refine .mul (R.tidy_sample _ (hm.comp Sigma.fst) (hs.comp Sigma.fst) _ _ _)
    (R.tidy_nsmul_op _ (R.estimates.tidy_proj ..) ((hm.comp Sigma.fst).of_le' fun ik => ?_))
  rw [abs_of_nonneg (by positivity)]
  exact Nat.cast_le.mpr ik.2.isLt

variable {J : I → NonemptyInterval ℝ} {z : I → Qbar}
  (hi : ∀ i, J i ≤ (r i).band)
  (hz : ∀ i, z i ≠ 0)
  (hm : ScaledModerate b.v b.T (fun i => (r i).m))
  (hs : ScaledModerate b.v b.T (fun i => (r i).s))

include hi hz hm hs

lemma tidy_tune
    (h : WidthOK b (fun i => ((r i).tariff (J i) (z i))⁺))
    (c) (j : ∀ i, Fin (r i).count) :
    TidyMotion R.plot b (fun i => (r i).tune (R.ops (x i)) (J i) (z i) c (j i)) := by
  simp only [Ruler.tune, mul_assoc]
  refine R.estimates.tidy_repl_mul
    (.mul (R.estimates.tidy_proj ..) (R.tidy_drift x hm hs c j)) h fun i => ?_
  rw [← mul_assoc]
  exact (r i).tune_admits (R.costs _) (hi i) (hz i) _ _

variable (he : ScaledModerate b.v b.T (fun i => (r i).s / (r i).e))
include he

/-- Dial interpolation is tidy if parameters and tariff are cheap. -/
lemma tidy_dial' (h : WidthOK b (fun i => ((r i).tariff (J i) (z i))⁺)) :
    TidyMotion R.plot b (fun i => (r i).dial (R.ops (x i)) (J i) (z i)) := by
  have n : ScaledModerate b.v b.T (fun i => (r i).count) :=
    ((((ScaledModerate.const _ _ 2).mul (hm.add (.const _ _ 1))).mul he).add (.const _ _ 1)).of_le'
      fun i => by
        rw [abs_of_nonneg (by positivity)]
        exact (r i).count_le
  have t (c) : TidyMotion R.plot b (fun i => ∑ j, (r i).tune (R.ops (x i)) (J i) (z i) c j) :=
    R.tidy_sum_op x _ n
      (R.tidy_tune _ (fun _ => hi _) (fun _ => hz _) (hm.comp Sigma.fst) (hs.comp Sigma.fst)
        (h.pull _) _ _)
  simp only [Ruler.dial, Fintype.sum_bool]
  exact (t _).add (t _)

/-- Dial interpolation is tidy. -/
lemma tidy_dial (h : ScaledModerate b.v b.T (fun i => (r i).s * hgt (z i))) :
    TidyMotion R.plot b (fun i => (r i).dial (R.ops (x i)) (J i) (z i)) :=
  R.tidy_dial' x hi hz hm hs he (tariff_ok hm hs hi h)

end

end P2.Realization

namespace P3.Odd.Drop

def bill (k : ℕ) : ℝ :=
  max (max k (loss k)) (max (refund k).n
    (2 ^ ⌈3 * loss k * k / Real.log 2⌉₊ : ℝ))

structure Budgeted {I : Type} (b : Budget I) (d : I → Drop) : Prop where
  funds : ScaledModerate b.v b.T (fun i => bill (d i).k)
  cutoff : ScaledModerate b.v b.T (fun i => (d i).a)

namespace Budgeted

variable {I : Type} {b : Budget I} {d : I → Drop} (h : Budgeted b d)
include h

lemma pull {J : Type} (f : J → I) : Budgeted (b.comp f) (d ∘ f) :=
  ⟨h.funds.comp _,h.cutoff.comp _⟩

lemma ratio : ScaledModerate b.v b.T (fun i => (d i).k) :=
  h.funds.of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact le_max_of_le_left (le_max_left ..)

lemma price : ScaledModerate b.v b.T (fun i => loss (d i).k) :=
  h.funds.of_le' fun i => by
    rw [abs_of_nonneg (zero_le_one.trans (one_le_loss _))]
    exact le_max_of_le_left (le_max_right ..)

lemma amount : ScaledModerate b.v b.T (fun i => (d i).amt) :=
  h.price.mul h.cutoff

lemma n : ScaledModerate b.v b.T (fun i => (refund (d i).k).n) :=
  h.funds.of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact le_max_of_le_right (le_max_left ..)

lemma factor : ScaledModerate b.v b.T (fun i => Drop.factor (d i).k) := by
  simp only [Drop.factor, Nat.cast_pow]
  exact h.n.pow _

lemma exp_power (j : ∀ i, Fin ((d i).k-1)) :
    ScaledModerate b.v b.T (fun i => (2 ^ (d i).power (j i) (loss (d i).k) : ℕ)) :=
  h.funds.of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    push_cast
    exact le_max_of_le_right (le_max_of_le_right
      (pow_le_pow_right₀ one_le_two ((d i).power_bound _ (zero_le_one.trans (one_le_loss _)))))

lemma ok : WidthOK b (fun i => (d i).fee) :=
  .of_bound ((ScaledModerate.const _ _ 32).mul h.amount)
    (fun i => by change Pole.width _ ≤ _; simp [fee,Z])

lemma tariff (j : ∀ i, Fin ((d i).k-1)) :
    WidthOK b (fun i => ((d i).r.tariff ((d i).target (j i)) ((d i).center (j i)))⁺) := by
  refine h.ok.of_le fun i => sup_le (((d i).tariff_le _).trans ?_) (d i).fee_nonneg
  refine (sub_le_self _ (smul_nonneg (d i).amt_pos.le H_nonneg)).trans ?_
  exact smul_le_smul_of_nonneg_right (by linarith [(d i).amt_pos]) (atBase_nonneg _)

end Budgeted
end P3.Odd.Drop

namespace P2.Realization
open Drop
variable (R : Realization) [R.World] {I : Type} {b : Budget I} (x : I → ℝ) {d : I → Drop}

section
variable (h : Budgeted b d)
include h

lemma tidy_piece (j : ∀ i, Fin ((d i).k-1)) :
    TidyMotion R.plot b (fun i => (d i).piece (R.ops (x i)) (refund (d i).k).n
      (loss (d i).k) (j i)) := by
  refine R.tidy_nsmul_op x (R.tidy_dial' x (fun i => (d i).target_le _)
    (fun i => (d i).center_ne _) h.ratio ?_ ?_ (h.tariff j)) (h.exp_power j)
  · exact h.cutoff.of_le' fun i => by rw [abs_of_pos (d i).r.s_pos]; exact (d i).s_le
  · exact (ScaledModerate.const _ _ 8).congr fun i => by
      rw [eq_div_iff (d i).r.e_pos.ne', e_eq]
      ring

lemma tidy_hue (c) :
    TidyMotion R.plot b (fun i => (d i).hueOp (R.ops (x i)) (refund (d i).k).n
      (loss (d i).k) c) := by
  simp only [hueOp, Finset.sum_filter]
  refine R.tidy_sum_op x _ (h.ratio.of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr (Nat.sub_le ..)) ?_
  exact TidyMotion.indicator (R.tidy_sWire ..) (R.tidy_sWire ..) _
    ((R.tidy_piece (fun i : Σ i, Fin ((d i).k-1) => x i.1) (h.pull Sigma.fst) Sigma.snd).pull
      Subtype.val)

lemma tidy_laggard :
    TidyMotion R.plot b (fun i => (d i).laggard (R.ops (x i))) := by
  have f := R.tidy_hue x h false
  have g := R.tidy_hue x h true
  exact ((R.tidy_nsmul_op _ f h.n).add (R.tidy_nsmul_op _ g h.n)).sub (g.mul f)

lemma tidy_jump :
    TidyMotion R.plot b (fun i => (d i).jump (R.ops (x i))) :=
  (TidyMotion.natCast (R.tidy_sWire ..) h.factor).sub (R.tidy_laggard x h)

end
end P2.Realization

namespace P3.Odd.Recoup

def bill (r : Recoup) (k : ℕ) : ℝ :=
  max k (max (r.refund k).n (r.refund k).c)

structure Budgeted (r : Recoup) {I : Type} (b : Budget I) (d : I → Drop) : Prop where
  funds : ScaledModerate b.v b.T (fun i => r.bill (d i).k)
  cutoff : ScaledModerate b.v b.T (fun i => (d i).a)

namespace Budgeted

variable {r : Recoup} {I : Type} {b : Budget I} {d : I → Drop} (h : r.Budgeted b d)
include h

lemma ratio : ScaledModerate b.v b.T (fun i => (d i).k) :=
  h.funds.of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact le_max_left ..

lemma n : ScaledModerate b.v b.T (fun i => (r.refund (d i).k).n) :=
  h.funds.of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact le_max_of_le_right (le_max_left ..)

lemma price : ScaledModerate b.v b.T (fun i => (r.refund (d i).k).c) :=
  h.funds.of_le' fun i => by
    rw [abs_of_nonneg (zero_le_one.trans (r.refund _).one_le)]
    exact le_max_of_le_right (le_max_right ..)

lemma ok : WidthOK b (fun i => r.base (d i)) :=
  .of_bound (h.price.mul h.cutoff) fun i => by change Pole.width _ ≤ _; simp [base]

end Budgeted
end P3.Odd.Recoup

namespace P2.Realization

variable (R : Realization) [R.World] {r : Recoup} {I : Type} {b : Budget I}
    (x : I → ℝ) {d : I → Drop} (h : r.Budgeted b d) {t : I → Thin}
    (ht : ScaledModerate b.v b.T (fun i => (t i).δ⁻¹))

include h ht

lemma tidy_recoup :
    TidyMotion R.plot b (fun i => r.highOp (d i) (t i) (R.ops (x i))) := by
  refine R.tidy_dial' x (fun i => r.low_le (d i) (t i)) (fun i => r.center_ne _) ?_ ?_ ?_ ?_
  · change ScaledModerate _ _ (fun i => (r.samples (d i).k : ℝ))
    simp only [Recoup.samples, Nat.cast_mul]
    exact (ScaledModerate.const ..).mul h.ratio
  · exact h.cutoff.of_le' fun i => by
      rw [abs_of_pos (r.ruler _ _).s_pos]; exact (d i).ratio_le
  · refine ht.congr fun i => (eq_div_iff (r.ruler _ _).e_pos.ne').mpr ?_
    change _ * (_ * (t i).δ) = _
    rw [mul_comm _ (t i).δ, inv_mul_cancel_left₀ (t i).pos.ne']
    rfl
  · exact h.ok.of_le fun i =>
      sup_le ((r.tariff_le _ _).trans (r.fee_le _)) (r.base_nonneg _)

lemma tidy_recoup_low :
    TidyMotion R.plot b (fun i => r.lowOp (d i) (t i) (R.ops (x i))) :=
  (TidyMotion.natCast (R.tidy_sWire ..) h.n).sub (R.tidy_recoup x h ht)

end P2.Realization
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
