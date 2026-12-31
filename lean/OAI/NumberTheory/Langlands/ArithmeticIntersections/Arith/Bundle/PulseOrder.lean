module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PulseCall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Cut call and put estimates and order payment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac
variable {R : Arith}

variable {A B : R.Bundle} {X Y Z : A.Cut}

lemma Rational.rk_sat (hx : A.Rational X) : R.rk (A.sat X).obj = rk X := by
  rw [← A.rank_fiber, hx.fiber_sat]
  rfl

private lemma rk_proj_push {C : R.C} {U V : Sb C} (h : U ≤ V) :
    R.rk (U.proj.push V).obj = R.rk V.obj - R.rk U.obj := by
  have k := R.rkLength.sb_push_add U.proj V
  rw [Sb.ker_proj, inf_eq_right.mpr h] at k
  exact eq_sub_of_add_eq k

lemma rk_band (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y) :
    R.rk ((A.sat X).proj.push (A.sat Y)).obj = rk Y - rk X := by
  rw [rk_proj_push ((hx.sat_le_sat hy).mpr h), hx.rk_sat, hy.rk_sat]

section

variable [Coherent R]

lemma cc_nonneg (A : R.Bundle) (X Y) (t : ℝ) : 0 ≤ A.cc X Y t :=
  R.capacity_nonneg ..

lemma le_cc (hx : A.Rational X) (hy : A.Rational Y) (hz : A.Rational Z)
    (hxz : X ≤ Z) (hzy : Z ≤ Y) (t : ℝ) :
    A.rd Z - A.rd X - t * (rk Z - rk X) ≤ A.cc X Y t := by
  have he := (A.sat X).proj.push_mono ((hz.sat_le_sat hy).mpr hzy)
  have k := (R.chi_le_capacity _ _).trans (R.capacity_mono (-t) he)
  rw [chi, rk_band hx hz hxz, R.deg_proj_push,
    inf_eq_right.mpr ((hx.sat_le_sat hz).mpr hxz), ← hz.rd_eq, ← hx.rd_eq,
    neg_mul, ← sub_eq_add_neg] at k
  exact k

omit [Coherent R] in
lemma cc_le (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y) {t c : ℝ}
    (k : ∀ Z, A.Rational Z → X ≤ Z → Z ≤ Y →
      A.rd Z - A.rd X - t * (rk Z - rk X) ≤ c) :
    A.cc X Y t ≤ c := by
  refine R.capacity_le fun S => ?_
  let B := (A.sat X).proj.push (A.sat Y)
  let T := B.incl.push S
  have rT : R.rk T.obj = R.rk S.obj := R.rkLength.sb_push_monic B.incl_monic S
  have dT : R.deg T.obj = R.deg S.obj := R.deg_push_of_monic B.incl_monic S
  let V := (A.sat X).proj.pull T
  have hV : (A.sat X).proj.push V = T := (A.sat X).proj_epic.push_pull T
  have hXV : A.sat X ≤ V := by
    simpa using (A.sat X).proj.pull_mono (bot_le (a := T))
  have hVY : V ≤ A.sat Y := by
    have hT : T ≤ (A.sat X).proj.push (A.sat Y) := (B.incl.push_le_range S).trans_eq B.range_incl
    exact ((A.sat X).proj.pull_mono hT).trans_eq (by
      rw [Mor.pull_push, Sb.ker_proj, sup_eq_left.mpr ((hx.sat_le_sat hy).mpr h)])
  have hz := A.rational_fiber V
  have hxz := (hx.sat_le_sat hz).mp (hXV.trans (hz.le_sat_iff.mpr le_rfl))
  have d : R.deg V.obj ≤ A.rd (A.fiber V) :=
    EReal.coe_le_coe_iff.mp ((A.deg_le_d_fiber V).trans_eq hz.coe_rd.symm)
  rw [chi, ← dT, ← rT, ← hV, R.deg_proj_push, inf_eq_right.mpr hXV, rk_proj_push hXV,
    hx.rk_sat, ← A.rank_fiber, ← hx.rd_eq, neg_mul, ← sub_eq_add_neg]
  exact (sub_le_sub (sub_le_sub d le_rfl) le_rfl).trans (k _ hz hxz (hy.le_sat_iff.mp hVY))

lemma le_put (hx : A.Rational X) (hy : A.Rational Y) (hz : A.Rational Z)
    (hxz : X ≤ Z) (hzy : Z ≤ Y) (t : ℝ) :
    A.rd Z - A.rd Y + t * (rk Y - rk Z) ≤ A.put X Y t := by
  rw [put]
  linarith only [le_cc hx hy hz hxz hzy t]

omit [Coherent R] in
lemma put_le (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y) {t c : ℝ}
    (k : ∀ Z, A.Rational Z → X ≤ Z → Z ≤ Y →
      A.rd Z - A.rd Y + t * (rk Y - rk Z) ≤ c) :
    A.put X Y t ≤ c := by
  rw [put, sub_le_iff_le_add]
  exact cc_le hx hy h fun Z hz hxz hzy => by linarith only [k Z hz hxz hzy]

lemma put_nonneg (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y) (t : ℝ) :
    0 ≤ A.put X Y t := by
  simpa using le_put hx hy hy h le_rfl t

lemma cc_anti (A : R.Bundle) (X Y) : Antitone (A.cc X Y) :=
  fun _ _ h => R.capacity_monotone _ (neg_le_neg h)

lemma capacity_neg_eq (A : R.Bundle) (t : ℝ) : R.capacity (-t) A.obj = A.dPlus t := by
  rw [capacity_eq_dPlus, neg_neg]

lemma cc_bot_capacity (A : R.Bundle) (Y : A.Cut) (t : ℝ) :
    A.cc ⊥ Y t = R.capacity (-t) (A.sat Y).obj := by
  rw [cc, sat_bot]
  exact R.capacity_push_of_monic _ (by simp [Mor.monic_iff_ker]) _

lemma cc_bot (hy : A.Rational Y) (t : ℝ) : A.cc ⊥ Y t = hy.subbundle.dPlus t := by
  rw [cc_bot_capacity]
  exact capacity_neg_eq hy.subbundle t

lemma cc_top (hx : A.Rational X) (t : ℝ) : A.cc X ⊤ t = hx.quotBundle.dPlus t := by
  rw [cc, sat_top, Mor.push_top, (A.sat X).proj_epic.range, capacity_top]
  exact capacity_neg_eq hx.quotBundle t

lemma cc_bot_top (A : R.Bundle) (t : ℝ) : A.cc ⊥ ⊤ t = A.dPlus t := by
  rw [cc_bot_capacity, sat_top, capacity_top, capacity_neg_eq]

lemma put_bot (hy : A.Rational Y) (t : ℝ) : A.put ⊥ Y t = hy.subbundle.dNeg t := by
  rw [put, cc_bot hy, rd_bot, Sb.rk_bot, sub_zero, sub_zero, hy.rd_eq, ← hy.rk_sat]
  rw [dNeg, rank_eq_rk]
  rfl

lemma put_top (hx : A.Rational X) (t : ℝ) : A.put X ⊤ t = hx.quotBundle.dNeg t := by
  have k := rk_band hx A.rational_top le_top
  rw [sat_top, Mor.push_top, (A.sat X).proj_epic.range, R.rk_top] at k
  rw [put, cc_top hx, rd_top, hx.rd_eq, ← k]
  have d : _ = A.deg - _ := R.deg_quot (A.sat X)
  rw [← d]
  rw [dNeg, rank_eq_rk]
  rfl

lemma put_bot_top (A : R.Bundle) (t : ℝ) : A.put ⊥ ⊤ t = A.dNeg t := by
  have k := A.rational_top.rk_sat
  rw [sat_top, R.rk_top] at k
  rw [put, cc_bot_top, rd_bot, rd_top, Sb.rk_bot, sub_zero, sub_zero, ← k]
  rw [dNeg, rank_eq_rk]

/-! ## Excess and order -/

omit [Coherent R] in
lemma weight_excess_eq {v : Place R} (s : Specialization v) [s.Good] (a b : ℝ)
    (A : R.Bundle) (X Y : A.Cut) :
    v.weight * s.excess a b A X Y = v.weight * width a b * gap X Y -
      gap (s.sp a b A X) (s.sp a b A Y) := by
  rw [Specialization.excess, gap, gap, s.rk_sp, rk_sb, mul_sub, mul_sub, Place.len,
    mul_div_cancel₀ _ v.weight_pos.ne', sub_sub_sub_cancel_left]
  rw [← mul_assoc]
  rfl

omit [Coherent R] in
lemma gap_charge [Excess R] {ι : Type*} {v : ι → Place R}
    (h : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ) (hx : A.Rational X) (hy : A.Rational Y) :
    (∑ i ∈ t, (v i).weight * width (a i) (b i)) * gap X Y ≤
      A.rd (X ⊔ Y) + A.rd (X ⊓ Y) - A.rd X - A.rd Y +
      ∑ i ∈ t, gap ((s i).sp (a i) (b i) A X) ((s i).sp (a i) (b i) A Y) := by
  rw [← sub_le_iff_le_add]
  have k := sum_weight_mul_excess_le h s t a b hx hy
  simpa only [rd, weight_excess_eq, Finset.sum_sub_distrib, ← Finset.sum_mul] using k

lemma order_pay [Excess R] {ι : Type*} {v : ι → Place R}
    (h : Pairwise (fun i j => (v i).Coprime (v j)))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ) (hx : A.Rational X) (hy : A.Rational Y)
    {P Q : A.Cut} (hp : A.Rational P) (hq : A.Rational Q)
    (hp' : P ≤ X ⊓ Y) (hq' : X ⊔ Y ≤ Q) (u w : ℝ) :
    (u - w + ∑ i ∈ t, (v i).weight * width (a i) (b i)) * gap X Y ≤
      A.put P X u + A.cc Y Q w +
      ∑ i ∈ t, gap ((s i).sp (a i) (b i) A X) ((s i).sp (a i) (b i) A Y) := by
  have lo := le_put hp hx (hx.inf hy) hp' inf_le_left u
  have hi := le_cc hy hq (hx.sup hy) le_sup_right hq' w
  rw [show rk (X ⊔ Y) - rk Y = gap X Y by rw [gap]; linarith only [rk_sup_add_rk_inf X Y]] at hi
  rw [← gap] at lo
  linarith only [gap_charge h s t a b hx hy, lo, hi]

omit [Coherent R] in
lemma gap_charge_one [Excess R] {v : Place R} (s : Specialization v) [s.Good] (a b : ℝ)
    (hx : A.Rational X) (hy : A.Rational Y) :
    v.weight * width a b * gap X Y ≤
      A.rd (X ⊔ Y) + A.rd (X ⊓ Y) - A.rd X - A.rd Y +
      gap (s.sp a b A X) (s.sp a b A Y) := by
  simpa using gap_charge (v := fun _ : Unit => v)
    (by intro i j h; exact (h (Subsingleton.elim ..)).elim)
    (fun _ => s) {()} (fun _ => a) (fun _ => b) hx hy

/-! ## Tensor payments -/

private lemma capacity_push_kernel {C D : R.C} (S : Sb C) (f : Mor C D) (w : ℝ) :
    R.capacity w (f.push S).obj =
      R.capacity w (S.incl.pull (f.ker ⊓ S)).quot := by
  have e : S.incl.pull (f.ker ⊓ S) = S.incl.pull f.ker := by
    rw [← S.range_incl, ← Mor.push_pull, Sb.range_incl, S.incl_monic.pull_push]
  rw [e, ← Mor.ker_seq]
  simpa [Mor.range_seq] using
    (R.capacity_iso w (S.incl ≫ₐ f).quotKerIsoRange).symm

private lemma capacity_rect {C D : R.C} [IsBundle D]
    {U W : Sb C} (h : U ≤ W) (V : Sb D) [IsBundle U.quot] [IsBundle V.quot] (w : ℝ) :
    R.capacity w ((U.tensor V).proj.push (W.tensor V)).obj =
      R.capacity w ((U.proj.push W).obj ⊗ₒ V.obj) := by
  let f := U.proj ⊗ₐ aid D
  have ker : f.ker = (tRight D).sub U := ((R.exact_right D).sub_eq_ker_proj U).symm
  have e : f.ker ⊓ W.tensor V = U.tensor V := by
    rw [ker]
    apply le_antisymm
    · rw [U.tensor_eq_inf_of_monic V ((R.exact_right _).map_monic U.incl_monic), ← Sb.top_tensor]
      exact inf_le_inf le_rfl (Sb.tensor_mono le_top le_rfl)
    · rw [← Sb.tensor_top]
      exact le_inf (Sb.tensor_mono le_rfl le_top) (Sb.tensor_mono h le_rfl)
  have g := capacity_push_kernel (W.tensor V) f w
  rw [e] at g
  rw [capacity_push_kernel, Sb.ker_proj, inf_eq_left.mpr (Sb.tensor_mono h le_rfl),
    ← g, Sb.push_tensor, Mor.aid_push, Sb.tensor]
  exact R.capacity_range_of_monic w (monic_tensor (U.proj.push W).incl_monic V.incl_monic)

end

variable [Compatible R] [DeviationAPI]

lemma cc_tensor {V : B.Cut} (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y)
    (hv : B.Rational V) (s t : ℝ) :
    (A.tensor B).cc (X.tensor V) (Y.tensor V) (s+t) ≤
      A.cc X Y s * rk V + (rk Y - rk X) * B.cc ⊥ V t := by
  have := hx.isSat.2
  have := hv.isSat.2
  rw [cc, hx.sat_tensor hv, hy.sat_tensor hv,
    capacity_rect ((hx.sat_le_sat hy).mpr h), neg_add,
    ← hv.rk_sat, ← rk_band hx hy h, cc_bot_capacity]
  exact R.capacity_tensor_le ..

lemma put_tensor {V : B.Cut} (hx : A.Rational X) (hy : A.Rational Y) (h : X ≤ Y)
    (hv : B.Rational V) (s t : ℝ) :
    (A.tensor B).put (X.tensor V) (Y.tensor V) (s+t) ≤
      A.put X Y s * rk V + (rk Y - rk X) * B.put ⊥ V t := by
  rw [put, put, put, hx.rd_tensor hv, hy.rd_tensor hv, rd_bot, Sb.rk_bot,
    Sb.rk_tensor, Sb.rk_tensor]
  linarith only [cc_tensor hx hy h hv s t]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
