module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.HighAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Cyl
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.QuotientCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Rescaled capacity
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac


variable {G : Type}

/-- Filter of high query points. -/
def high (G : Type) : Filter (TimeGroup G) := comap scale atTop

lemma high_scale : Tendsto scale (high G) atTop := tendsto_comap

instance [Nonempty G] : (high G).NeBot := by
  let f (x : ℝ) : TimeGroup G := (Multiplicative.ofAdd x, Classical.ofNonempty)
  have h : Tendsto f atTop (high G) := tendsto_comap_iff.mpr Real.tendsto_exp_atTop
  exact h.neBot

variable {R : Arith}

section
variable [Coherent R] (z : TimeGroup G) (A : R.Bundle)

lemma cap_nn (X : A.Cut) (w : ℝ) : 0 ≤ cap z A X w :=
  div_nonneg (A.degree.capacity_nonneg X _) (scale_pos _).le

lemma cap_mono {X Y : A.Cut} (h : X ≤ Y) (w : ℝ) :
    cap z A X w ≤ cap z A Y w :=
  div_le_div_of_nonneg_right (A.degree.capacity_mono h _) (scale_pos _).le

lemma cap_monotone (X : A.Cut) : Monotone (cap z A X) :=
  fun _ _ h => div_le_div_of_nonneg_right (A.degree.capacity_monotone X
    (mul_le_mul_of_nonneg_left h (scale_pos _).le)) (scale_pos _).le

lemma cap_supermod (w : ℝ) (X Y : A.Cut) :
    cap z A X w + cap z A Y w ≤ cap z A (X ⊔ Y) w + cap z A (X ⊓ Y) w := by
  unfold cap; simp only [← add_div]
  exact div_le_div_of_nonneg_right (A.degree.capacity_supermod _ X Y) (scale_pos _).le

lemma abs_cap_sub (X : A.Cut) (v w : ℝ) :
    |cap z A X v - cap z A X w| ≤ |v-w| * A.rank := by
  have hr : rk X ≤ A.rank := (rk_mono le_top).trans_eq (Sb.rk_top _)
  unfold cap
  rw [← sub_div, abs_div, abs_of_pos (scale_pos z), div_le_iff₀ (scale_pos z)]
  refine (A.degree.abs_capacity_sub_le ..).trans ?_
  rw [← mul_sub, abs_mul, abs_of_pos (scale_pos z), mul_assoc,
    mul_comm _ (scale z)]
  gcongr
  exact (scale_pos _).le

@[simp] lemma cap_bot (w : ℝ) : cap z A ⊥ w = 0 := by simp [cap]

lemma le_cap {X : A.Cut} {d : ℝ} (h : ↑d ≤ A.d X) (w : ℝ) :
    d / scale z + w * rk X ≤ cap z A X w := by
  unfold cap
  rw [le_div_iff₀ (scale_pos _), add_mul, div_mul_cancel₀ _ (scale_pos _).ne',
    mul_comm _ (scale z), ← mul_assoc]
  exact A.degree.le_capacity _ le_rfl h

variable {A}

lemma cap_le (h : A.Neutral) (X : A.Cut) (w : ℝ) :
    cap z A X w ≤ max w 0 * rk X := by
  have h0 : A.degree.capacity X 0 ≤ 0 := by
    refine A.degree.capacity_le fun Y _ => ?_
    simpa [Degree.reward] using h.nonpos Y
  refine (cap_monotone z A X (le_max_left w 0)).trans ?_
  unfold cap
  rw [div_le_iff₀' (scale_pos _), ← mul_assoc]
  simpa using sub_le_iff_le_add.mp (A.degree.capacity_sub_le X
    (mul_nonneg (scale_pos z).le (le_max_right w 0))) |>.trans
      (add_le_add le_rfl h0)

lemma cap_zero (h : A.Neutral) (X : A.Cut) {w : ℝ} (hw : w ≤ 0) :
    cap z A X w = 0 :=
  le_antisymm ((cap_le z h X w).trans (by rw [max_eq_right hw, zero_mul])) (cap_nn ..)

lemma cap_top (h : A.Neutral) (w : ℝ) :
    cap z A ⊤ w = max w 0 * A.rank := by
  rw [show A.rank = rk (⊤ : A.Cut) from (Sb.rk_top A.gen).symm]
  rcases le_total w 0 with hw|hw
  · rw [cap_zero _ h _ hw, max_eq_right hw, zero_mul]
  refine le_antisymm (cap_le z h _ w) ?_
  simpa [max_eq_left hw] using le_cap z A (d := 0) (X := ⊤) (by simp [h.deg]) w

lemma tendsto_cap (h : A.Neutral) {X : A.Cut} (hx : A.Rational X) (w : ℝ) :
    Tendsto (fun z => cap z A X w) (high G) (𝓝 (max w 0 * rk X)) := by
  rcases le_total w 0 with hw|hw
  · simpa only [cap_zero _ h X hw, max_eq_right hw, zero_mul] using tendsto_const_nhds
      (x := (0 : ℝ)) (f := high G)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun z => le_cap z A hx.d_eq_subbundle.ge w) (fun z => cap_le z h X w)
  simpa [max_eq_left hw] using
    ((tendsto_const_nhds (x := hx.subbundle.deg)).div_atTop (high_scale (G := G))).add_const
      (w * rk X)

end

section
variable [Compatible R] (z : TimeGroup G)
  {A B C : R.Bundle} {i : Mor A.gen B.gen} {p : Mor B.gen C.gen}
  (h : Bundle.SES A B C i p)

include h

lemma cap_exact (w : ℝ) (X : B.Cut) :
    cap z B X w ≤ cap z B (X ⊓ p.ker) w + cap z C (p.push X) w := by
  unfold cap; rw [← add_div]
  exact div_le_div_of_nonneg_right (VTape.capacity_exact h ..) (scale_pos _).le

lemma cap_cross_le {u v : ℝ} (hu : u ≤ v) {X : B.Cut} (hd : X ⊓ p.ker = ⊥)
    (Y : C.Cut) :
    cap z B X v + cap z C Y u ≤
      cap z B (X ⊓ p.pull Y) u + cap z C (p.push X ⊔ Y) v := by
  unfold cap; rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (VTape.capacity_cross h
    (mul_le_mul_of_nonneg_left hu (scale_pos _).le) hd Y) (scale_pos _).le

lemma cap_cross (w : ℝ) (X : B.Cut) (Y : C.Cut) :
    cap z B X w + cap z C Y w ≤
      cap z B (X ⊓ p.pull Y) w + cap z C (p.push X ⊔ Y) w := by
  unfold cap; rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (scale_pos _).le
  rw [← le_sub_iff_add_le]
  refine B.degree.capacity_le_of_forall fun x hx d hd => ?_
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  refine C.degree.capacity_le_of_forall fun y hy f hf => ?_
  rw [le_sub_iff_add_le', ← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, EReal.coe_add]
  refine le_trans (b := B.degree.reward (scale z * w) x + C.degree.reward _ y)
    (add_le_add (add_le_add hd le_rfl) (add_le_add hf le_rfl)) ?_
  rw [EReal.coe_add]
  exact (VTape.reward_cross h _ x y).trans <| add_le_add
    (B.degree.reward_le_capacity _ (inf_le_inf hx (p.pull_mono hy)))
    (C.degree.reward_le_capacity _ (sup_le_sup (p.push_mono hx) hy))

end

section
variable {T U : Room R}

lemma d_cyl_iso_le (e : T.Iso U) (X : T.space.Cut) :
    T.space.d X ≤ U.space.d (cyl e.emb X) := by
  rw [cyl_iso]
  exact (e.cohGen_integral _).d_le_d_push (IsoA.hom_monic _) X

lemma d_cyl_iso (e : T.Iso U) (X : T.space.Cut) :
    U.space.d (cyl e.emb X) = T.space.d X := by
  refine le_antisymm ((d_cyl_iso_le e.symm _).trans ?_) (d_cyl_iso_le e X)
  rw [cyl_symm_cyl]

variable [Compatible R]

lemma cap_cyl_iso (z : TimeGroup G) (e : T.Iso U) (X : T.space.Cut) (w : ℝ) :
    cap z U.space (cyl e.emb X) w = cap z T.space X w := by
  unfold cap; rw [cyl_iso]
  congr 1
  exact Bundle.capacity_push (IsoA.hom_monic _) (fun x =>
    by rw [← cyl_iso, d_cyl_iso]) _ _

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
