module

public import OAI.NumberTheory.Langlands.PiScoreSpace
public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreSpace
public import OAI.NumberTheory.Langlands.FlagSlice
public import OAI.NumberTheory.Langlands.ScoreCAT

public import OAI.NumberTheory.Langlands.FuelChainDefs

/-!
# Width stability through a grade
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open Combinatorics.Langlands

open scoped BigOperators


variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {k : ℕ} (G : FlagChain L k)

def gradeMono : RankMono L (∀ i, G.Cell i) where
  toFun x i := RankIcc.cut (G.le i) x
  monotone _ _ h i := RankIcc.cut_mono _ h
  map_top := funext fun i => RankIcc.val_injective (by
    simp [RankIcc.val_cut,sup_eq_left.mpr (G.le i)])
  map_bot := funext fun _ => RankIcc.val_injective (by simp [RankIcc.val_cut])
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply x := by rw [rk_pi,one_mul]; exact G.sum_rk_cut x

def gr (a : Score2 L) := (gradeMono G).mapScore2 a

theorem gr_coord (a : Score2 L) (i : Fin k) :
    (gr G a).coord i = a.slice2 (G.le i) := rfl

theorem gr_contract (a b : Score2 L) : dist (gr G a) (gr G b) ≤ dist a b := by
  simpa [gradeMono, gr] using (gradeMono G).dist_le a b

theorem gr_pair (a b : Score2 L) :
    pairing a b ≤ pairing (gr G a) (gr G b) := by
  rw [Score2.pairing_eq, Score2.pairing_eq]
  simpa [gradeMono] using! (gradeMono G).pair_le a.l2 b.l2

theorem gr_exact (a b : Score2 L) (h : G.Aligned a.toScore) :
    pairing a b = pairing (gr G a) (gr G b) := by
  rw [Score2.pairing_eq, Score2.pairing_eq,
    Score.pair_eq_sum (gr G a).l2 (gr G b).l2]
  exact G.pair_sum_slice _ _ h

def flat (v : Fin k → ℝ) : Score2 (∀ i, G.Cell i) :=
  .pi (fun i => .constant (v i))

theorem pair_flat (a : Score2 (∀ i, G.Cell i)) (v) :
    pairing a (flat G v) = ∑ i, (a.coord i).mean * v i := by
  rw [Score2.pairing_eq, Score.pair_eq_sum a.l2 (flat G v).l2]
  exact Finset.sum_congr rfl fun _ _ => Score.pair_constant ..

theorem dist_flat_zero (v) :
    dist (flat G v) 0 ^ 2 = G.normSq v := by
  rw [← pairing_self, pair_flat]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [flat,RankIcc.rk_eq,FlagChain.mass]
  ring

theorem gr_flag (a b c : Score2 L) (h : G.Aligned b.toScore) (v) :
    pairing a c - pairing b c ≤
      (pairing (gr G a) (flat G v) - pairing (gr G b) (flat G v)) +
      dist a b * dist (gr G c) (flat G v) := by
  rw [gr_exact _ _ _ h]
  apply (sub_le_sub (gr_pair G a c) le_rfl).trans
  have q := (abs_le.mp (pairing_quadrilateral (gr G a) (gr G b) (gr G c) (flat G v))).2
  linarith [(mul_le_mul_of_nonneg_right (gr_contract G a b)
    (dist_nonneg (x:=gr G c) (y:=flat G v)))]

theorem pair_flat_add (a : Score2 (∀ i, G.Cell i)) (v w) :
    pairing a (flat G (v+w)) = pairing a (flat G v) + pairing a (flat G w) := by
  simp [pair_flat,mul_add,Finset.sum_add_distrib]

theorem grade_pair (a b c d : Score2 L) (h : G.Aligned b.toScore) (v w) :
    pairing a c + pairing a d - (pairing b c + pairing b d) ≤
      dist a b * (dist (gr G c) (flat G v) + dist (gr G d) (flat G w)
        + dist (flat G (v+w)) 0) := by
  have e := (abs_le.mp (abs_pairing_sub_le (gr G a) (gr G b) (flat G (v+w)))).2.trans
    (mul_le_mul_of_nonneg_right (gr_contract G a b) dist_nonneg)
  rw [pair_flat_add,pair_flat_add] at e
  linarith only [e, gr_flag G a b c h v, gr_flag G a b d h w]

/-- Allow perturbations of c,d. -/
theorem grade_pair_pert (a b c d f g : Score2 L) (h : G.Aligned b.toScore)
    (v w) {B : ℝ}
    (hb : dist (gr G f) (flat G v) ^ 2 + dist (gr G g) (flat G w) ^ 2 +
      G.normSq (v+w) ≤ B) :
    pairing a c + pairing a d - (pairing b c + pairing b d) ≤
      dist a b * (√(3*B) + dist c f + dist d g) := by
  have aux (x y z : ℝ) (h : x^2+y^2+z^2 ≤ B) : x+y+z ≤ √(3*B) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [h,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  apply (grade_pair G a b c d h v w).trans (mul_le_mul_of_nonneg_left _ dist_nonneg)
  rw [← dist_flat_zero] at hb
  linarith only [dist_triangle (gr G c) (gr G f) (flat G v),
    dist_triangle (gr G d) (gr G g) (flat G w),
    gr_contract G c f, gr_contract G d g, aux _ _ _ hb]

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap
