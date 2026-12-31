module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.PathTicket
public import OAI.ArithmeticGeometry.Langlands.LAND.Profile
import OAI.Analysis.Langlands.Growth.Tactic

/-! # Dyadic pressures -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor
open scoped RealInnerProductSpace

namespace Drum

variable {S F I D C A : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Fintype I] [DecidableEq I] [Fintype D] [Fintype C] [Fintype A] [Nonempty A]
    {a : S} {g : Price S F}

abbrev Tape (k : ℕ) := Fin k → Bool

def root (j : ℕ) : ℝ := √(2 ^ j)

lemma root_pos (j : ℕ) : 0 < root j := by unfold root; positivity

lemma root_sq (j : ℕ) : root j ^ 2 = 2 ^ j := Real.sq_sqrt (by positivity)

lemma root_add (i j : ℕ) : root (i+j) = root i * root j := by
  rw [root,pow_add,Real.sqrt_mul (by positivity)]
  rfl

lemma root_tend : Tendsto root atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

lemma lg_tape (k : ℕ) : lg (Tape k) ≤ k := by
  rw [lg_fun, Fintype.card_fin]
  exact mul_le_of_le_one_right (by positivity) (by
    simp [lg,Nat.card_eq_fintype_card]
    exact (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ)<2)).trans (by norm_num))

def pressure (a : S) (g : Price S F) (y : I → S) (j : ℕ) (σ : Equiv.Perm I) (t : ℝ) : ℝ :=
  cost a g (slots (Tape (2^j)) y) (roll _ σ) (root j * t) / root j

variable [ScoreAPI] [VolXAPI] (geo : Geo a g)
    {y : I → S} (hy : ∀ i, ⟪a,y i⟫ = 0)
include geo hy

lemma pressure_nn (j : ℕ) (σ : Equiv.Perm I) (t : ℝ) : 0 ≤ pressure a g y j σ t :=
  div_nonneg (route_ticket geo hy _ _ _).1 (root_pos _).le

lemma cost_tail (A : Type) [Fintype A] [Nonempty A] (σ : Equiv.Perm I)
    {N d t : ℝ} (hn : 0 < N) (hN : lg A ≤ N^2)
    (hd : 0 < d) (hw : 8 * travel y σ ≤ d)
    (hr : 8*radius y ≤ N*d) (ht : 0 ≤ t) :
    cost a g (slots A y) (roll A σ) (N*t) ≤ N * roof d t := by
  refine ((route_ticket geo hy A σ _).2 (N*d/4) (by positivity) (by linarith)).trans ?_
  let x := (travel y σ ^ 2 / (N*d/4) * lg A - N*t)/(2*(N*d/4))
  have ineq : x ≤ Real.log 2 + -t/d := by
    have nn : 0 ≤ travel y σ := Real.sqrt_nonneg _
    calc
      x ≤ 1/2 + -(N*t)/(2*(N*d/4)) := by
        rw [show x = travel y σ ^ 2 / (N*d/4) * lg A / (2*(N*d/4)) +
          -(N*t)/(2*(N*d/4)) by unfold x; ring]
        exact add_le_add_left (by growth [hn,hN,hd,hw,nn,lg_nonneg A]) _
      _ = 1/2 - 2*(t/d) := by field_simp; ring
      _ ≤ _ := by
        rw [neg_div]
        linarith [div_nonneg ht hd.le, Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ineq) (by positivity)).trans ?_
  rw [Real.exp_add, Real.exp_log (by norm_num), roof]
  exact le_of_eq (by ring)

lemma pressure_tail (σ : Equiv.Perm I) {d : ℝ}
    (hd : 0 < d) (hw : 8 * travel y σ ≤ d) :
    ∀ᶠ j in atTop, ∀ t : ℝ, 0 ≤ t → pressure a g y j σ t ≤ roof d t := by
  filter_upwards [(root_tend.atTop_mul_const hd).eventually
    (eventually_ge_atTop (8*radius y))] with j hj t ht
  exact (div_le_iff₀' (root_pos j)).mpr (cost_tail geo hy _ σ (root_pos j)
    ((lg_tape _).trans (by rw [root_sq]; norm_cast)) hd hw hj ht)

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
