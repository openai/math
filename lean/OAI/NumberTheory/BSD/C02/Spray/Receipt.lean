module
public import OAI.NumberTheory.BSD.C02.Spray.Prize
public import OAI.NumberTheory.BSD.C02.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
Bookkeeping for price receipts: shifting from row-normalized price to
total price by the log of the row weight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

namespace SprayRoom

open Cost Filter Topology

universe u
variable {I : Type u} {U : Ultrafilter I} {A B : Row I}
variable {x y : WithBot (Cost U)}

lemma st_zero : stB (0 : WithBot (Cost U)) = 0 := by
  rw [← WithBot.coe_zero,stB_coe,Cost.st_zero]

lemma st_add (h : stB x ≠ ⊤ ∨ stB y ≠ ⊥) (h' : stB x ≠ ⊥ ∨ stB y ≠ ⊤) :
    stB (x+y) = stB x + stB y := by
  cases x
  · simp
  cases y
  · simp
  simp only [← WithBot.coe_add, stB_coe] at *
  exact Cost.st_add h h'

lemma st_real (x : WithBot (Cost U)) (a : ℝ) :
    stB (U := U) (x + ↑(real U a)) = stB x + a := by
  rw [st_add (.inr (by simp)) (.inr (by simp))]; simp

lemma cost_le_eps (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ↑(real U ε)) : x ≤ y := by
  cases x
  · exact bot_le
  cases y
  · simpa using h 1 one_pos
  simp only [← WithBot.coe_add, WithBot.coe_le_coe] at *
  exact Cost.le_of_forall_pos h

lemma cost_le_limit {J : Type*} {f : J → ℝ} {l : Filter J} [l.NeBot] {a : ℝ}
    (hl : Tendsto f l (𝓝 a))
    (h : ∀ᶠ j in l, x ≤ y + ↑(real U (f j))) :
    x ≤ y + ↑(real U a) := by
  apply cost_le_eps
  intro ε hε
  obtain ⟨j,hj,b⟩ := (h.and (hl.eventually (ge_mem_nhds (lt_add_of_pos_right a hε)))).exists
  rw [add_assoc, ← WithBot.coe_add, ← map_add]
  exact hj.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (real_le_real.mpr b)))

lemma subtract_mul (U : Ultrafilter I) (j : ℝ) (A B : Row I) :
    Row.subtract U j (A*B) = Row.subtract U j A + Row.subtract U j B := by
  unfold Row.subtract
  rw [← map_add]
  refine congrArg _ (funext fun i => ?_)
  change j * Real.log (Row.card (A*B) i) = _
  rw [Row.card_mul,Real.log_mul (A.card_ne i) (B.card_ne i),mul_add]
  rfl

lemma subtract_add (U : Ultrafilter I) (j k : ℝ) (A : Row I) :
    Row.subtract U (j+k) A = Row.subtract U j A + Row.subtract U k A := by
  unfold Row.subtract
  rw [← map_add]
  exact congrArg _ (funext fun _ => add_mul ..)

/-- Price supplement for total row weight. -/
def tip (U : Ultrafilter I) (j : ℝ) (A : Row I) : Cost U :=
  real U (j * Real.log (Row.wt U A))

lemma tip_eq (j : ℝ) (h : Row.Match U A B) (t : Cost U) :
    t - Row.subtract U j A + tip U j A = t - Row.subtract U j B + tip U j B := by
  have e : Row.subtract U j A - Row.subtract U j B = tip U j A - tip U j B := by
    unfold Row.subtract tip
    rw [← map_sub,← map_sub,mk_eq_real]
    have l := (h.tendsto.log (div_ne_zero (Row.wt_ne _ _) (Row.wt_ne _ _))).const_mul j
    simp only [Real.log_div (Row.card_ne _ _) (Row.card_ne _ _),
      Real.log_div (Row.wt_ne _ _) (Row.wt_ne _ _), mul_sub] at l
    exact l
  rw [sub_eq_iff_eq_add.mp e]
  abel

def swell (j : ℝ) (x : WithBot (Cost U)) : ENNReal :=
  ((stB x) / (j : EReal)).exp

lemma swell_mono {j : ℝ} (hj : 0 < j) : Monotone (swell (U := U) j) :=
  fun _ _ h => EReal.exp_monotone
    (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hj.le) (stB_mono h))

lemma swell_tip {j : ℝ} (hj : 0 < j) (A : Row I) (x : WithBot (Cost U)) :
    swell (U := U) j (x + ↑(tip U j A)) =
      ENNReal.ofReal (Row.wt U A) * swell j x := by
  rw [swell,tip,st_real,add_comm,
    EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr hj.le),
    ← EReal.coe_div,mul_div_cancel_left₀ _ hj.ne',EReal.exp_add,EReal.exp_coe,
    Real.exp_log (Row.wt_pos ..)]
  rfl

/-- Passing strict upper bounds at one separation to all sufficiently large
separations. Use the unshortened (low) price to compare. -/
theorem strict_regular {low hi : ℝ → EReal}
    (h : ∀ j, 0 < j → low j ≤ hi j)
    (ha : ∀ j k, 0 < j → j ≤ k → low k ≤ low j)
    (b : ℝ) (hb : ∀ k, 0 < k → hi k ≤ low k + (b/k : ℝ))
    {j : ℝ} (hj : 0 < j) {c : ℝ} (hc : hi j < c) :
    ∀ᶠ k in atTop, hi k < c := by
  obtain ⟨d,hd,hd'⟩ := EReal.exists_between_coe_real hc
  have pos := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hd')
  have zero : Tendsto (fun k => b/k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop j, zero.eventually (gt_mem_nhds pos)] with k hk hk'
  calc
    _ ≤ _ := hb k (hj.trans_le hk)
    _ ≤ ↑(d + (b/k : ℝ)) := by
      rw [EReal.coe_add]
      exact add_le_add ((ha j k hj hk).trans ((h j hj).trans hd.le)) le_rfl
    _ < ↑c := EReal.coe_lt_coe_iff.mpr (lt_sub_iff_add_lt'.mp hk')

end SprayRoom
end OAI.NumberTheory.BSD.C02
