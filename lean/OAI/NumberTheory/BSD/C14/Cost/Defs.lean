module

public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C14.Dual.Sat

/-!
# Lift cost at finite stage

Definition and elementary properties. For the slot of duration t > 0 at
a place v of weight one and neutral positive-rank bundle B, in dual notation.
Here we only need some of those hypotheses.

* `liftQuote`: unnormalized cost for local target
* `liftCost`: normalized cost for local target
* `liftPrice`: normalized cost for generic target
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14
open HeckeWeil.AR ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] (v : A.Place) (t : ℝ) (B : A.Bundle)

/-- Unnormalized lift cost for local target Y. -/
def liftQuote (Y : (v.RL t B).DCut) : ℝ :=
  ⨅ X : {U // B.DGood U}, (dist (v.dspec t B X.1) Y + 2 * B.fee X.1)

def liftCost (Y : (v.RL t B).DCut) : ℝ := liftQuote v t B Y / (t * B.rank)

/-- Lift cost of a generic target. -/
def liftPrice (X : B.DCut) : ℝ := liftCost v t B (v.dspec t B X)

/-! ### Unnormalized -/

private theorem inf_subtype_le {ι : Type*} {p : ι → Prop} (f : ι → ℝ)
    {i : ι} (hp : p i) (c : ℝ) (hc : ∀ j, c ≤ f j) :
    (⨅ j : {j // p j}, f j.1) ≤ f i := by
  refine ciInf_le (f := fun j : {j // p j} => f j.1) ?_ ⟨i,hp⟩
  exact ⟨c, by rintro _ ⟨j,rfl⟩; exact hc _⟩

theorem liftQuote_le (Y : (v.RL t B).DCut) {X : B.DCut} (hx : B.DGood X) :
    liftQuote v t B Y ≤ dist (v.dspec t B X) Y + 2 * B.fee X := by
  obtain ⟨m,hm⟩ := B.fee_bdd
  exact inf_subtype_le (fun U => dist (v.dspec t B U) Y + 2 * B.fee U) hx (2 * m)
    (fun U => (mul_le_mul_of_nonneg_left (hm U) (by norm_num : (0:ℝ) ≤ 2)).trans
      (le_add_of_nonneg_left dist_nonneg))

theorem le_liftQuote {Y : (v.RL t B).DCut} {c : ℝ}
    (h : ∀ X, B.DGood X → c ≤ dist (v.dspec t B X) Y + 2 * B.fee X) :
    c ≤ liftQuote v t B Y := by
  have : Nonempty {U // B.DGood U} := ⟨⟨⊥,B.dgood_bot⟩⟩
  exact le_ciInf fun X => h _ X.2

theorem liftQuote_lt {Y : (v.RL t B).DCut} {c : ℝ} (h : liftQuote v t B Y < c) :
    ∃ X, B.DGood X ∧ dist (v.dspec t B X) Y + 2 * B.fee X < c := by
  by_contra! hn
  exact h.not_ge (le_liftQuote v t B hn)

theorem liftQuote_nonneg (hn : B.Neutral) (Y : (v.RL t B).DCut) :
    0 ≤ liftQuote v t B Y :=
  le_liftQuote _ _ _ fun _ h => add_nonneg dist_nonneg
    (mul_nonneg (by norm_num) (hn.fee_nonneg h))

theorem liftQuote_sub_le (Y Z : (v.RL t B).DCut) :
    liftQuote v t B Y - liftQuote v t B Z ≤ dist Y Z := by
  rw [sub_le_comm]
  apply le_liftQuote
  intro X hx
  have d := dist_triangle (v.dspec t B X) Z Y
  rw [dist_comm Z Y] at d
  linarith only [liftQuote_le v t B Y hx, d]

theorem liftQuote_lip (Y Z : (v.RL t B).DCut) :
    |liftQuote v t B Y - liftQuote v t B Z| ≤ dist Y Z :=
  abs_sub_le_iff.mpr ⟨liftQuote_sub_le .., (liftQuote_sub_le ..).trans_eq (dist_comm ..)⟩

theorem liftQuote_le_len (Y : (v.RL t B).DCut) :
    liftQuote v t B Y ≤ len Y := by
  have h : dist ⊥ Y = len Y := by
    change d1 ⊤ (OrderDual.ofDual Y) = _
    simp [d1, gap, DCut.len_def]
  simpa [h] using liftQuote_le v t B Y B.dgood_bot

/-! ### Normalized -/
variable {t B}

theorem mul_liftCost (ht : 0 < t) (hb : 0 < B.rank) (Y : (v.RL t B).DCut) :
    (t * B.rank) * liftCost v t B Y = liftQuote v t B Y :=
  mul_div_cancel₀ _ (mul_pos ht hb).ne'

theorem mul_liftCost_le (ht : 0 < t) (hb : 0 < B.rank) (Y : (v.RL t B).DCut)
    {X : B.DCut} (hx : B.DGood X) :
    (t * B.rank) * liftCost v t B Y ≤ dist (v.dspec t B X) Y + 2 * B.fee X := by
  rw [mul_liftCost v ht hb]
  exact liftQuote_le _ _ _ _ hx

theorem liftCost_le (ht : 0 ≤ t) (Y : (v.RL t B).DCut) {X : B.DCut} (hx : B.DGood X) :
    liftCost v t B Y ≤ (dist (v.dspec t B X) Y + 2 * B.fee X) / (t * B.rank) :=
  div_le_div_of_nonneg_right (liftQuote_le v t B Y hx) (mul_nonneg ht B.rank_nonneg)

theorem liftCost_lt (ht : 0 < t) (hb : 0 < B.rank) {Y : (v.RL t B).DCut} {c : ℝ}
    (h : liftCost v t B Y < c) :
    ∃ X, B.DGood X ∧ dist (v.dspec t B X) Y + 2 * B.fee X < c * (t * B.rank) :=
  liftQuote_lt _ _ _ ((div_lt_iff₀ (mul_pos ht hb)).mp h)

theorem liftCost_nonneg (ht : 0 ≤ t) (hn : B.Neutral) (Y : (v.RL t B).DCut) :
    0 ≤ liftCost v t B Y :=
  div_nonneg (liftQuote_nonneg _ _ _ hn Y) (mul_nonneg ht B.rank_nonneg)

theorem liftCost_lip (ht : 0 ≤ t) (Y Z : (v.RL t B).DCut) :
    |liftCost v t B Y - liftCost v t B Z| ≤ dist Y Z / (t * B.rank) := by
  rw [liftCost, liftCost, ← sub_div, abs_div,
    abs_of_nonneg (mul_nonneg ht B.rank_nonneg)]
  exact div_le_div_of_nonneg_right (liftQuote_lip ..) (mul_nonneg ht B.rank_nonneg)

/-! ### Generic targets -/

theorem liftPrice_nonneg (ht : 0 ≤ t) (hn : B.Neutral) (X : B.DCut) :
    0 ≤ liftPrice v t B X :=
  liftCost_nonneg v ht hn _

theorem liftPrice_lip (ht : 0 < t) (X Y : B.DCut) :
    |liftPrice v t B X - liftPrice v t B Y| ≤ dist X Y / B.rank := by
  refine (liftCost_lip v ht.le _ _).trans ?_
  have h := v.dist_dspec_le t B X Y
  rw [max_eq_left ht.le] at h
  exact (div_le_div_of_nonneg_right h (mul_nonneg ht.le B.rank_nonneg)).trans_eq
    (mul_div_mul_left _ _ ht.ne')

theorem liftPrice_le_len (ht : 0 < t) (X : B.DCut) :
    liftPrice v t B X ≤ len X / B.rank := by
  rw [liftPrice, liftCost]
  have h := liftQuote_le_len v t B (v.dspec t B X)
  rw [v.len_dspec, max_eq_left ht.le] at h
  exact (div_le_div_of_nonneg_right h (mul_nonneg ht.le B.rank_nonneg)).trans_eq
    (mul_div_mul_left _ _ ht.ne')

theorem liftPrice_le (ht : 0 ≤ t) {X : B.DCut} (hx : B.DGood X) :
    liftPrice v t B X ≤ 2 * B.fee X / (t * B.rank) := by
  simpa [liftPrice] using liftCost_le v ht (v.dspec t B X) hx

theorem liftPrice_dclear (ht : 0 ≤ t) {X : B.DCut} (hx : B.DClear X) :
    liftPrice v t B X = 0 := by
  refine le_antisymm ?_ (liftPrice_nonneg v ht hx.neutral _)
  simpa [hx.fee_eq_zero] using liftPrice_le v ht hx.dgood

end OAI.NumberTheory.BSD.C14
