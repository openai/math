module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Moving
public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Pack.Balance
public import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Caps and quiet grids for moving-threshold lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger

open scoped NNReal
variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Capped

lemma iff (D : Degree L) : Capped D ↔ D.hn.Bounded := by
  have e (t) : D.hn.InRange (-t) t ↔ ∀ x, D x ≤ ↑(t*rk x) ∧
      D x ≤ ↑(D.total + t * (rk (⊤:L) - rk x)) := by
    rw [Score.InRange, D.constant_le_hn_iff, D.hn_le_constant_iff, forall_and, and_comm]
    simp
  constructor
  · rintro ⟨t,h⟩; exact ((e t).mpr h).bounded
  · intro h; obtain ⟨t,_,ht⟩ := h.exists_inRange; exact ⟨t,(e t).mp ht⟩

omit [CutOK L] in
lemma add {D E : Degree L} (h : Capped D) (k : Capped E) : Capped (D+E) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  refine ⟨a+b, fun x => ?_⟩
  rw [Degree.add_apply, Degree.total_add, add_mul, add_mul, add_add_add_comm D.total,
    EReal.coe_add, EReal.coe_add]
  exact ⟨add_le_add (h x).1 (k x).1, add_le_add (h x).2 (k x).2⟩

lemma smul {D : Degree L} (h : Capped D) (a : ℝ≥0) : Capped (a • D) := by
  rw [iff,D.hn_smul]
  exact ((iff D).mp h).scale _

lemma score (x : Score2 L) (h : x.Bounded) : Capped x.degree := by
  rw [iff,Score.hn_degree x.l2.l1]
  exact h

end Capped

lemma interval {D : Degree L} {a b t δ} (le : a ≤ b)
    (h : Moving.Quiet D δ t a b) :
    (D.slice' le).hn.InRange (t-δ) t := by
  rw [D.slice'_eq le h.left h.right, Score.InRange, Degree.constant_le_hn_iff_isOpt_top,
    Degree.hn_le_constant_iff_isOpt_bot, Degree.isOpt_iff_forall_le,
    Degree.isOpt_iff_forall_le]
  constructor <;> intro x <;> rw [Degree.net_slice, Degree.net_slice, sub_eq_add_neg,
    sub_eq_add_neg]
  · exact add_le_add (h.dn _ x.upper) le_rfl
  · exact add_le_add (h.up _ x.lower) le_rfl

open MeasureTheory _root_.Filter in
lemma diam_sq (x : Score2 L) {δ t} (hx : x.InRange (t-δ) t) :
    dist x (.constant t) ^ 2 ≤ rk (⊤:L) * δ^2 := by
  rw [Score2.dist_eq]
  change x.d2 (Score.constant t) ^ 2 ≤ _
  rw [x.realizes.d2 (x.grid.realizes_constant t), Real.sq_sqrt
    (integral_nonneg fun _ => sq_nonneg _)]
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (integrable_const (δ^2)) ?_)
  · simp
  · rw [← Score.ae_mem_iff, x.realizes.law] at hx
    filter_upwards [ae_of_ae_map x.realizes.meas.aemeasurable hx] with r hr
    rw [sq_le_sq, abs_le]
    constructor <;> linarith [hr.1,hr.2,le_abs_self δ]

lemma win (D : Degree L) (t) : Moving.Winner (D.net t) (D.hn.ge t) := by
  constructor
  · rw [D.net_hn_ge]; exact EReal.coe_ne_bot _
  · exact D.net_ne_top _ _
  · intro x; rw [D.net_hn_ge]; exact D.net_le_profit ..
  · intro x hx
    rw [D.net_hn_ge] at hx
    exact Degree.IsOpt.le_hn_ge ((D.net_le_profit ..).antisymm hx)

namespace Pack
variable [NormedAddCommGroup H] (P : Pack L H)
variable [Degree.EnergyAPI.{0}]

lemma quiet {ρ y} {δ : ℝ} (hd : 0 < δ) {n} (C : FlagChain L n) {s} (hs : Antitone s)
    (h : ∀ i, Moving.Quiet (P.A ρ y) δ (s i) (C.lo i) (C.hi i)) :
    P.Near ρ y C s (δ * √(rk (⊤:L))) := by
  have j (i) := interval (C.le i) (h i)
  refine ⟨by positivity, hs, ?_, ?_⟩
  · apply ((P.A ρ y).ef.grid_finite C).mp
    rw [Degree.gridEnergy, ENNReal.sum_lt_top]
    intro i _
    exact (Degree.sliceEnergy_lt_top _ _).mpr ⟨(h i).left,(h i).right,(j i).l2⟩
  · rw [mul_pow, Real.sq_sqrt (rk_nonneg _), mul_comm, ← C.sum_mass,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact diam_sq _ (by rw [Degree.hn2_eq _ (j i).l2]; exact j i)


variable [Degree.GridAPI.{0}] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma ready (hx : P.x.Bounded) (ρ) (y : Score2 L) (hy : y.Bounded) :
    Stair.Ready P.d (P.z ρ y) := by
  have s := P.slope ρ y
  obtain ⟨_,b⟩ := P.bound _ s.nonneg
  refine ⟨?_,b.integrable s, fun h => b.eq_window s h⟩
  rw [z,Degree.hn2_eq _ (P.Al2 _ _), ← Capped.iff]
  exact ((((P.valid.h_cap.smul _).add (P.valid.v_cap.smul _)).add
    (Capped.score _ hx)).add (Capped.score (y.scale ρ) (hy.scale _))).smul _

