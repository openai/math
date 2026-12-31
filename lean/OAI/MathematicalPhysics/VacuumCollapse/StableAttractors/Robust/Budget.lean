module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Para
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI

/-!
# Budget bounds for a wave system

Packages parameters for elementary energy estimates.
Uniformize bounds which are stable under increasing a parameter,
using a sequence of ordinary or polynomial parameters. Thus
we also give criteria for these budgets based on ordinary or
polynomial control.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Sat.Tactic

open Wave Wave.Energy
open scoped Accelerate

variable {ι : Type} [Fintype ι]

/-- System hypotheses including bounds in terms of parameter `M`. -/
structure Budget (a : LinearEq ι) (S : Set (X 4)) (M : ℝ) : Prop where
  one : 1 ≤ M
  cts : ContinuousOn a S
  reg : Regular a.wp S
  cost : Energy.Cost a.wp S M
  all : ∀ x ∈ S, ‖a x‖ ≤ M
  low : ∀ x ∈ S, 5 * Fintype.card ι * ‖(a x).low‖ ≤ M

namespace Budget
variable {M : ℝ} {S : Set (X 4)}
variable {a : LinearEq ι} (h : Budget a S M)
include h

theorem mono {T : Set (X 4)} (ht : T ⊆ S) : Budget a T M :=
  ⟨h.one, h.cts.mono ht, h.reg.mono ht, h.cost.mono ht,
    fun x hx => h.all x (ht hx), fun x hx => h.low x (ht hx)⟩

theorem error (u : X 4 → ι → ℝ) {x} (hx : x ∈ S) :
    ‖Energy.error a.wp u (pd 0 u) x‖ ≤ M * ‖first u x‖ + ‖residual a u x‖ := by
  apply (error_le_linear (A := a) le_rfl le_rfl).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (h.low x hx) (norm_nonneg _)) le_rfl

end Budget

variable {K : Scale}

/-! ## Finding budgets

Uniformize bounds in a parameter with countable cofinal sequence
(here ordinary and polynomial). This also serves to obtain costs
from current tests (see Costs).

For `Budget` we consider principal coefficient values stably good
and their first derivatives and the remaining coefficients ordinary
or polynomial. Then there are corresponding ordinary or polynomial
budgets (`ordinary_budget`, `moderate_budget`).
-/

private theorem uniform_M {α : Type} {D : ℋ (Set α)} {P : ℋ (α → ℝ → Prop)}
    (b : ℕ → ℋ ℝ) (hb : ∀ i j : ℕ, i ≤ j → Ev (b i ≤ b j))
    (hm : Ev (∀ x m n, m ≤ n → P x m → P x n))
    (h : ∀ x : ℋ α, Ev (x ∈ D) → ∃ i, Ev (P x (b i))) :
    ∃ i, Ev (∀ x ∈ D, P x (b i)) := by
  refine (Sat.uniform (P := fun x : ℋ α => Ev (x ∈ D)) (Q := fun i x => Ev (P x (b i)))
    (by sati) (by intro; sati) ?_ h).imp fun i hi =>
      Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr (hi x)
  intro x i j hij hi
  evt [hb i j hij, hm, hi] with hij hm hi
  exact hm _ _ _ hij hi

theorem ordinary_M {α : Type} {D : ℋ (Set α)} {P : ℋ (α → ℝ → Prop)}
    (hm : Ev (∀ x m n, m ≤ n → P x m → P x n))
    (h : ∀ x : ℋ α, Ev (x ∈ D) → ∃ M : ℝ, Ev (P x M)) :
    ∃ M : ℝ, 1 ≤ M ∧ Ev (∀ x ∈ D, P x M) := by
  refine (uniform_M (D := D) (P := P) (fun i => max 1 (i : ℝ)) ?_ hm ?_).elim
    fun i hi => ⟨_, le_max_left .., hi⟩
  · exact fun i j hij => Ev.all (max_le_max le_rfl (Nat.cast_le.mpr hij))
  intro x hx
  obtain ⟨M, hx⟩ := h x hx
  obtain ⟨i, hi⟩ := exists_nat_ge M
  use i
  evt [hm, hx]
  exact hm _ _ _ (hi.trans (le_max_right ..)) hx

theorem moderate_M {α : Type} {D : ℋ (Set α)} {P : ℋ (α → ℝ → Prop)}
    (hm : Ev (∀ x m n, m ≤ n → P x m → P x n))
    (h : ∀ x : ℋ α, Ev (x ∈ D) → ∃ M : ℋ ℝ, K.Modt M ∧ Ev (P x M)) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (1 ≤ M ∧ ∀ x ∈ D, P x M) := by
  refine (uniform_M (D := D) (P := P) (fun i => K.val^(i : ℝ)) ?_ hm ?_).elim
    fun i hi => ⟨_, (K.pow_mag (i : ℝ)).bd.modt, Ev.and_iff.mpr
      ⟨Ev.all (Real.one_le_rpow K.one_lt.le (Nat.cast_nonneg i)), hi⟩⟩
  · exact fun i j hij => Ev.all (Real.rpow_le_rpow_of_exponent_le K.one_lt.le (Nat.cast_le.mpr hij))
  intro x hx
  obtain ⟨M, ⟨a, ha⟩, hx⟩ := h x hx
  obtain ⟨i, hi⟩ := exists_nat_gt a
  use i
  evt [hm, hx, ha _ hi] with hm hx hi
  exact hm _ _ _ ((le_abs_self _).trans hi) hx

section
open scoped Dominance
variable {S : ℋ (Set (X 4))}

theorem quad_uniform {p : ℋ (X 4 → WP)}
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S) → ∃ q, Cv (p x) q ∧ q.Good) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (∀ x ∈ S, ∀ ξ, ‖ξ‖^2 ≤ C * (p x).quad ξ) := by
  let P : ℋ (X 4 → ℝ → Prop) := fun x m =>
    1 ≤ m ∧ ∀ ξ, ‖ξ‖^2 ≤ m * (p x).quad ξ
  have hm : Ev (∀ x m n, m ≤ n → P x m → P x n) := by
    evt []
    intro x m n hmn h
    refine ⟨h.1.trans hmn, fun ξ => (h.2 ξ).trans
      (mul_le_mul_of_nonneg_right hmn ?_)⟩
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.2 ξ)) (zero_lt_one.trans_le h.1)
  have h' (x : ℋ (X 4)) (hx : Ev (x ∈ S)) : ∃ C : ℝ, Ev (P x C) := by
    obtain ⟨q, hc, hq⟩ := h x hx
    obtain ⟨u, hu, huq, M, hM, hm⟩ := exists_quad_bound_open
      (isCompact_singleton (x := q)) (by rintro _ rfl; exact hq.2)
    have he : Ev (p x ∈ u) := hc (hu.mem_nhds (huq rfl))
    exact ⟨M, he.mono fun hp => ⟨hM, hm _ hp⟩⟩
  obtain ⟨C, hC, hc⟩ := ordinary_M (P := P) hm h'
  exact ⟨C, hC, hc.mono fun he x hx => (he x hx).2⟩

private def bill (a : LinearEq ι) (C : ℝ) (x) :=
  max C (max ‖first a.wp x‖ (max ‖a x‖ (5 * Fintype.card ι * ‖a x‖)))

private theorem budget_of {S : Set (X 4)} {a : LinearEq ι} {C M : ℝ}
    (ha : ContinuousOn a S) (hr : Regular a.wp S)
    (hq : ∀ x ∈ S, ∀ ξ, ‖ξ‖^2 ≤ C * (a.wp x).quad ξ)
    (hM : 1 ≤ M) (hb : ∀ x ∈ S, bill a C x ≤ M) : Budget a S M := by
  simp only [bill, max_le_iff] at hb
  refine ⟨hM, ha, hr, ⟨?_, ?_, ?_⟩, fun x hx => (hb x hx).2.2.1, ?_⟩
  · exact fun x hx => (norm_le_pi_norm _ none).trans (hb x hx).2.1
  · intro x hx i
    rw [← jet_pd]
    exact (norm_le_pi_norm _ _).trans (hb x hx).2.1
  · exact fun x hx ξ => (hq x hx ξ).trans (mul_le_mul_of_nonneg_right (hb x hx).1
      ((hr.good x hx).quad_nonneg ξ))
  · intro x hx
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)).trans (hb x hx).2.2.2

variable {a : ℋ (LinearEq ι)}
  (ha : Ev (ContinuousOn a S))
  (hr : Ev (Regular a.wp S))
  (hg : ∀ x : ℋ (X 4), Ev (x ∈ S) → ∃ q, Cv (a.wp x) q ∧ q.Good)
include ha hr hg

theorem ordinary_budget
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S) → ordinary.Dom (a x) 1 ∧ ordinary.Dom (first a.wp x) 1) :
    ∃ M : ℝ, Ev (Budget a S M) := by
  obtain ⟨C, hc, hq⟩ := quad_uniform hg
  obtain ⟨M, hM, hm⟩ := ordinary_M (D := S) (P := fun x m => bill a C x ≤ m)
    (Ev.all fun _ _ _ he hx => hx.trans he) fun x hx => by
      have hd : ordinary.Dom (bill a C x) 1 := by
        unfold bill
        dominance only [hc, h x hx]
      obtain ⟨d, hd⟩ := hd
      simp only [abs_one, mul_one] at hd
      exact ⟨_, hd.mono fun hd => (le_abs_self _).trans hd⟩
  use M
  evt [ha, hr, hq, hm]
  exact budget_of ha hr hq hM hm

theorem moderate_budget
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S) → K.Modt (a x) ∧ K.Modt (first a.wp x)) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (Budget a S M) := by
  obtain ⟨C, hc, hq⟩ := quad_uniform hg
  obtain ⟨M, hM, hm⟩ := moderate_M (K := K) (D := S) (P := fun x m => bill a C x ≤ m)
    (Ev.all fun _ _ _ he hx => hx.trans he) fun x hx =>
      ⟨_, by unfold bill; dominance only [hc, h x hx], Ev.all le_rfl⟩
  refine ⟨_, hM, ?_⟩
  evt [ha, hr, hq, hm]
  exact budget_of ha hr hq hm.1 hm.2

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
