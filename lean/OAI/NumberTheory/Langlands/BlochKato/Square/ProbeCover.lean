module

public import OAI.NumberTheory.Langlands.BlochKato.Square.GridCount
public import Mathlib.Order.Filter.Cofinite

/-!
# Greedy matched probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open ArithmeticIntersections.Packet

open Filter

variable {S : RankPP Mat ℝ}
variable {ι : Type*} [Infinite ι]

/-- Every N distinct probes span. -/
def ProbeCover (N : ℕ) (a : Cut S) (f : ι → Cut S) : Prop :=
  ∀ s : Finset ι, s.card = N → s.sup f = a

namespace ProbeCover

variable {N : ℕ} {a : Cut S} {f : ι → Cut S}

theorem joins (h : ProbeCover N a f) {lo : Cut S} {good : Cut S → Prop}
    (hle : lo ≤ a) (hf : ∀ᶠ i in cofinite, Joins lo good (f i)) :
    Joins lo good a := by
  have inf := frequently_cofinite_iff_infinite.mp hf.frequently
  obtain ⟨s,hs,hn⟩ := inf.exists_subset_card_eq N
  have m := Joins.finset s f (good := good) (lo := lo) (fun i hi => hs hi)
  rwa [h s hn, sup_of_le_right hle] at m

omit [Infinite ι] in
theorem rate (h : ProbeCover N a f) (hN : 0 < N) (t : Cut S) :
    ∀ᶠ i in cofinite, a.gap t / N ≤ (f i).gap t := by
  classical
  have bound (s : Finset ι) : (s.sup f).gap t ≤ ∑ i ∈ s, (f i).gap t := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      refine le_trans ?_ (add_le_add le_rfl ih)
      simpa using Cut.gap_sup (f i) t (s.sup f) t
  by_contra m
  have inf := frequently_cofinite_iff_infinite.mp (not_eventually.mp m)
  obtain ⟨s,hs,hn⟩ := inf.exists_subset_card_eq N
  refine lt_irrefl _ (((bound s).trans_lt (Finset.sum_lt_sum_of_nonempty
    (Finset.card_pos.mp (hn.symm ▸ hN))
    (g := fun _ => a.gap t / N) (fun _ hi => lt_of_not_ge (hs hi)))).trans_le ?_)
  rw [Finset.sum_const,hn,nsmul_eq_mul,h s hn, mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]

end ProbeCover

structure ProbeNet (ι : Type*) (N : ℕ) (lo hi : Cut S) where
  row : ι → Cut S
  point : ι → ι → Cut S
  cover : ProbeCover N hi row
  parts : ∀ i, ProbeCover N (row i) (point i)
  le_hi : lo ≤ hi
  le_row (i) : lo ≤ row i
  le_point (i j) : lo ≤ point i j

namespace ProbeNet

variable {N M : ℕ} {lo hi A B : Cut S}
variable (P : ProbeNet ι N lo hi) (Q : ProbeNet ι M A B)

/-- Can restrict both rounds to cofinitely many probes. -/
theorem joins {good}
    (h : ∀ᶠ i in cofinite, ∀ᶠ j in cofinite, good (P.point i j)) :
    Joins lo good hi :=
  P.cover.joins P.le_hi (h.mono fun i hi =>
    (P.parts i).joins (P.le_row i) (hi.mono fun j => Joins.single (P.le_point i j)))

omit [Infinite ι] in
/-- All but finitely many give an average contribution simultaneously on
any finitely many queries. -/
theorem rate (hN : 0 < N) {κ : Type*} [Finite κ] (t : κ → Cut S) :
    ∀ᶠ i in cofinite, ∀ᶠ j in cofinite,
      ∀ k, hi.gap (t k) / (N : ℝ) ^ 2 ≤ (P.point i j).gap (t k) := by
  filter_upwards [eventually_all.mpr (fun k => P.cover.rate hN (t k))] with i hi
  filter_upwards [eventually_all.mpr (fun k => (P.parts i).rate hN (t k))] with j hj
  intro k
  rw [pow_two, div_mul_eq_div_div]
  exact le_trans (div_le_div_of_nonneg_right (hi k) (Nat.cast_nonneg _)) (hj k)

/-- Match two nets: the first is still spanned by probes with the second
giving at least average simultaneously on the given queries. -/
theorem matched (hM : 0 < M) {κ : Type*} [Finite κ] (t : κ → Cut S)
    {good : Cut S → Prop} (h : ∀ i j,
      (∀ k, B.gap (t k) / (M : ℝ) ^ 2 ≤ (Q.point i j).gap (t k)) →
      good (P.point i j)) :
    Joins lo good hi :=
  P.joins ((Q.rate hM t).mono fun i k => k.mono (h i))

end ProbeNet

end OAI.NumberTheory.Langlands.BlochKato.Square
