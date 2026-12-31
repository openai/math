module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Extract
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Comparison

/-!
# Change at a single edge

Lift chamber comparison via the two-seat formula.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}

open Ctx

variable {T U V : Room R} {I : Type} [LinearOrder I] [Fintype I]

section
omit [Ambient R] [Fintype I]

/-- Widths bump (δ,2δ) at tail and head. -/
def bump (e : Link I) (δ : ℝ) (i : I) : ℝ :=
  if i = e.1.1 then δ else if i = e.1.2 then δ + δ else 0

@[simp] lemma bump_zero (e : Link I) : bump e 0 = 0 := by
  funext i; simp [bump]

lemma tendsto_bump (e : Link I) :
    Tendsto (bump e) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (bump e) := by
    apply continuous_pi; intro i
    unfold bump
    split
    · exact continuous_id
    split
    · exact continuous_id.add continuous_id
    · exact continuous_const
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

lemma mirror_change {i j : I} (hij : i < j)
    {P Q : Link I → LProfile G} (h : ∀ d, d ≠ ⟨(i,j),hij⟩ → P d = Q d)
    (m n : I) (hp : m = i → n ≠ j) (hq : m = j → n ≠ i) :
    mirror P m n = mirror Q m n := by
  unfold mirror
  split
  · rw [h]; simpa using hp
  split
  · rw [h]; simpa using (fun hi hj => hq hj hi : n = i → m ≠ j)
  rfl

end

def offCost (P : Link I → LProfile G) (i j : I) :=
  ∑ m ∈ Finset.univ.erase j, (mirror P i m).moment

omit [Ambient R] in
lemma actual_pair (k : I → ℝ) (Q : Link I → LProfile G) (i j : I) :
    actual k Q i = k i + offCost Q i j + (mirror Q i j).moment := by
  rw [add_assoc]
  exact congrArg (k i + ·) (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm

variable [T2Space G] [SecondCountableTopology G] [KernelAPI]

namespace Venue

variable (B : Venue s T I) (hn : T.Neutral)
include hn

lemma via_pair (M : Source s) (k : I → ℝ) (P : Link I → LProfile G) (e : Link I) :
    ∃ U : Room R, U.Neutral ∧ ∃ C : Chamber s U, ∃ a b c : ℝ, 0 ≤ c ∧
      ∀ δ Q, (∀ d, d ≠ e → P d = Q d) →
        B.volume (fun _ => M) (k + bump e δ) Q =
          C.eff M (a + δ) (b + (δ + δ)) (Q e) / c := by
  rcases e with ⟨⟨i,j⟩, hij : i < j⟩
  let e : Link I := ⟨(i,j),hij⟩
  let x i := M.seat (actual k P i)
  obtain ⟨U,hu,C,h⟩ := B.two_seats P hn x hij
  refine ⟨U,hu,C,k i + offCost P i j,k j + offCost P j i,
    ∏ _ ∈ Finset.univ.erase i, M.k.mult, Finset.prod_nonneg (fun _ _ => M.mu_pos.le), ?_⟩
  intro δ Q hQ
  let y l := M.seat (actual (k + bump e δ) Q l)
  have away l (hi : l ≠ i) (hj : l ≠ j) : x l = y l := by
    have hv : mirror P l = mirror Q l :=
      funext fun n => mirror_change hij hQ l n (fun h => (hi h).elim) (fun h => (hj h).elim)
    simp [x, y, actual, VTape.cost, bump, hv, e, hi, hj]
  have yi : y i = M.seat (k i + offCost P i j + δ + (Q e).moment) := by
    have ha : offCost P i j = offCost Q i j :=
      Finset.sum_congr rfl fun n hn =>
        congrArg LProfile.moment (mirror_change hij hQ i n
          (fun _ => (Finset.mem_erase.mp hn).1) (fun h => (hij.ne h).elim))
    apply congrArg M.seat
    rw [actual_pair _ _ i j, ha]
    simp [mirror, e, bump, hij, add_right_comm]
  have yj : y j = M.seat (k j + offCost P j i + (δ + δ) + (Q e).mass) := by
    have ha : offCost P j i = offCost Q j i :=
      Finset.sum_congr rfl fun n hn =>
        congrArg LProfile.moment (mirror_change hij hQ j n
          (fun h => (hij.ne' h).elim) (fun _ => (Finset.mem_erase.mp hn).1))
    apply congrArg M.seat
    rw [actual_pair _ _ j i, ha]
    simp [mirror, e, bump, hij.not_gt, hij, hij.ne', add_right_comm]
  change B.rank y Q = _
  rw [h y away Q hQ, prod_single i y, div_mul_eq_div_div, yi, yj]
  rfl

lemma change {M : Source s} (hc : Comparison M)
    {P Q : Link I → LProfile G} (e : Link I) (h : ∀ d, d ≠ e → P d = Q d)
    {err δ : ℝ} (hp : Pays M (Q e) (P e) err) (hδ : 0 < δ)
    (k : I → ℝ) :
    (1 - err / δ / δ) * B.volume (fun _ => M) k P ≤
      B.volume (fun _ => M) (k + bump e δ) Q := by
  obtain ⟨_,hu,C,a,b,_,hc',hV⟩ := B.via_pair hn M k P e
  have hold := hV 0 P (by simp)
  simp only [bump_zero, add_zero] at hold
  rw [hV δ Q h, hold, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc hu C hp hδ a b) hc'

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
