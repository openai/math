module
public import OAI.NumberTheory.BSD.C11.E.Harvest.Walk.Additivity
import OAI.NumberTheory.RankCircuits.Cash

/-! The first march (main steps) in the proof of the stopping lemma. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.E.Walk

open Filter Topology
open scoped Matrix

namespace Pack

variable (P : Pack)

def sqAv (i j : Fin 2) : ℝ := P.av (fun z => z.1 i j ^ 2)
def fourth (i j : Fin 2) : ℝ := P.av (fun z => z.1 i j ^ 4)

variable {P}

private lemma atom {x y : ℝ} (hy : |y| ≤ 1) :
    (x+y)^4 ≤ x^4 + 4*x^3*y + 8*(1+x^2)*y^2 := by
  -- 4xy ≤ 2 x²+2 y²
  cash only [sq_nonneg ((x-y)*y), mul_nonneg (show 0 ≤ 1-y^2 by cash) (sq_nonneg y), hy]

lemma Sweet.growth {b : ℝ} (h : P.Sweet b) (i j : Fin 2) (x : ℝ) :
    P.av (fun z => (x + z.1 i j)^4) ≤ x^4 + 8*(1+x^2)*b := by
  calc
    _ ≤ P.av (fun z => x^4 + 4*x^3*z.1 i j + 8*(1+x^2)*z.1 i j^2) :=
      P.mono fun z hz => atom (h.bound z hz i j)
    _ ≤ _ := by
      have hz : P.av (fun z => z.1 i j) = 0 :=
        P.centered_iff.mp h.center (gSide (entry i j))
      rw [av_add, av_add, av_const, av_mul, av_mul, hz, mul_zero, add_zero]
      gcongr
      exact h.sq i j

lemma App.growth {A B R : Pack} {ok b} (h : P.App ok A B R)
    (ha : A.Sweet b) (hb : B.Sweet b) (i j : Fin 2) :
    R.fourth i j ≤ P.fourth i j + 8*(1+P.sqAv i j)*b := by
  calc
    _ ≤ P.av (fun z => z.1 i j ^ 4 + 8*(1+z.1 i j ^ 2)*b) := by
      rw [fourth, h.law]
      refine P.mono fun z _ => ?_
      have hc : (if ok z then A else B).Sweet b := by split <;> assumption
      exact hc.growth i j (z.1 i j)
    _ = _ := by
      rw [av_add, av_mul', av_mul, av_add, av_const]
      rfl

end Pack

namespace Kit

variable (K : Kit)

/-- Main-step rule. Active on the inner cube. -/
def active (z : Mark) : Bool :=
  open Classical in decide (Cube (1 - K.η) z)

lemma active_iff (z : Mark) : K.active z ↔ Cube (1 - K.η) z := by
  classical
  rw [active, decide_eq_true_eq]

/-- A fourth moment bound per unit main time. -/
def growth (r H : ℝ) := 8 * (1 + 2*r*H) * H

lemma growth_pos {r H : ℝ} (hr : 0 < r) (hh : 0 < H) : 0 < growth r H := by
  unfold growth
  positivity

/-- Witness the attainability of expected active and passive step counts,
subject to time budget r. We don't need a stopping time: all cells of a
pack arise from the same actual number of steps in our application. -/
structure Log (r H : ℝ) where
  P : Pack
  a : ℝ
  b : ℝ
  nonneg : 0 ≤ b
  le : b ≤ a
  time : a * K.q ≤ r
  reach : K.Reach P
  center : P.Centered
  cube : P.ae (Cube 1)
  record {s} : Adds s → s P = a * s K.A + b * s K.B
  fourth (i j : Fin 2) : P.fourth i j ≤ growth r H * ((a+b)*K.q)

variable {K} {r H c : ℝ}

namespace Log

lemma init (hw : K.Works) (hr : 0 < r) : Nonempty (K.Log r H) := by
  obtain ⟨P,hre,hb⟩ := hw.seed
  exact ⟨{
    P
    a := 0
    b := 0
    nonneg := le_rfl
    le := le_rfl
    time := by simpa using hr.le
    reach := hre
    center := hb.center
    cube := by
      intro z hz i
      simp [hb.ae z hz, coef_zero]
    record := fun hs => by simp [hs.zero hb]
    fourth := by intro i j; simp [Pack.fourth, hb.av]
  }⟩

variable (L : K.Log r H)

lemma a_nonneg : 0 ≤ L.a := L.nonneg.trans L.le

lemma total (hq : 0 < K.q) : (L.a+L.b) * K.q ≤ 2*r := by
  cash only [hq, L.time, L.le]

lemma sq_le (hs : K.Speed r H c) (hh : 0 < H) (i j : Fin 2) :
    L.P.sqAv i j ≤ 2*r*H := by
  unfold Pack.sqAv
  rw [L.record (Adds.g_sq i j)]
  calc
    _ ≤ L.a * (H*K.q) + L.b * (H*K.q) :=
      add_le_add (mul_le_mul_of_nonneg_left (hs.a_sweet.sq i j) L.a_nonneg)
        (mul_le_mul_of_nonneg_left (hs.b_sweet.sq i j) L.nonneg)
    _ = (L.a+L.b) * K.q * H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (L.total hs.q_pos) hh.le

lemma active (hs : K.Speed r H c) (hr : 0 < r) :
    1/2 ≤ L.P.prob K.active := by
  have hp : L.P.pot ≤ 1/8 := by
    rw [L.record Adds.pot, K.B.pot_zero hs.b_zero, mul_zero, add_zero]
    cash only [mul_le_mul_of_nonneg_left hs.a_low L.a_nonneg, L.time, hr]
  have h : 1 - 4*L.P.pot ≤ L.P.prob K.active := by
    rw [Pack.pot, ← Pack.av_mul, ← L.P.av_const 1, ← Pack.av_sub]
    refine L.P.mono fun z _ => ?_
    split
    · cash only [show 0 ≤ ∑ i, coef z.2 i ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _]
    · rename_i hz
      rw [K.active_iff, Cube, not_forall] at hz
      obtain ⟨i,hi⟩ := hz
      have hle := Finset.single_le_sum (f := fun j => coef z.2 j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      cash only [hi, hs.η_le, hle]
  cash only [h,hp]

lemma next (hs : K.Speed r H c) (hw : K.Works) (hr : 0 < r) (hh : 0 < H)
    (ht : L.a*K.q ≤ r-K.q) :
    ∃ L' : K.Log r H, L.a + 1/2 ≤ L'.a := by
  obtain ⟨R,hR,ha⟩ := hw.main L.P K.active L.reach
  let p := L.P.prob K.active
  have hp : 1/2 ≤ p := L.active hs hr
  have hu : p ≤ 1 := Pack.prob_le_one ..
  refine ⟨{
    P := R
    a := L.a + p
    b := L.b + (1-p)
    nonneg := add_nonneg L.nonneg (sub_nonneg.mpr hu)
    le := add_le_add L.le (by cash only [hp])
    time := by cash only [hu, ht, hs.q_pos]
    reach := hR
    center := ha.center L.center hs.a_sweet.center hs.b_sweet.center
    cube := ?_
    record := fun hs' => by
      rw [hs'.inc ha hs.a_sweet.center hs.b_sweet.center, L.record hs']
      unfold p
      ring
    fourth := ?_
  }, add_le_add le_rfl hp⟩
  · refine ha.ae fun z hz y hy i => ?_
    rw [Prod.snd_add, coef_add]
    split at hy
    · rename_i hac
      cash only [(K.active_iff _).mp hac i, hs.a_cube _ hy i]
    · rw [hs.b_zero _ hy, coef_zero, add_zero]
      exact L.cube z hz i
  · intro i j
    apply (ha.growth hs.a_sweet hs.b_sweet i j).trans
    have hq := hs.q_pos
    calc
      _ ≤ growth r H * ((L.a+L.b)*K.q) + 8*(1+2*r*H)*(H*K.q) := by
        refine add_le_add (L.fourth i j) ?_
        gcongr
        exact L.sq_le hs hh i j
      _ = _ := by unfold growth; ring

end Log
end Kit

/-- Near supremum of a bounded statistic on a potentially large type. -/
lemma near_max {X : Type*} (hne : Nonempty X) (f : X → ℝ)
    (hb : ∃ b, ∀ x, f x ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ x, ∀ y, f y < f x + ε := by
  have hb' : BddAbove (Set.range f) := by
    obtain ⟨b,h⟩ := hb
    exact ⟨b, by rintro _ ⟨x,rfl⟩; exact h x⟩
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self (sSup (Set.range f)) he)
  exact ⟨x, fun y => (le_csSup hb' (Set.mem_range_self y)).trans_lt (sub_lt_iff_lt_add.mp hx)⟩

lemma Kit.Speed.long {K : Kit} {r H c : ℝ} (hs : K.Speed r H c)
    (hw : K.Works) (hr : 0 < r) (hh : 0 < H) :
    ∃ L : K.Log r H, r - K.q < L.a * K.q := by
  obtain ⟨L, hL⟩ := near_max (Kit.Log.init hw hr) (fun L : K.Log r H => L.a)
    ⟨r / K.q, fun M => (le_div_iff₀ hs.q_pos).mpr M.time⟩
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨L, lt_of_not_ge fun ht => ?_⟩
  obtain ⟨L', h'⟩ := L.next hs hw hr hh ht
  exact h'.not_gt (hL L')

end OAI.NumberTheory.BSD.C11.E.Walk
