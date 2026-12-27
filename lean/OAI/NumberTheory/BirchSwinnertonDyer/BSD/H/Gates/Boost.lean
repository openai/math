module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Shop

@[expose] public section
noncomputable section

/-!
# Large wires by digit recursion

Abstract digit capability. Suppose a linear operation is realizable on
small wires with polynomial-in-1/budget width. Then it is realizable on
arbitrary width B with the *same kind* of polynomial width overhead,
i.e. width at most B times such polynomial. Recurse from leading digit
down, taking a small fixed fraction of remaining budget for each digit,
so that the increase in polynomial factor is more than compensated by
the decrease in place value.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

variable {W : Type} [CommRing W] [Shop W]

class Digits (W : Type) [CommRing W] [Shop W] : Prop where
  digit : ∀ {x : W} {B}, Small x B → base W < B →
    ∃ (n : ℕ) (y z : W), n ≤ B ∧ x = (n:W)*y + z ∧ Small y (base W) ∧ Small z (B/2)

/-- At budget 1/N, wire of width Z realizing a predicate. -/
def Offers (N Z : ℝ) (P : Test W → W → Prop) :=
  tickets.Buys (1/N) (fun u => ∃ z, Small z Z ∧ ∀ t ∈ u, P t z)

lemma Offers.mono {N Z U} {P : Test W → W → Prop}
    (h : Offers N Z P) (e : Z ≤ U) : Offers N U P :=
  Ticket.Buys.map h (by rintro _ ⟨z,f,c⟩; exact ⟨z,f.mono e,c⟩)

namespace Boost
open Filter Topology

structure Rates (c : ℕ) where
  r : ℝ
  m : ℝ
  hr : 1 ≤ r
  hm : 1 ≤ m
  cap : r^c ≤ 3/2
  price : 1/r + 1/m ≤ 1

lemma rates (c : ℕ) : Nonempty (Rates c) := by
  have cont : ContinuousWithinAt (fun r : ℝ => r^c) (Set.Ioi 1) 1 := by fun_prop
  have ev : ∀ᶠ r in 𝓝[>] (1:ℝ), r^c < 3/2 :=
    cont.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨r,cap,hr⟩ := (ev.and (eventually_mem_nhdsWithin)).exists
  change 1 < r at hr
  have pos : 0 < 1/r := one_div_pos.mpr (zero_lt_one.trans hr)
  have p : 0 < 1 - 1/r := sub_pos.mpr (by simpa using one_div_lt_one_div_of_lt zero_lt_one hr)
  exact ⟨⟨r,1/(1 - 1/r),hr.le, (le_div_iff₀ p).mpr (by linarith),
    cap.le, by rw [one_div_one_div]; linarith⟩⟩

variable {c : ℕ}

def Rates.A (q : Rates c) := 4*q.m^c

lemma Rates.ge (q : Rates c) : 1 ≤ q.A := by
  unfold A; linarith [one_le_pow₀ (n := c) q.hm]

lemma Rates.fee (q : Rates c) {N} (h : 0 ≤ N) :
    1 / (q.r*N) ≤ 1/N - 1 / (q.m*N) := by
  rw [le_sub_iff_add_le, ← div_div, ← div_div]
  rw [← add_div]
  gcongr
  exact q.price

lemma Rates.width (q : Rates c) {F a B N} (hf : 0 ≤ F) (ha : a ≤ B) (hb : 0 ≤ B)
    (hn : 0 ≤ N) :
    a*(F*(q.m*N)^c) + q.A * (B/2*F) * (q.r*N)^c ≤ q.A * (B*F) * N^c := by
  have hA := q.ge
  have hm := q.hm
  calc
    _ ≤ B*(F*(q.m*N)^c) + q.A * (B/2*F) * ((3/2)*N^c) := by
      conv_lhs => rhs; rw [mul_pow]
      gcongr
      exact q.cap
    _ = _ := by rw [mul_pow]; unfold A; ring

def Closed (P : W → Test W → W → Prop) :=
  ∀ (n : ℕ) {t x y z w}, P x t z → P y t w →
    P ((n:W)*x + y) t ((n:W)*z + w)

lemma scale_aux [Digits W] (q : Rates c) {N₀ F} (hN₀ : base W ≤ N₀) (hf : 0 ≤ F)
    (P : W → Test W → W → Prop) (cl : Closed P)
    (head : ∀ M, N₀ ≤ M → ∀ y, Small y (base W) → Offers M (F*M^c) (P y))
    {N} (hN : N₀ ≤ N) {B} (hB : 1 ≤ B) {x} (hx : Small x B) :
    Offers N (q.A*(B*F)*N^c) (P x) := by
  obtain ⟨i,hi⟩ := exists_nat_ge B
  induction i generalizing N B x with
  | zero => norm_num at hi; linarith
  | succ i ih =>
    have big := Shop.base_ge (W := W)
    have hn : 0 ≤ N := by linarith
    have hb : 0 ≤ B := zero_le_one.trans hB
    rcases le_or_gt B (base W) with l | g
    · refine (head N hN x (hx.mono l)).mono ?_
      rw [← mul_assoc]
      gcongr
      exact le_mul_of_one_le_left hf (one_le_mul_of_one_le_of_one_le q.ge hB)
    obtain ⟨n,y,z,ha,rfl,h1,h2⟩ := Digits.digit hx g
    have top := head _ (hN.trans (le_mul_of_one_le_left hn q.hm)) y h1
    have bot := ih (hN.trans (le_mul_of_one_le_left hn q.hr))
      (show 1 ≤ B/2 by linarith) h2 (by push_cast at hi; linarith)
    refine Ticket.Buys.bind top ?_
    rintro u ⟨w,f,d⟩
    refine (Ticket.Buys.le bot (q.fee hn)).map ?_
    rintro v ⟨w',f',d'⟩
    exact ⟨_, ((f.natCast_mul n).add f').mono (q.width hf ha hb hn),
      fun t ht => cl n (d t ht.1) (d' t ht.2)⟩

def pick (c) : Rates c := Classical.choice (rates c)

def extra (c) := (pow_unbounded_of_one_lt (pick c).A one_lt_two).choose
def bump (c) := c + extra c

lemma scale [Digits W] (c : ℕ) {N F} (hN : base W ≤ N) (hf : 0 ≤ F)
    (P : W → Test W → W → Prop) (cl : Closed P)
    (head : ∀ M, N ≤ M → ∀ y, Small y (base W) → Offers M (F*M^c) (P y))
    {B} (hB : 1 ≤ B) {x} (hx : Small x B) :
    Offers N ((B*F)*N^(bump c)) (P x) := by
  refine (scale_aux (pick c) hN hf P cl head le_rfl hB hx).mono ?_
  have two : 2 ≤ N :=
    le_trans (by norm_num) (Shop.base_ge.trans hN)
  rw [bump,add_comm c,pow_add,← mul_assoc (B*F),mul_comm (pick c).A]
  gcongr
  exact (pow_unbounded_of_one_lt (pick c).A one_lt_two).choose_spec.le.trans
    (pow_le_pow_left₀ (by norm_num) two _)

end Boost
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
