module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.PencilEval
public import OAI.NumberTheory.BSD.RADCOM.LogPrime

namespace OAI.NumberTheory.BSD.RADCOM.LitMult
open Filter

variable {E : Curve} {q : Nat.Primes} {v : Abs (some q)} {h : ℝ}

public lemma Key.AgainstAt.mini {ks : List (Key E)} {x : Key E}
    (hlen : h ≤ 0.0001 * logPrime q)
    (test : ∀ᶠ D in divFilter,
      ∀ (S : Type 1) [CommRing S] (u : SectionEval (HMat ℕ) E.world.Fn S),
        CoversAt v u → (q.val : S)^k 0.0001 D = 0 → All (Killed u D) ks → Eval u D x 0) :
    AgainstAt v h ks x := by
  apply of_eval
  filter_upwards [test, eventually_k_real (show (0 : ℚ) ≤ 0.0001 by norm_num)] with D ht hk
  refine ⟨_,?_,ht⟩
  rw [hk, mul_right_comm _ _ (Real.log _)]
  push_cast
  exact mul_le_mul_of_nonneg_right hlen (sq_nonneg _)

namespace Coord

variable {d : Coord} {i j z : ℕ} {a b : Option KB} {n : ℚ}

private lemma match_aux {S : Type*} [CommRing S] {A B x y : Bool → S}
    {u p s t : ℕ} (hp : p.Prime) (hu : u = 1 ∨ u = p) (hp' : (p : S)^s = 0)
    (ha : ∃ i, IsUnit (A i)) (hb : ∃ i, IsUnit (B i))
    (hab : (p : S) ∣ brkt A (B ^ u))
    (hx : brkt A x ^ t = 0) (hy : brkt B y ^ (u*t) = 0)
    {r} (hr : t + s + (t + s) ≤ r) :
    brkt x (y ^ u) ^ r = 0 := by
  have hab' : brkt A (B ^ u) ^ s = 0 := by
    obtain ⟨c,hc⟩ := hab
    rw [hc,mul_pow,hp',zero_mul]
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have hxy := brkt.chain (brkt.symm hx) hab' le_rfl i
  rw [mul_pow,(hi.pow _).mul_right_eq_zero] at hxy
  have hy' : brkt (B ^ u) (y ^ u) ^ (t+s) = 0 := by
    rcases hu with rfl | rfl
    · rw [one_mul] at hy
      rw [pow_one,pow_one]
      exact pow_eq_zero_of_le (Nat.le_add_right t s) hy
    · exact brkt.frobenius hp hp' hy le_rfl
  have h := brkt.chain hxy hy' hr j
  rw [Pi.pow_apply,mul_pow,((hj.pow _).pow _).mul_right_eq_zero] at h
  exact h

public lemma against_rect
    (hi : d.Sound E i) (hj : d.Sound E j) (hn : 1 ≤ n)
    {u : ℕ} (hu : u = 1 ∨ u = q.val)
    (hlen : h ≤ 0.0001 * logPrime q) (hm : Matches v u a b) :
    Key.AgainstAt v h
      [d.ellKey E i a (0.002 * n), d.ellKey E j b (0.002 * (u * n))]
      (d.brKey E i j u (0.01 * n)) := by
  have hn' := zero_le_one.trans hn
  apply Key.AgainstAt.mini hlen
  filter_upwards [eventually_k (r := 0.002*n) (by positivity),
    eventually_k (r := 0.002*(u*n)) (by positivity), eventually_k (r := 0.01*n) (by positivity),
    eventually_k (r := 0.0001) (by positivity)] with D h1 h2 h3 h4
  intro S _ w hc hp hz
  obtain ⟨x,hx⟩ := hc.pair hi
  obtain ⟨y,hy⟩ := hc.pair hj
  obtain ⟨A,hA⟩ := hc.column hm.low
  obtain ⟨B,hB⟩ := hc.column hm.high
  have hu' : k (0.002*(u*n)) D = u * k (0.002*n) D := by
    apply_fun (fun m : ℕ => (m : ℚ))
    · push_cast; rw [h1,h2]; ring
    · exact Nat.cast_injective
  refine (hx.eval_br hy u h3).eq_of (match_aux q.prop hu hp hA.unit hB.unit
    (hc.dvd hm.match_abs (hA.brkt_val hB u))
    (hx.brkt_zero_of_killed hA h1 hz.head)
    (hu' ▸ hy.brkt_zero_of_killed hB h2 hz.tail.head) ?_)
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  rw [h1,h3,h4,← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)

public lemma against_surrogate
    (hi : d.Sound E i) (hj : d.Sound E j) (hz : d.Sound E z) (hn : 0 ≤ n)
    (hlen : h ≤ 0.0001 * logPrime q) (b : Bool) :
    Key.AgainstAt v h
      [d.brKey E z i 1 (0.01 * n), d.brKey E z j q.val (0.01 * n)]
      (d.ellKey E z (basic b) (0.03 * n) * d.brKey E i j q.val (0.03 * n)) := by
  apply Key.AgainstAt.mini hlen
  filter_upwards [eventually_k (r := 0.01*n) (by positivity),
    eventually_k (r := 0.03*n) (by positivity)] with D h1 h2
  intro S _ w hc _ hk
  obtain ⟨x,hx⟩ := hc.pair hi
  obtain ⟨y,hy⟩ := hc.pair hj
  obtain ⟨a,ha⟩ := hc.pair hz
  refine ((ha.eval_pencil b h2).mul (hx.eval_br hy q.val h2)).eq_of ?_
  rw [← mul_pow]
  refine brkt.chain (brkt.symm (hk.head (ha.eval_br_one hx h1)))
    (hk.tail.head (ha.eval_br hy _ h1)) ?_ _
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  rw [h1,h2,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)

public lemma against_prime
    (hi : d.Sound E i) (hj : d.Sound E j) (hz : d.Sound E z) (hn : 1 ≤ n)
    (hlen : h ≤ 0.0001 * logPrime q) (s t : Bool) :
    Key.AgainstAt v h
      [d.brKey E i j q.val (0.03 * n), d.brKey E z i 1 (n / 100000),
        d.brKey E z j 1 (q.val * n / 100000)]
      (d.ellKey E i (basic s) (n/20) *
        (d.ellKey E j (basic t) (q.val * n/20) * d.brKey E z z q.val (n/20))) := by
  have hn' := zero_le_one.trans hn
  apply Key.AgainstAt.mini hlen
  filter_upwards [eventually_k (r := 0.03*n) (by positivity),
    eventually_k (r := n/100000) (by positivity),
    eventually_k (r := q.val*n/100000) (by positivity),
    eventually_k (r := n/20) (by positivity),
    eventually_k (r := q.val*n/20) (by positivity),
    eventually_k (r := 0.0001) (by positivity)] with D h1 h2 h3 h4 h5 h6
  intro S _ w hc hp hk
  obtain ⟨x,hx⟩ := hc.pair hi
  obtain ⟨y,hy⟩ := hc.pair hj
  obtain ⟨a,ha⟩ := hc.pair hz
  refine ((hx.eval_pencil s h4).mul
    ((hy.eval_pencil t h5).mul (ha.eval_br ha _ h4))).eq_of ?_
  have h5' : k (q.val*n/20) D = q.val * k (n/20) D := by
    apply (Nat.cast_injective (R := ℚ))
    push_cast; rw [h5,h4]; ring
  have h3' : k (q.val*n/100000) D = q.val * k (n/100000) D := by
    apply (Nat.cast_injective (R := ℚ))
    push_cast; rw [h3,h2]; ring
  rw [h5']
  refine brkt.primeTest q.prop hp (hk.head (hx.eval_br hy _ h1))
    (hk.tail.head (ha.eval_br_one hx h2))
    (h3' ▸ hk.tail.tail.head (ha.eval_br_one hy h3)) ?_ s t
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  rw [h1,h2,h6,h4,← add_mul, ← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)

public lemma against_exclude
    (hi : d.Sound E i) (hn : 10 ≤ n) (hu : UnitDen v a)
    (hx : v.abs (brkt (column a) (column a ^ q.val)) = 1)
    (hlen : h ≤ 0.0001 * logPrime q) (b : Bool) :
    Key.AgainstAt v h
      [d.ellKey E i a 2, d.brKey E i i q.val (n/20)]
      (d.ellKey E i (basic b) ((q.val + 1) * n)) := by
  have hn' : 0 ≤ n := by linarith only [hn]
  apply Key.AgainstAt.mini hlen
  filter_upwards [eventually_k (r := 2) (by positivity),
    eventually_k (r := n/20) (by positivity),
    eventually_k (r := (q.val + 1) * n) (by positivity)] with D h1 h2 h3
  intro S _ w hc _ hk
  obtain ⟨p,hp⟩ := hc.pair hi
  obtain ⟨A,hA⟩ := hc.column hu
  refine (hp.eval_pencil b h3).eq_of (brkt.exclude (hc.isUnit hx (hA.brkt_val hA _))
    (hp.brkt_zero_of_killed hA h1 hk.head) (hk.tail.head (hp.eval_br hp _ h2)) ?_ b)
  apply (Nat.cast_le (α := ℚ)).mp
  push_cast
  rw [h1,h2,h3,mul_assoc _ n, ← mul_assoc 2, ← add_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith only [hn]) (sq_nonneg _)) (by positivity)

end Coord
end OAI.NumberTheory.BSD.RADCOM.LitMult
