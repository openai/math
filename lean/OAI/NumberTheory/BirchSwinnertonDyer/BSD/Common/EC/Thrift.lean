module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Basket
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Earn.Bullion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Yields


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed Interpolation Filter Topology

variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {I : Finset (EC ℚ)}

namespace Basket
variable (b : Basket E B S I) {n : ℕ} {p : Primes}

lemma uniform (hp : p ∉ b.U.away) (hn : 2 ≤ n) :
    (b.t b.base).ticket n p = 0 :=
  (b.t b.base).ticket_zero hp (b.stamp p hp) hn

/-- The volumes use finite products. -/
theorem well (hn : 2 ≤ n) (i : I) : (b.t i).Well n := by
  have hr : (b.t b.base).Well n := by
    refine ⟨hn,?_⟩
    change ∀ᶠ p in cofinite, (b.t b.base).index n p = 0
    filter_upwards [b.U.free, eventually_val (b.base.val.premium S n)] with p hp hv
    rw [← sub_eq_zero.mp (b.uniform hp hn),hv]
  exact hr.transfer (b.t i)

/-- The actual bounded-denominator claim, on the common
progression through n. The step can then be multiplied
by the step of any progression starting there. -/
theorem denominator (hn : 2 ≤ n) :
    ∃ d N : ℕ, 0 < d ∧ 0 < N ∧
      ∀ m i, ∃ z : ℤ, N * ((b.t i).pay (n+d*m) / (b.t b.base).pay (n+d*m)) = z := by
  let t i k := (b.t i).ticket k - (b.t b.base).ticket k
  obtain ⟨d,r⟩ := Earn.steps b.t hn
  have large p (hp : p ∉ b.U.away) i k (le : n ≤ k) : 0 ≤ t i k p := by
    dsimp only [t, Pi.sub_apply]
    rw [b.uniform hp (hn.trans le), sub_zero]
    exact (b.t i).nonneg hp (hn.trans le)
  have frozen m i p (hp : p ∈ b.U.away) : t i (n+d*m) p = t i n p := by
    dsimp only [t, Pi.sub_apply]
    rw [(r _).2 m p hp, (r _).2 m p hp]
  obtain ⟨N,hN,e⟩ := bound_progression t large frozen
  refine ⟨d,N,(r b.base).1,hN,fun m i => ?_⟩
  have hm : 2 ≤ n+d*m := by omega
  exact e m i _ ((b.well hm i).tags.div (b.well hm b.base).tags)

/-- On any positive progression in our sample range, take a
subprogression again starting at n. On a tail the real ratios
are one; thus also exact valuations. -/
lemma tail (hn : 2 ≤ n) (e : ℕ) (he : 0 < e) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ m in atTop, ∀ i,
      (b.t i).ticket (n + e*(d*m)) = (b.t b.base).ticket (n + e*(d*m)) := by
  obtain ⟨d,N,hd,hN,r⟩ := b.denominator hn
  refine ⟨d,hd,eventually_all.mpr (fun i => ?_)⟩
  let f k := (b.t i).pay k / (b.t b.base).pay k
  have hf : Tendsto f atTop (𝓝 1) := by
    have ht := (b.t i).tendsto_gap.div (b.t b.base).tendsto_gap one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact ((b.well hk i).exchange (b.well hk b.base)).symm
  simp_rw [← mul_assoc]
  have ht := hf.comp (BoundedDenom.progression_tendsto n (mul_pos he hd))
  have den m : ∃ z : ℤ, N * f (n + e*d*m) = z := by
    rw [mul_assoc,mul_left_comm]
    exact r _ _
  filter_upwards [denominator_tail ht hN den] with m hm
  have ge : 2 ≤ n + e*d*m := by omega
  have hi := (b.well ge i).tags
  have hb := (b.well ge b.base).tags
  exact (hi.eq_iff hb).mp ((div_eq_one_iff_eq hb.pos.ne').mp hm)

lemma ap (n d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, 2 ≤ n+d*m ∧ ∀ i, (b.t i).ticket (n+d*m) = (b.t b.base).ticket (n+d*m) := by
  obtain ⟨r,_,h⟩ := b.tail (show 2 ≤ n+d*2 by omega) d hd
  obtain ⟨k,hk⟩ := h.exists
  refine ⟨2+r*k,?_⟩
  rw [mul_add,← add_assoc]
  exact ⟨by omega,hk⟩

/-- Specialize to any weight with regular representatives.
In the nonvanishing case the valuations are equal, and both zero
off the exceptional set. -/
theorem compare {i j : I} {x y : ℝ}
    (hx : (b.t i).Quote p n x) (hy : (b.t j).Quote p n y) :
    x = y ∧ (p ∉ b.U.away → x ≠ 0 → x = 1) := by
  obtain ⟨d,hd,_,px⟩ := hx.pin y
  obtain ⟨e,he,_,py⟩ := hy.pin x
  obtain ⟨m,hm,w⟩ := b.ap n _ (mul_pos hd he)
  specialize px (e*m)
  specialize py (d*m)
  rw [← mul_assoc] at px
  rw [← mul_assoc,mul_comm e d] at py
  specialize px hm
  specialize py hm
  rw [w i] at px
  rw [w j] at py
  constructor
  · rcases px with a | ⟨zx,a⟩ <;> rcases py with c | ⟨zy,c⟩
    · exact a.symm.trans c
    · exact (c a).elim
    · exact (a c).elim
    · exact zx.trans zy.symm
  · intro hp ne
    rw [← px.resolve_right (fun z => ne z.1),b.uniform hp hm,rate_zero]

theorem tickets (hn : 2 ≤ n) (i j : I) (p : Primes) :
    (b.t i).ticket n p = (b.t j).ticket n p ∧
      (p ∉ b.U.away → (b.t i).ticket n p = 0) := by
  obtain ⟨e,z⟩ := b.compare ((b.t i).positive_quote p hn) ((b.t j).positive_quote p hn)
  exact ⟨rate_inj.mp e,fun hp =>
    rate_inj.mp ((z hp (rate_ne _)).trans (rate_zero p).symm)⟩

/-- Exact values follow. -/
theorem exact_value (hn : 2 ≤ n) (i j : I) :
    (b.t i).pay n = (b.t j).pay n ∧
    (b.t i).gap n = (b.t j).gap n := by
  have hi := b.well hn i
  have hj := b.well hn j
  have e := (hi.tags.eq_iff hj.tags).mpr (funext fun p => (b.tickets hn i j p).1)
  refine ⟨e,(div_eq_one_iff_eq ((b.t j).gap_pos hn).ne').mp ?_⟩
  rw [← hi.exchange hj,e,div_self hj.tags.pos.ne']

/-- Primitivity for all the curves now. -/
theorem generates (i : I) (hp : p ∉ b.U.away) : i.val.Generating p :=
  (b.t i).generate hp (fun _ hn => (b.tickets hn i b.base p).2 hp)

end Basket

theorem Mint.generates_large (h : E.Mint) (he : E.HasPeer) (B : Basin)
    (A : EC ℚ) (ha : A.HasPeer) : ∀ᶠ p in cofinite, A.Generating p :=
  h.twin B he ha (fun _ _ a b => b.U.free.mono (fun _ => b.generates ⟨A,a⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
