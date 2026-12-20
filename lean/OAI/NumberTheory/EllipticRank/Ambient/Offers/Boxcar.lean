module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.NilSale
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Clearance
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Repertoire

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable {z : Playhouse} {c : Quote} {a : z.high.Cart}
open NumberField

lemma cart_kind (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).clear ∨ (z.high.Dyad c.s ∧ (z.cart c a).AllClear) := by
  have step (A : z.Col) (b : z.high.Buys c A) :
      A = 0 ∨ (z.high.Dyad c.s ∧ c.x + z.high.htB A ≤ c.y) := by
    rcases b with e | ⟨B,rfl,d,_,l⟩
    · exact .inl e
    · exact .inr ⟨d,by linarith [z.high.booking_ht B, show 0 < (Ej 0)⁻¹ by trop]⟩
  by_cases h : ∀ i, a i = 0
  · left; pstd with h
    exact funext fun j => h _
  right
  obtain ⟨i,h⟩ := not_forall.mp h
  obtain ⟨dyad,l⟩ := (step _ (ha i)).resolve_left h
  refine ⟨dyad,?_⟩
  have xy : c.x ≤ c.y := (le_add_of_nonneg_right (z.high.htB_nonneg _)).trans l
  have ok (i) := (ha i).ok
  have fit i : c.x + z.high.htB (a i) ≤ c.y := by
    rcases step _ (ha i) with e|d
    · rwa [e,z.high.htB_zero,add_zero]
    · exact d.2
  have pn := z.np
  have y := (hc.wide rfl).2.1.1
  std_named [P := z.p, π := z.ticketNo] with pn y ok fit
  have short x : P.raw x ≤ P.n * x := by
    unfold Scenery.raw
    gcongr
    apply sub_le_self; unfold Scenery.fold; positivity
  refine ⟨⟨one_ne_zero,fun j σ => ?_⟩,mul_nonneg (Nat.cast_nonneg _) y,
    fun j σ => ?_,?_⟩
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl,one_smul]
    exact ok _ σ
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl,one_smul]
    change P.raw c.x + rowHt (a (π j) σ) ≤ _
    have f := fit (π j)
    rw [← le_sub_iff_add_le', div_le_iff₀' pn] at f
    refine (add_le_add (short _) ((le_ciSup
      (Set.finite_range (fun i => rowHt (a (π j) i))).bddAbove σ).trans f)).trans_eq ?_
    change P.n * c.x + P.n * (c.y - c.x) = P.n * c.y
    ring
  · rw [show ((1:𝓞 P.K):P.K) = 1 from rfl, house_one, add_zero]
    exact short _

lemma blur {p : HPrime} {m : ℕˢ} (hp : z.high.Has p) (mb : m ≤ z.high.booking)
    {A : z.Col} (b : z.high.Buys c A) :
    ★(∀ σ, Rect.Blurred (A σ) (p.val ^ m)) := by
  have dv : ★[d := z.high.bookingNum](p.val ^ m ∣ d) := by
    pstd with hp mb
    exact (pow_dvd_pow _ mb).trans (Finset.dvd_prod_of_mem (fun p => p.val ^ _) hp)
  rcases b with rfl | ⟨B,rfl,_,ok,_⟩
  · pstd; exact fun _ => Rect.blurred_zero _
  · std_named [P := z.p, d := z.high.bookingNum] with ok dv
    classical
    intro σ
    convert Rect.blurred_multiple (ok σ) dv using 1
    change ((d : P.K) • (1 : Matrix P.L P.L P.K)) * B σ = _
    rw [smul_mul_assoc,one_mul]

lemma cart_coupon (hc : z.high.Client c) (ha : z.high.Filled c a)
    {p : HPrime} (hp : z.high.Has p) {r : ℝˢ} (cp : z.coupon c.s p r) :
    (z.cart c a).Saves p r := by
  obtain ⟨m,g,mb,l⟩ := cp
  have f := l.trans (mul_le_mul_of_nonneg_left (hc.wide rfl).2.2 z.np.le)
  have b i := blur hp mb (ha i)
  pstd with g f b
  exact ⟨m,g,f,fun _ => b _⟩

lemma cart_cash : (z.cart c a).cash = z.high.cashBound c := by
  rw [Advert.cash,cart_y,cart_s,z.coeff_eq]
  rfl

theorem cart_stock [z.OffBook] [PrismAPI] (sale : z.NilSale)
    (hc : z.high.Client c) (ha : z.high.Filled c a) :
    (z.cart c a).Stock (z.cart c a).earn (z.high.cashBound c) := by
  rw [← cart_cash (a := a)]
  have y := (hc.wide rfl).2.2
  have fit := z.cart_fit hc ha
  rcases cart_kind hc ha with clear | ⟨d,ok⟩
  · refine Advert.direct fit clear ?_
    rw [cart_y]; exact z.high.gaps_floorWide.1.le.trans y
  · obtain ⟨save,cp,due⟩ := sale _ hc.live d
    refine Advert.clearance fit ?_ ?_ ok
      (d := hsumOn z.primes (fun p => save p)) ?_ ?_
    · rw [cart_s,cart_y]; exact hc.live.lt.le.trans y
    · rw [cart_s]; exact d
    · have b p hp := cart_coupon hc ha hp (cp p hp)
      pstd with b
      exact ⟨save,b,rfl⟩
    · rwa [cart_s]

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
