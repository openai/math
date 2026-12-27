module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Schedule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Settlement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Quotes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pair

/-!
# The positive-weight inventory

With our fixed data (`t : Earn`), define a ticket (inventory
of valuations) at every n ≥ 2. We propagate and price!

* `t.ticket n p` is simply v(premium) − m where m is the p-adic
  index at S using these marks.
* By the invoice, independence of the marks implies expected
  dimension at a large prime. Thus harmonic comparison gives both
  fullness with independence everywhere and fee calculations.
* By fullness there are determinant representatives (windows)
  regular at n, using our chosen model and Kato section.
* By the invoice, any such representative specializes with valuation
  prescribed by `ticket`.
* Consequently at large p our tickets are nonnegative. For any p,
  we control p-adic specialization by freezing valuations on
  progressions.

No horizontal finiteness yet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed Interpolation Filter Topology

variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {U : Office S} {n : ℕ}
variable {p : Primes} {τ : Branch p} {c h : Λ p}

/-- A window with the chosen data. -/
abbrev Desk.Book (d : E.Desk S p τ) (c h : Λ p) :=
  E.Window (insert p S) τ d.y d.D d.b d.z c h

namespace Earn
variable (t : E.Earn B S U)

def marks (n : ℕ) := E.couple (t.y ((-1)^n)) n (t.x n)
def arch (n : ℕ) : ℝ := (ell E).period n (t.marks n)
def index (n : ℕ) := (ell E).valuation n (t.marks n) S

/-- Inventory of determinant valuations. Used for n ≥ 2. -/
def ticket (n : ℕ) (p : Primes) : ℤ :=
  padicValRat p (E.premium S n) - t.index n p

/-- Ratio of the L-value to exp(restored potential). -/
def gap (_ : E.Earn B S U) (n : ℕ) : ℝ := ratio ((ell E).pot B S) (ell E).euler n

private theorem invoice (hn : 2 ≤ n) (hi : LinearIndependent ℚ_[p] (fun i => (t.marks n i).z p))
    (g : (t.desk p n).Book c h) (hc : weight p n c ≠ 0) :
    (E.cof.shift n).Full p ∧ weight p n h ≠ 0 ∧
    t.ticket n p = (weight p n h).valuation -
      ((weight p n c * (t.desk p n).b).valuation : ℤ) := by
  rw [Desk.Book, t.desk_y, sign_nat] at g
  obtain ⟨f,m⟩ := g.invoice hc hn ((t.note n hn).peal p)
  refine ⟨(f.mp hi).1, (f.mp hi).2, (m hi).trans ?_⟩
  rw [← PadicInt.valuation_coe, ← PadicInt.valuation_coe, PadicInt.coe_mul]
  rfl

theorem called (hn : 2 ≤ n) :
    (∀ p, (E.cof.shift n).Full p ∧ LinearIndependent ℚ_[p] (fun i => (t.marks n i).z p)) ∧
    InnerProductSpace.HarmonicAt (P3.Potential.regular ((ell E).pot B S)) n ∧
    RawComputes ((ell E).charge B n) (t.gap n) ‖((ell E).euler.without S).L n‖
      (t.arch n) (t.index n) := by
  have pull (hi : ∀ p : Primes, LinearIndependent ℚ_[p] (fun i => (t.marks n i).z p)) :
      ∃ p, (E.cof.shift n).Full p := by
    obtain ⟨_,_,g⟩ := t.tight U.key U.large n
    exact ⟨_,(t.invoice hn (hi U.key) g.window (by simp)).1⟩
  have hy := t.vane _ (neg_one_pow_eq_or _ n)
  obtain ⟨h,a,e⟩ := (ell E).rawComputes n (t.marks n) hn
    (hy.couple_backed (t.note n hn).backed) ((t.note n hn).toSigned.couple_ne hn)
    pull t.here B
  exact ⟨h,a,e S t.here.2⟩

include t in
lemma full (hn : 2 ≤ n) (p : Primes) : (E.cof.shift n).Full p :=
  ((t.called hn).1 p).1

lemma regular (p : Primes) (hn : 2 ≤ n) :
    ∃ c h, (t.desk p n).Book c h ∧ weight p n c ≠ 0 :=
  (t.desk _ _).kato.regular (t.desk _ _).model (E.rigid_positive hn p) (t.full hn p)

/-- Determinant norm at a positive sample. -/
theorem price (hn : 2 ≤ n) (ht : (n : Branch p) = τ)
    (g : (t.desk p τ).Book c h) (hc : weight p n c ≠ 0) :
    ‖weight p n h‖ = rate p (t.ticket n p) * ‖weight p n c * (t.desk p τ).b‖ := by
  subst τ
  obtain ⟨_,hh,eq⟩ := t.invoice hn ((t.called hn).1 p).2 g hc
  have ne := mul_ne_zero hc (t.desk p n).kato.ne
  rw [eq, rate_sub, rate_val hh, rate_val ne,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)]

theorem nonneg (hp : p ∉ U.away) (hn : 2 ≤ n) : 0 ≤ t.ticket n p := by
  obtain ⟨e,h,g⟩ := t.tight p hp n
  rw [(t.invoice hn ((t.called hn).1 p).2 g.window (by simp)).2.2, map_one, e,
    mul_one, PadicInt.valuation_one]
  omega

/-- Quoted determinant norm at weight k, using a regular representative. -/
def Quote (p : Primes) (k : ℕ) (x : ℝ) : Prop :=
  ∃ c h, (t.desk p k).Book c h ∧ weight p k c ≠ 0 ∧
    ‖weight p k h‖ = x * ‖weight p k c * (t.desk p k).b‖

lemma positive_quote (p : Primes) (hn : 2 ≤ n) :
    t.Quote p n (rate p (t.ticket n p)) := by
  obtain ⟨c,h,g,hc⟩ := t.regular p hn
  exact ⟨_,_,g,hc,t.price hn rfl g hc⟩

variable {t} {x : ℝ}

/-- Freeze the determinant norm on a p-adic subprogression.
If x = 0, instead avoid a prescribed test value. -/
lemma Quote.pin (q : t.Quote p n x) (δ : ℝ) :
    ∃ d : ℕ, 0 < d ∧ (∃ j : ℕ, d = p.val ^ j * period p) ∧
      ∀ m, 2 ≤ n+d*m →
        rate p (t.ticket (n+d*m) p) = x ∨ x = 0 ∧ rate p (t.ticket (n+d*m) p) ≠ δ := by
  obtain ⟨c,h,g,hc,eq⟩ := q
  have hd := norm_pos_iff.mpr (mul_ne_zero hc (t.desk p n).kato.ne)
  rw [weight,Int.cast_natCast] at hc
  obtain ⟨d,hd',hj,w⟩ := near_ap ((near_point hc).and (near_test _ h (δ * ‖weight p n c * (t.desk p n).b‖)))
  refine ⟨d,hd',hj,fun m hm => ?_⟩
  obtain ⟨ht,ec,eh⟩ := w m
  have e (k : ℕ) : point p k = weight p k := by rw [weight, Int.cast_natCast]
  simp only [e] at ec eh hc
  have ne := norm_ne_zero_iff.mp (ec.trans_ne (norm_ne_zero_iff.mpr hc))
  rw [t.price hm ht g ne, eq] at eh
  rw [norm_mul,ec,← norm_mul,mul_left_inj' hd.ne',mul_eq_zero, or_iff_left hd.ne',
    ne_eq,mul_left_inj' hd.ne'] at eh
  exact eh

lemma ticket_step (t : E.Earn B S U) (p : Primes) (hn : 2 ≤ n) :
    ∃ d : ℕ, 0 < d ∧ ∀ m, t.ticket (n + d*m) p = t.ticket n p := by
  obtain ⟨d,hd,_,h⟩ := (t.positive_quote p hn).pin 0
  exact ⟨d,hd,fun m => rate_inj.mp ((h m (by omega)).resolve_right (fun a => (rate_ne _ a.1)))⟩

end Earn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
