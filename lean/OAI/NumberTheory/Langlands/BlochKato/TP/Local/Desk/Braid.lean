module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Latch

/-! # The triangular nesting needed to control Taylor projections -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable {D : Desk}

abbrev RShape (D : Desk) := Shape D.B ℝ
abbrev TwinShape (D : Desk) := Shape D.B (ℝ × ℝ)

/-- Extra tests E(r,t) give simultaneous control of the input and
the tail in Taylor division. F is the order shape for the needle.
The braid at (r,s) is
`triangle(Low, fun t => F(t) ∧ E(r,t))(s)`.

Used at s the ambient x-width, so that if E is nested the split low/high
is the canonical one regardless of its extra testing strength.
The right branch always dominates F; the left branch need not impose
the common prior because that is available at (r,0) on the right. -/
def braid (x : Q) (F : RShape D) (E : TwinShape D) : TwinShape D :=
  ((Shape.unary D.B (D.top x)).change Prod.snd).joint
    ((F.change Prod.snd).meet E)

namespace Can

variable {i : ℕ} {f : Film} {c d : D.U} {x : Q} {r s : ℝ}

theorem low (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hint : Integral f) (hc : D.dress i f ≤ c - s • d) :
    Can (.unary D.B d) i f c s := by
  apply Tariff.can_of (Shape.unary_regular D.closed hd) (k := rate f)
  refine Tariff.unary hd hs hint (fun _ hr => (D.T_ok i hint hr).mono
    (smul_le_smul_of_nonneg_left ?_ hr))
  rw [D.bill_eq,← sub_add_eq_add_sub]
  exact add_le_add hc le_rfl

variable {F : RShape D} {E : TwinShape D}
variable (hf : F.Regular) (he : E.Regular)
include hf he

private theorem braid_aux {t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hint : Integral f) (hc : D.dress i f ≤ c - s • D.top x)
    (hb : Can F i f c t) (h : Can E i f c (r,t)) :
    Can (braid x F E) i f c (r,s+t) := by
  have hl := Shape.unary_regular D.closed (D.top_nonneg x)
  refine joint (hl.change Shape.rate_snd) ((hf.change Shape.rate_snd).meet he)
    hs ht ?_ (meet (change hf Shape.rate_snd ⟨hr,ht⟩ hb) h)
  exact change hl Shape.rate_snd ⟨hr, hs⟩ (low (D.top_nonneg x) hs hint hc)

/-- A move via the low branch. -/
theorem braid_low (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hint : Integral f) (hc : D.dress i f ≤ c - s • D.top x)
    (h : Can E i f c (r,0)) : Can (braid x F E) i f c (r,s) := by
  have hc' := hc.trans (sub_le_self _ (smul_nonneg hs (D.top_nonneg x)))
  simpa only [add_zero] using braid_aux hf he hr hs le_rfl hint hc
    ((base hf i hint).mono hf hc') h

/-- A move via the high branch. -/
theorem braid_high (x : Q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hint : Integral f) (hc : D.dress i f ≤ c) (hb : Can F i f c s)
    (h : Can E i f c (r,s)) : Can (braid x F E) i f c (r,s) := by
  simpa only [zero_add] using braid_aux (x := x) hf he hr le_rfl hs hint
    (by simpa using hc) hb h

/-- Generate x. The extra shape keeps track of the gain separately
for the high graph term and its complement. -/
theorem braid_X {p : Needle} (hb : (braid p.x F E).Regular)
    (hr : 0 ≤ r)
    (hc : D.dress p.i p.z ≤ (p.n:ℝ) • c - (p.n:ℝ) • D.top p.x)
    (hp : Can F p.i p.f ((p.n:ℝ) • c) p.n)
    (h : Can E p.i p.f ((p.n:ℝ) • c) (p.n*r,p.n))
    (hz : Can E p.i p.z ((p.n:ℝ) • c) (p.n*r,0)) :
    Can (braid p.x F E) p.i (X p.x.2) c (r,1) := by
  apply root hb p.pos (integral_X _)
  rw [show (p.n:ℝ) • (r,(1:ℝ)) = (p.n*r,(p.n:ℝ)) by ext <;> simp]
  rw [show X p.x.2 ^ p.n = p.f + p.z from (sub_add_cancel _ _).symm]
  have hu := mul_nonneg p.np.le hr
  apply add hb _ (braid_low hf he hu p.np.le p.good hc hz)
  exact braid_high hf he p.x hu p.np.le p.int
    (le_sup_left.trans ((D.dress_both p).trans (le_sub_iff_add_le'.mp hc))) hp h

end Can
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
