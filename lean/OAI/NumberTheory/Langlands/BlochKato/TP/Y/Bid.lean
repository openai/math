module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Zap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Plain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.DiscountLemmas

/-!
# Combining passive bids

A common integer input label; as the actor expression varies,
all the coupons have the *same* substitution applied to the label.
Thus cancellations survive.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Shape Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [Algebra K0 R] [Quartic] [Package] {B : Budget R U}
variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable {M : ℕ}

def Bid (X : Shape B ℝ) (a L : U) (t : Label B.Trunc ℤ) (price fee : ℝ)
    (x : Pulse B (J M)) (s : Line B.Trunc) : Prop :=
  0 ≤ fee ∧ E.Force price
    (fun g => X.Discount 0 L a fee (g • x) (zap (Label.act E g t) s))

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {E} {X : Shape B ℝ} {a L : U} {t : Label B.Trunc ℤ}
  {c d f k : ℝ} {x y : Pulse B (J M)} {s u : Line B.Trunc}

namespace Bid

variable (hr : X.Regular) (hL : 0 ≤ L) (ha : 0 ≤ a)
include hr hL

theorem collect (bid : Bid E X a L t c f x s)
    {D : U} (h : 0 ≤ D) :
    E.Force c (fun g => X.Discount D L a f (g • x) (zap (Label.act E g t) s)) :=
  bid.2.imp fun _ h0 => h0.mono hr hL h le_rfl

theorem mono (bid : Bid E X a L t c f x s) (price : c ≤ d) (fee : f ≤ k) :
    Bid E X a L t d k x s :=
  ⟨bid.1.trans fee, (bid.2.mono price).imp fun _ h => h.mono hr hL le_rfl fee⟩

include ha

theorem of_blank (bid : Bid E (sharp B) 0 a t c f x s) :
    Bid E X a L t c f x s :=
  ⟨bid.1,bid.2.imp fun _ h => h.of_blank hr ha hL bid.1⟩

theorem zero_actor (bid : Bid E X a L t c f x 0) {D : U}
    (v : ℝ) (hv : 0 ≤ v) (hd : 0 ≤ D+v • a) (le : f ≤ k) :
    E.Force c (fun g => X.Discount D L a k (g • x) 0) :=
  bid.2.imp fun _ h => by
    rw [map_zero] at h
    exact (h.baseline hr ha v hv hd).mono hr hL le_rfl le

variable [B.Scalar]

theorem sub (bx : Bid E X a L t c f x s) (by' : Bid E X a L t d f y u) :
    Bid E X a L t (c+d) (30*f) (x-y) (s-u) := by
  refine ⟨mul_nonneg (by norm_num) bx.1,
    (bx.2.and by'.2).imp fun g ⟨hx,hy⟩ => ?_⟩
  rw [smul_sub,map_sub]
  exact hx.sub hr ha hL bx.1 hy

theorem zsmul (bx : Bid E X a L t c f x s)
    {m : ℤ} {r : ℝ} (h : |(m:ℝ)| ≤ r) (large : 1 ≤ r) :
    Bid E X a L t c ((3*r^2)*f) (m • x) (m • s) := by
  refine ⟨mul_nonneg (by positivity) bx.1,bx.2.imp fun g hx => ?_⟩
  rw [smul_comm g m,map_zsmul]
  have : (m:ℝ)^2 ≤ r^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have : 2*(m:ℝ)^2+1 ≤ 3*r^2 := by linarith [one_le_pow₀ (n := 2) large]
  exact (hx.zsmul hr ha hL bx.1 m).mono hr hL le_rfl
    (mul_le_mul_of_nonneg_right this bx.1)

theorem nsmul (bx : Bid E X a L t c f x s) {m : ℕ} (h : 0 < m) :
    Bid E X a L t c ((3*(m:ℝ)^2)*f) (m • x) (m • s) := by
  simpa using bx.zsmul hr hL ha (show |((↑m:ℤ):ℝ)| ≤ m by simp)
    (by exact_mod_cast h)

theorem sum {ι : Type} [Fintype ι] {x : ι → Pulse B (J M)} {s : ι → Line B.Trunc}
    (hf : 0 ≤ f) (bid : ∀ i, Bid E X a L t c f (x i) (s i)) :
    Bid E X a L t (Fintype.card ι * c) (10^Fintype.card ι * f)
      (∑ i, x i) (∑ i, s i) := by
  have all := Point.Force.pi (fun i => (bid i).2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  refine ⟨by positivity, all.imp fun g got => ?_⟩
  rw [Finset.smul_sum,map_sum,← Finset.card_univ]
  exact Discount.sum hr ha hL hf (fun i _ => got i)

end Bid

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
