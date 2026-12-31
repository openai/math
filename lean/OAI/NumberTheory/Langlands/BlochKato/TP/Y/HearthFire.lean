module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Blaze
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fare
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Plain
import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Discount.DiscountLemmas
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeAct

/-!
# Independence from lamp geometry and passive estimates

Assemble separation and iterative descent for an orthogonal roster.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Shape Cap

def surcharge (n : ℕ) : ℝ := 10^n * 100000 + 64*n

lemma surcharge_ge (n : ℕ) : 2 ≤ surcharge n := by
  have : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
  unfold surcharge
  linarith

private lemma price (p : Fare) (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    n * (2 * (h*p.price)) ≤ surcharge n*h * (1+Real.log p.m)/p.H := by
  have hl : (0:ℝ) ≤ 1 + Real.log p.m := add_nonneg zero_le_one p.log_nonneg
  calc
    _ = (64*n) * h * 1/p.H := by rw [Fare.price]; ring
    _ ≤ (64*n) * h * (1+Real.log p.m)/p.H := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p.log_nonneg) (by positivity)) p.Hpos.le
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hh) hl) p.Hpos.le

private lemma loss (p : Fare) (n : ℕ) {h b : ℝ} (hh : 1 ≤ h) (hb : 1 ≤ b) (r : ℝ) :
    100 * ((2*b^2+1) * (10 * (10^n * (30*p.loss) + (r/p.m)^2))) ≤
      surcharge n*h * b^2 * (p.H^64 * (p.T/p.m)^2 + (r/p.m)^2) := by
  set f := p.H^64 * (p.T/p.m)^2
  set q := (r/p.m)^2
  have fg : 0 ≤ f := by unfold f; positivity
  have qg : 0 ≤ q := by unfold q; positivity
  have e : p.loss = f := by
    rw [Fare.loss, mul_div_assoc,mul_pow, ← pow_mul]
  have : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
  rw [e]
  calc
    _ ≤ 100 * ((3*b^2) * (10 * (10^n * (30*f) + (10^n*30)*q))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl ?_) (by norm_num)) (mul_nonneg (by norm_num)
          (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by norm_num) fg)) qg))
        (by positivity)) (by norm_num)
      · linarith [one_le_pow₀ (n := 2) hb]
      · exact le_mul_of_one_le_left qg (by linarith)
    _ = (10^n*90000)*1 * b^2 * (f+q) := by ring
    _ ≤ _ := by
      have s : 0 ≤ surcharge n := by linarith [surcharge_ge n]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul ?_ hh zero_le_one s) (sq_nonneg _)) (add_nonneg fg qg)
      unfold surcharge
      linarith

variable {R U ι : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
  [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable [Algebra K0 R] [Quartic] [Package] {B : Budget R U} [B.Scalar]

namespace Hearth

variable [Fintype ι] {M g a b k : ℕ} [NeZero M]
  {l : Lamp B ι} {d L u pin : U} {h G : ℝ}

private theorem fire (hh : Hearth M l d L u pin h)
    (o : Optic ι g 64 k (surcharge (Fintype.card ι)) h G)
    (p : Fare) (hm : p.m = M) (hb : 0 < b) {r : ℝ} (hr : 0 < r)
    (ok : surcharge (Fintype.card ι)*h * (b : ℝ)^2 *
      (p.H ^ 64 * (p.T/M)^2 + (r/M)^2) ≤ o.notch.δ/2)
    {z : ι → Label B.Trunc ℤ} {y : ι → Pulse B (J M)} {w : Pulse B (J M)}
    (hw : w ∈ B.pulse (J M) 0)
    (low : B.Gauge d r ((∑ i, y i) - w))
    (hy : ∀ i, (unary B (h • pin)).Discount d L u (30*p.loss) (y i)
      (zap (z i) (l.beam i ((a:ℚ)/M)))) :
    ∃ y : Label B.Trunc (J M), Label.Meas (dark B) y ∧
      l.Bright o.s o.notch.δ ((b:ℚ) * a/M) z y := by

  have hf : 0 ≤ 30*p.loss := mul_nonneg (by norm_num) (sq_nonneg _)
  have f : (0:ℝ) ≤ 10^Fintype.card ι*(30*p.loss) := mul_nonneg (by positivity) hf
  have sum := Discount.sum hh.nice hh.aux hh.spare hf
    (fun i (_ : i ∈ Finset.univ) => hy i)
  rw [Finset.card_univ] at sum
  have err := Discount.of_gauge hh.nice (a := u) hh.spare hr low
  have nonneg := add_nonneg f (sq_nonneg (r/M))
  have add := Discount.add hh.nice hh.aux hh.spare nonneg
    (sum.mono hh.nice hh.spare le_rfl (le_add_of_nonneg_right (sq_nonneg _)))
    (err.mono hh.nice hh.spare le_rfl (le_add_of_nonneg_left f))
  rw [neg_sub,add_sub_cancel,add_zero] at add
  have pos := mul_nonneg (by norm_num : (0:ℝ) ≤ 10) nonneg
  rw [mul_div_assoc,← nsmul_eq_mul]
  rw [← hm] at ok
  refine hh.light _ o.notch.pos.le (le_trans o.notch.le (by norm_num)) o.deep
    (nsmul_mem hw b)
    ?_ ((loss p _ hh.high (by exact_mod_cast hb : (1:ℝ) ≤ b) r).trans ok) ?_
  · rw [hm]; exact mul_nonneg (by positivity) pos
  · rw [hm]
    simp only [map_nsmul, ← Finset.smul_sum]
    exact add.nsmul hh.nice hh.aux hh.spare pos b

variable (E : Point) [Module E.R R] [SMulCommClass K0 E.R R]
  [B.toSpectrum.Resonates E] [B.FiniteLength E] [IsReduced R]

theorem descend (hh : Hearth M l d L u pin h)
    (o : Optic ι g 64 k (surcharge (Fintype.card ι)) h G)
    (hg : 2 ≤ g) (hk : 1 + Fintype.card ι * 5 ≤ k)
    (hG : 1 ≤ G) (hM : 2 ≤ M) (ha : 0 < a) (hak : G * (1+Real.log M)^k ≤ a)
    (vision : Vision B) (cheap : Lamp.Cheap E B (o.s.ceiling • l.fee) g o.notch.δ)
    {F A : ℝ} (hf : 1 ≤ F) (hfA : F ≤ A) (hA : a*A ≤ M)
    {t : ι → Pulse B (ZMod M)} (ht : ∀ i, B.Bounded 0 A (t i))
    {w : Pulse B (J M)} (hw : w ∈ B.slot E (J M) 0)
    {y : ι → Pulse B (J M)} (low : B.Gauge d (a*F/G) ((∑ i, y i) - w))
    (bid : ∀ (p : Fare), p.m = M → ∀ (m : E.M) (i : ι) (z : Label B.Trunc ℤ),
      Label.Meas (B.ear 0) z → (∀ s, |(z s : ℝ)| ≤ p.T) →
      Color.intOf B.quiet M z = m • t i →
      E.Force (2*(h*p.price)) (fun n => (unary B (h • pin)).Discount d L u
        (30*p.loss) (n • m • y i) (zap (Label.act E n z) (l.beam i ((a:ℚ)/M))))) :

    E.Force (k * (1 + Real.log (A/F) / Real.log g))
      (fun m => ∀ i, B.Bounded 0 F (m • t i)) := by
  have hc := hh.nice.costs_closed
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hw' : 1 ≤ 1+Real.log M := le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hm]))
  unfold Budget.Bounded at ht ⊢
  rw [← dark_eq hc] at ht ⊢
  refine o.descend hg hk hG hw' ha hak hf hfA hA vision cheap ht ?_
  intro T H b hT hH hb ok m x meas tiny rep
  let p : Fare := ⟨M,T,H,hm,hT,hH⟩
  rw [dark_eq hc] at meas
  have all := Point.Force.pi (fun i => bid p rfl m i (x i) (meas i) (tiny i) (rep i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  refine (all.mono (price p _ (zero_le_one.trans hh.high))).imp fun n got => ?_
  let W := B.slot E (J M) 0
  refine hh.fire o p rfl hb ?_ ok ((Budget.mem_slot hc).mp
    (W.smul_mem (E.of n) (W.smul_mem (E.of m) hw))) ?_ got
  · exact div_pos (mul_pos (by exact_mod_cast ha) (zero_lt_one.trans_le hf))
      (zero_lt_one.trans_le hG)
  · have := (low.act E hc m).act E hc n
    simp only [smul_sub,Finset.smul_sum] at this
    exact this

end Hearth

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
