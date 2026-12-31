module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Compass

/-!
# Setting a voyage
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands.ArithmeticIntersections Arith Filter
open scoped NumberTheory.Langlands.Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


namespace Banks

variable {tr : Trip} {L : ℝ} (k : Banks tr L)

def beach (i : ℕ) := k.low.shift (k.step i)
def berthWidth (n : ℕ) := k.high.mass + n * k.low.mass

lemma mass (i) : (k.beach i).mass = k.low.mass := by simp [beach, Box.shift, Box.mass]

lemma far_moment : Tendsto (fun i => (k.beach i).moment) tr.u.f (𝓝 0) := by
  simp only [beach, Box.shift, Box.moment, FBand.moment, FBand.lower, FBand.upper,
    FBand.shift, Real.exp_add, ← sub_mul, ← mul_assoc]
  have g := (Real.tendsto_exp_atBot.comp k.far).const_mul k.low.moment
  rwa [mul_zero] at g

lemma deeper (a : Box L) : ∀ᶠ i in tr.u.f, Apart a (k.beach i) := by
  filter_upwards [k.far.eventually (eventually_le_atBot (a.band.lo - k.low.band.hi))]
    with i hi
  exact Disjoint.symm (apart_left (le_sub_iff_add_le'.mp hi))

variable {n : ℕ}
lemma high_fit (hn : 0 < n) : k.high.mass < k.berthWidth n :=
  lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hn) k.low.mass_pos)
lemma low_fit (hn : 0 < n) : k.low.mass ≤ k.berthWidth n := by
  have e : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold berthWidth
  nlinarith [k.low.mass_pos, k.high.mass_pos]

variable [R.Coherent] {S : Scalar R} {P : PrimePlaces R} {t : Tape P L}
variable (h : Yard S t)
include h

lemma cheap {w : ℝ} (hw : k.low.mass ≤ w) :
    Cheap tr.u.f (fun i => gate t w (k.beach i)) := by
  obtain ⟨C, price⟩ := h.valid.price
  let overhead := C * k.low.age * Real.log (2 / k.low.band.len)
  have zero := (k.far_moment.const_mul t.mult).mul_const (w + overhead)
  rw [mul_zero, zero_mul] at zero
  refine ⟨.of_forall fun _ => paid_gate .., squeeze_zero
    (fun _ => fee_nn (h.valid.neutral (k.low.mass_pos.le.trans hw)) _) ?_ zero⟩
  intro i
  apply (h.fee_bound ((k.mass i).trans_le hw)).trans
  refine (price _ _).trans ?_
  simp [overhead, beach, Box.shift]

def voyage [Freight P] (hp : P.Valid) (hn : 0 < n) : Voyage S P tr where
  toSlot := h.station (k.high_fit hn)
  n := n
  r i := gate t _ (k.beach i)
  cheap := k.cheap h (k.low_fit hn)
  leakage := h.leakage hp tr (k.high.mass_pos.le.trans (k.high_fit hn).le)
    k.high k.beach k.reach
  space f hf := by
    filter_upwards [
      hf (fun i j => Apart (k.beach i) (k.beach j)) (fun _ _ g => Disjoint.symm g)
        (fun _ => k.deeper _),
      eventually_all.mpr fun a => (f.pull a).tendsto.eventually (k.deeper k.high)
    ] with j pair g
    exact h.bays k.high _ pair g (by simp [mass, berthWidth])

end Banks

variable [R.Coherent] {S : Scalar R} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

lemma Yard.sailing [Freight P] {tr : Trip} (h : Yard S t) (hp : P.Valid)
    (c : Compass tr L) : Sailing S P tr := by
  intro ε he D
  obtain ⟨k, ok⟩ := c.banks he
  obtain ⟨C, price⟩ := h.valid.price
  let mark := k.high.mass * (tr.m * (1+ε)) - k.high.moment * k.low.mass
  let d := C * k.high.age * Real.log (2 / k.high.band.len)
  let bill := k.high.moment * (k.high.mass + d)
  obtain ⟨n, gt⟩ := exists_nat_gt (max 0 (max (D / tr.m) (bill / mark)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ tr.pos, div_lt_iff₀ (sub_pos.mpr ok)] at gt
  obtain ⟨hn, large, cheap⟩ := gt
  have nn : 0 < n := by exact_mod_cast hn
  let w := k.berthWidth n
  refine ⟨k.voyage h hp nn, large, (h.fee_bound (k.high_fit nn).le).trans ?_⟩
  change _ ≤ slack (gate t w k.high) * (n * tr.m * _)
  rw [h.size (k.high_fit nn).le]
  apply (price _ _).trans
  rw [mul_assoc t.mult, mul_assoc t.mult]
  apply mul_le_mul_of_nonneg_left _ h.valid.mult_pos.le
  change k.high.moment * (k.high.mass + n * k.low.mass + d) ≤ _
  dsimp only [bill, mark] at cheap
  linarith only [cheap]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
