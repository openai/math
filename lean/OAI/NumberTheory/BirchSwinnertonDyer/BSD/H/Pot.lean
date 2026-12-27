module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Install

@[expose] public section
noncomputable section

/-!
Economics of an installation at a sufficiently large entropy price.
Activation minus nominal mass can be eliminated exactly, via install
entropy cost. Therefore we can estimate relative to full activity even
when using sharp archimedean certificates and/or probe credits.

On octaves we get a particularly simple normalization: if log-radius
is u, buffer h, probe credit c, then the height charge at full activation
is (h + (u−c)/2)/left, while entropy loss allowance is log 2. We need slightly
**fatter** octaves (strictly interior exactly-octave shell), handled by
continuity only on the estimate; no sensor limit has to be taken.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

namespace Packet

/-- Nominal fee for one reading, at full activity. -/
def flat (a P v h : ℝ) (I : Band) :=
  a * (v * I.mass + h / I.a) + P * I.len

end Packet

namespace Stock

open Packet
variable {F A B : Type} [Field F] [NumberField F] [Places F]

def pot (X : Stock F A) (e : Axis) (a P : ℝ) :=
  a * X.height - P * X.entropy e.val

variable (X : Stock F A) (f : A → B) (s : Sensor F B)

private lemma absorb {fee m α β r L E : ℝ}
    (hr : 0 ≤ r) (hm : α ≤ β) (hp : β ≤ m) (pos : 0 < L)
    (h : L * (m - α) ≤ E) :
    fee * (if 0 ≤ fee then β else α) - r * α ≤
      (fee-r) * m + ((|fee|+r)/L)*E := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (by positivity)))
  rw [← mul_assoc,div_mul_cancel₀ _ pos.ne']
  split
  · rename_i hn
    rw [abs_of_nonneg hn]
    nlinarith
  · rw [abs_of_neg (by linarith)]
    exact le_of_eq (by ring)

/-- Install cost may be compared to nominal fees when entropy
loss is sufficiently heavily priced. The height estimate takes
height gain credits `c i` per unit activation. -/
lemma pot_install (r : X.Ready s.axis) {a P : ℝ} (ha : 0 ≤ a)
    (c : s.I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (ht : (X.install f s).height ≤ X.height + s.charge (X.installTariff f s) -
        ∑ i, c i * s.actMinus (X.installTariff f s) i)
    (hp : a * (∑ i, (|s.fee i|+c i)/(s.band i).a) ≤ P) :
    (X.install f s).pot s.axis a P ≤
      X.pot s.axis a P + ∑ i, flat a P (s.fee i - c i) (arch (s.cert.v i)) (s.band i) := by
  let E := (∑ i, (s.band i).len) -
    (X.entropy s.axis.val - (X.install f s).entropy s.axis.val)
  have ee : 0 ≤ E := sub_nonneg.mpr (X.entropy_install f s r)
  let H i := (s.fee i - c i) * (s.band i).mass + s.slack i
  have adm := X.install_adm f s
  have dif : (X.install f s).height - X.height ≤ (∑ i, H i) +
      (∑ i, (|s.fee i|+c i)/(s.band i).a) * E := by
    rw [add_sub_assoc,add_comm, ← sub_le_iff_le_add] at ht
    apply ht.trans
    rw [Sensor.charge,← Finset.sum_sub_distrib,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [H]
    rw [add_sub_right_comm,add_right_comm _ (s.slack i) (_ * E)]
    apply add_le_add _ le_rfl
    exact absorb (hc i) (adm.actMinus_le i) (adm.actPlus_le i) (s.band i).pos
      (le_sub_comm.mp (X.entropy_install_a f s r i))
  have b : a*((X.install f s).height - X.height) ≤ a*(∑ i, H i) + P*E := by
    apply (mul_le_mul_of_nonneg_left dif ha).trans
    rw [mul_add,← mul_assoc _ _ E]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp ee)
  change _ ≤ _ + ∑ i, (a * H i + P * (s.band i).len)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  dsimp only [E] at b
  unfold pot
  linarith only [b]

end Stock

namespace Packet

open Filter Topology Real

/-- A band with a bit of room in the octave, still at octave cost.
Parameters: a scale, P price, v adjusted log-radius (net of credit),
h buffer, L left, ε tolerance. -/
structure Fat (a P v h L ε : ℝ) (I : Band) : Prop where
  left : L ≤ I.a
  wide : 2 * I.a < I.b
  cost : flat a P v h I ≤ a * ((h + v/2) / L) + P * log 2 + ε

variable (a P v h : ℝ) {L ε : ℝ}

private def term (x y : ℝ) :=
  a * (v * (1/x - 1/y) + h/x) + P * log (y/x)

private lemma near_cost (hp : 0 < L) (he : 0 < ε) (k : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), term a P v h (L+k*t) (2*L+3*t)
      ≤ a * ((h+v/2)/L) + P * log 2 + ε := by
  have ct : ContinuousAt (fun t => term a P v h (L+k*t) (2*L+3*t)) 0 := by
    unfold term
    fun_prop (disch := simp only [mul_zero,add_zero]; positivity)
  refine ct.continuousWithinAt.tendsto.eventually (eventually_le_nhds ?_)
  simp only [term,mul_zero,add_zero,mul_div_cancel_right₀ _ hp.ne']
  rw [show v * (1/L - 1/(2*L)) + h/L = (h + v/2)/L from by field_simp; ring]
  exact lt_add_of_pos_right _ he

lemma fat (hp : 0 < L) (he : 0 < ε) :
    ∃ I, Fat a P v h L ε I ∧ I.a = L := by
  obtain ⟨t,c,ht⟩ := ((near_cost a P v h hp he 0).and self_mem_nhdsWithin).exists
  change 0 < t at ht
  rw [zero_mul,add_zero] at c
  exact ⟨⟨L,2*L+3*t,hp,by linarith⟩, ⟨le_rfl,by dsimp; linarith,c⟩,rfl⟩

lemma fat_inner (I : Band) (left : I.a = L) (wide : 2 * I.a < I.b) (he : 0 < ε) :
    ∃ J, Fat a P v h L ε J ∧ J.inside I := by
  subst L
  have hp := I.pos
  obtain ⟨t,c,ht⟩ := ((near_cost a P v h hp he 1).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT
      (show 0 < (I.b-2*I.a)/3 from by linarith)))).exists
  obtain ⟨lo,hi⟩ := ht
  rw [one_mul] at c
  exact ⟨⟨I.a+t,2*I.a+3*t,by linarith,by linarith⟩,
    ⟨by dsimp; linarith,by dsimp; linarith,c⟩,
    by constructor <;> dsimp <;> linarith⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
