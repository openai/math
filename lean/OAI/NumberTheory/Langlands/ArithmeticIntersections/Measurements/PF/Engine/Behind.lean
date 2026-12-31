module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.BlendBasic

/-!
# Costs for passing from approximate to exact blends
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine

variable {L : Type} [Finite L]

def Behind {D : ProbeData} (x y : Probe D L) (c : ℝ) :=
  x ≤ y.shift c

namespace Behind

variable {D : ProbeData} {x y z : Probe D L} {a b c : ℝ}

lemma mono (h : Behind x y a) (ha : a ≤ b) : Behind x y b :=
  le_trans h (Probe.shift_mono le_rfl (EReal.coe_le_coe ha))

lemma of_le (h : x ≤ y) (ha : 0 ≤ a) : Behind x y a :=
  le_trans h (Probe.le_shift _ (by exact_mod_cast ha))

lemma shift (h : Behind x y a) (hk : a + b ≤ c) :
    x.shift b ≤ y.shift c := by
  refine (Probe.shift_mono h le_rfl).trans ?_
  rw [Probe.shift_shift, ← EReal.coe_add]
  exact Probe.shift_mono le_rfl (by exact_mod_cast hk)

lemma cancel (h : Behind x y a) : x.shift ↑(-a) ≤ y := by
  simpa using h.shift (add_neg_cancel a).le

lemma trans (h : Behind x y a) (k : Behind y z b) : Behind x z (a+b) := by
  rw [Behind,EReal.coe_add]; exact Probe.le_shift_trans h k

lemma mul (h : Behind x y a) (z) : Behind (x*z) (y*z) a := by
  rw [Behind, ← Probe.shift_mul]
  gcongr
  exact h

end Behind

variable {N : Type} {B : Samples N} (R : Regulator B) [R.Law]


lemma draw_behind (r : Account) {x y : B.Pack L} {g : Nat.Primes → ℝ} {c : ℝ}
    (h : ∀ q ∈ r.E, ∀ i, Behind (x q i) (y q i) (g q)) (hc : ∑ q ∈ r.E, g q = r.rate * c)
    (q i) : Behind (R.draw r x q i) (R.draw r y q i) c := by
  have he := R.draw_shift r x (-c) (fun q => -g q) (by rw [Finset.sum_neg_distrib,hc,mul_neg])
  have hf := he.trans (R.draw_mono r (y := y) (fun _ hq i => (h _ hq i).cancel))
  simpa [Behind] using (Probe.shift_le_iff (-c)).mp (hf q i)

/-- `u` a normalizer per unit scale. -/
lemma approximate (r : Account) {w t : ℝ} {γ : Nat.Primes → ℝ}
    (hw : w ∈ Set.Icc 0 1) (ht : ∑ q ∈ r.E, γ q = r.rate * t)
    (q) (i : B.sample q)
    {m l : Probe (B.loc q i).D.data L} {s : B.Pack L} (cm cl : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u m' l' s',
      (B.loc q i).D.Blend (.pair _ hw) m'
        (fun b => if b then R.draw r s' q i else l') ∧
      Behind m m' (-(t*u) + cm + ε) ∧
      Behind l' l (t*u + cl + ε) ∧
      ∀ z ∈ r.E, ∀ j, Behind (s' z j) (s z j) (γ z * u + ε)) :
    (B.loc q i).D.Blend (.pair _ hw)
      (m.shift ↑(-(cm + (1-w)*cl))) (fun b => if b then R.draw r s q i else l) := by
  refine Scene.Blend.approximate fun ε he => ?_
  obtain ⟨u,m',l',s',hb,hm,hl,hs⟩ := h (min ε (r.t * ε)) (lt_min he (mul_pos r.pos he))
  have hd : Behind (R.draw r s' q i) (R.draw r s q i) (t*u + ε) :=
    draw_behind R r (fun z hz j => (hs z hz j).mono (add_le_add le_rfl (min_le_right ..)))
      (by rw [Finset.sum_add_distrib, ← Finset.sum_mul,ht, Finset.sum_const,nsmul_eq_mul]
          unfold Account.rate
          ring) q i
  have heq : -(t*u) - (1-w)*cl = (Weight.pair _ hw).bary
      (fun b => if b then -(t*u) else -(t*u)-cl) := by
    simp [Weight.pair_bary]; ring
  refine ⟨_,_,hb.shift heq,?_,?_⟩
  · rw [Probe.shift_shift,← EReal.coe_add]
    exact hm.shift (by linarith [min_le_left ε (r.t * ε)])
  · rintro (_|_)
    · exact hl.shift (b := -(t*u)-cl) (by linarith [min_le_left ε (r.t * ε)])
    · exact hd.shift (b := -(t*u)) (by linarith)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
