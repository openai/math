module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HS
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HT
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Time cues and notches

A cue locates seam support near a time. A notch links to a reference cue
time by an integral number of periods at a (possibly moving) prime.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]

/-- Moving prime, avoiding S and within the QP range. -/
structure Tick (S : Finset (Place ℚ)) (q : RowSeq I Nat.Primes) : Prop where
  outside : ∀ᶠ n in uf.f, ∀ i, (FinPlace.ratEquiv.symm (q n i)).toPlace ∉ S
  qp : RowQP (fun n i => ((q n i).val : ℝ))

/-- Support near the cue time. -/
def Cue (E : HS I K) (c : HT I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, ∀ z, reps E n i z ≠ 0 → |z.1.toAdd - reps c n i| ≤ 0.8

/-- Cue difference an integral number of periods. -/
def NotchGap (d c : HT I) (q : RowSeq I Nat.Primes) (j : RowSeq I ℕ) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, reps d n i =
    reps c n i + (j n i : ℝ) * Real.log (q n i).val

def Notch (E : HS I K) (c : HT I) (q : RowSeq I Nat.Primes) (j : RowSeq I ℕ) : Prop :=
  ∃ d, Cue E d ∧ NotchGap d c q j

def Follows (E F : HS I K) (q : RowSeq I Nat.Primes) (j : RowSeq I ℕ) : Prop :=
  ∃ c, Cue F c ∧ Notch E c q j

variable {S : Finset (Place ℚ)} {q : RowSeq I Nat.Primes} {j : RowSeq I ℕ}
variable {E F : HS I K} {c d : HT I}

namespace Slices

@[scoped ultra_rule] lemma reel_cue {e f} (he : Draw E e) (hc : Draw c f) :
    Cue (reel he) (reel hc) ↔
      ∀ᶠ n in uf.f, ∀ i, ∀ z, e n i z ≠ 0 → |z.1.toAdd - f n i| ≤ 0.8 := by
  change Cue E c ↔ _
  unfold Cue
  apply eventually_congr
  filter_upwards [he.eventually, hc.eventually] with _ he hc
  exact forall_congr' fun i => by rw [he i, hc i]

@[scoped ultra_rule] lemma reel_notchGap {f g} (hd : Draw d f) (hc : Draw c g) :
    NotchGap (reel hd) (reel hc) q j ↔
      ∀ᶠ n in uf.f, ∀ i, f n i = g n i + (j n i : ℝ) * Real.log (q n i).val := by
  change NotchGap d c q j ↔ _
  unfold NotchGap
  apply eventually_congr
  filter_upwards [hd.eventually, hc.eventually] with _ hd hc
  exact forall_congr' fun i => by rw [hd i, hc i]

end Slices

lemma Cue.turn (h : Cue E c) : Cue (turn E) (-c) := by
  ultra [h] with n h i
  intro z hz
  change (reps E n i).flip z ≠ 0 at hz
  rw [Seam.flip_apply] at hz
  have g := h i z⁻¹ (right_ne_zero_of_mul hz)
  change |-z.1.toAdd - _| ≤ _ at g
  rwa [← abs_neg, neg_sub', neg_neg]

lemma NotchGap.neg_swap (h : NotchGap d c q j) : NotchGap (-c) (-d) q j := by
  ultra [h] with n h i
  rw [h i]
  abel

lemma Follows.turn_swap (h : Follows E F q j) : Follows (turn F) (turn E) q j := by
  obtain ⟨c,hc,d,hd,h⟩ := h
  exact ⟨-d, hd.turn, -c, hc.turn, h.neg_swap⟩

lemma NotchGap.fit (h : NotchGap d c q j) :
    TimeFit (fun n i => (j n i : ℝ) * Real.log (q n i).val) := by
  refine (d.fit.add c.fit.neg).congr ?_
  filter_upwards [h] with n hn i
  rw [hn i]
  abel

lemma NotchGap.qp (h : NotchGap d c q j) :
    RowQP (fun n i => ((q n i).val : ℝ) ^ j n i) := by
  apply h.fit.exponential.congr
  refine .of_forall fun n i => ?_
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (q n i).property.pos)]

lemma Notch.qp (h : Notch E c q j) : RowQP (fun n i => ((q n i).val : ℝ) ^ j n i) :=
  h.choose_spec.2.qp

lemma Follows.qp (h : Follows E F q j) : RowQP (fun n i => ((q n i).val : ℝ) ^ j n i) :=
  h.choose_spec.2.qp

lemma Tick.fit (h : Tick S q) : TimeFit (fun n i => Real.log (q n i).val) := by
  apply h.qp.congr
  refine .of_forall fun n i => ?_
  have hq : (1 : ℝ) ≤ (q n i).val := by exact_mod_cast (q n i).property.pos
  rw [abs_of_nonneg (Real.log_nonneg hq), Real.exp_log (zero_lt_one.trans_le hq)]

lemma Follows.support (h : Follows E F q j) :
    ∀ᶠ n in uf.f, ∀ i, ∀ z, reps E n i z ≠ 0 → ∀ w, reps F n i w ≠ 0 →
      |(z.1.toAdd - w.1.toAdd) - j n i * Real.log (q n i).val| ≤ 1.6 := by
  obtain ⟨c,hc,d,hd,g⟩ := h
  filter_upwards [hd,hc,g] with n hd hc g i z hz w hw
  have h₁ := abs_le.mp (hd i z hz)
  have h₂ := abs_le.mp (hc i w hw)
  rw [g i] at h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma Follows.contact (h : Follows E F q j) :
    ∀ᶠ n in uf.f, ∀ i, 1.6 < Real.log (q n i).val →
      ∀ z, reps E n i z ≠ 0 → ∀ w, reps F n i w ≠ 0 → ∀ k : ℤ,
      z.1.toAdd - w.1.toAdd = k * Real.log (q n i).val → k = j n i := by
  filter_upwards [h.support] with n hn i hq z hz w hw k hk
  have hh := hn i z hz w hw
  have hp : 0 < Real.log (q n i).val := by linarith
  rw [hk, ← sub_mul, abs_mul, abs_of_pos hp] at hh
  have hr : |(k : ℝ) - j n i| < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    exact (hh.trans_lt hq).trans_le (one_mul _).ge
  have hz : |k - j n i| < 1 := by exact_mod_cast hr
  rw [abs_lt] at hz
  omega

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
