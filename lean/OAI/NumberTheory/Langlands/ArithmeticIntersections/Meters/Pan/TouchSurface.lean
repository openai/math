module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PulseRestore
public import OAI.NumberTheory.Langlands.Digit.OrdinaryModel

/-!
# Rounding and unrounding the box digits
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open First Digit Real Filter Paper
open Set

namespace Pan

open ArithmeticGeometry.Langlands

variable {o : OrdFrame} {p : Nat.Primes} (r : Pan o p)

def round (n : ℕ) (u : ℝ) := (roundDepth p n.factorial r.H u:ℝ) * logP p

lemma core_lo (n) : (r.core n).lo = r.c.b.x := by
  simp [Sweep.lo,core,b]
lemma core_hi (n) : (r.core n).hi = r.c.b.y := by
  simp [Sweep.hi,core,cube,CaseData.cube]

lemma lattice_slit (n) (hp : r.good n (r.rails n)) {u}
    (hu : u ∈ Ioc r.c.b.x (r.c.b.x + logP p)) (hc : r.round n u ≤ r.cap n) :
    r.lattice n u = imageAt (r.rails n) (if u ≤ r.c.b.y then r.round n u else 0) := by
  rw [lattice,slot,slotV,readInk,slotIdeal,r.c.b.word_slit r.ι _ hu,Pi.zero_apply,pow_zero,one_mul]
  split
  · rw [← hp.ink hc, Paper.slit,round]
    erw [Measurements.Reading.slice_rat]
  rw [boxSlice,boxPair_one_left,ink_top,imageAt_zero]


lemma toll {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in o.U.f, ∀ u, r.c.b.x < u → r.round n u ≤ r.cap n ∧
      |(r.core n).h * exp (-u) - r.round n u| ≤ n.factorial * ε * exp (-u) := by
  have ht : Tendsto Nat.factorial o.U.f atTop := o.digitScale.tends
  filter_upwards [ht.eventually (eventually_roundDepth p
    (sub_lt_self r.H hε) (lt_add_of_pos_right r.H hε)),
    ht.eventually (eventually_roundDepth p (sub_lt_self r.H hε) (lt_add_of_pos_right r.H r.extra_pos))]
    with n hk hl u hu
  refine ⟨(hl u).2.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg hu.le)) (mul_nonneg (by positivity)
      (add_pos r.pos r.extra_pos).le)), ?_⟩
  change |n.factorial * r.H * _ - _| ≤ _
  unfold round
  rw [abs_le]
  constructor <;> linarith only [(hk u).1,(hk u).2]

variable [PeriodAPI] [BoxBranchAPI] [Measurements.ProfileAPI]

lemma tight {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in o.U.f,
      Digit.delta (n.factorial * ε) (r.surface n) ≤ r.lattice n ∧
      Digit.delta (n.factorial * ε) (r.lattice n) ≤ r.surface n := by
  filter_upwards [r.exposed,r.toll hε] with n hp ht
  let := r.power n
  have hu : FPeriodic (r.surface n) := fPeriodic_periodize _ _
  have hv : FPeriodic (r.lattice n) := slot_period r.ι _ r.pure _ _ _

  have ge {u} (h : u ∈ Ioc r.c.b.x (r.c.b.x + logP p)) :
      delta (n.factorial * ε) (r.surface n) u ≤ r.lattice n u ∧
      delta (n.factorial * ε) (r.lattice n) u ≤ r.surface n u := by
    obtain ⟨hc,he⟩ := ht u h.1
    rw [abs_le] at he
    unfold Digit.delta
    rw [surface,Sweep.target,r.core_lo,periodize_eq h,field_at,Sweep.sharp,r.core_lo,
      r.core_hi,r.lattice_slit n hp h hc]
    simp only [mem_Ioc,h.1,true_and]
    have hm : 0 ≤ n.factorial * ε * exp (-u) := by positivity
    split
    · exact ⟨shift_image _ hm (by linarith only [he.1]),
        shift_image _ hm (by linarith only [he.2])⟩
    exact ⟨shift_le hm,shift_le hm⟩
  constructor
  · rw [(hu.delta _).eq_period r.c.b.x, hv.eq_period r.c.b.x]
    exact periodize_mono fun _ h => (ge h).1
  rw [(hv.delta _).eq_period r.c.b.x, hu.eq_period r.c.b.x]
  exact periodize_mono fun _ h => (ge h).2

end Pan
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
