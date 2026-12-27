module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.Full
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Ruler


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
open Marker

namespace Ruler

variable (r : Ruler) (K : Type*) [Field K]

def sample (i : Fin r.count) : Palette K (Fin r.m) where
  band := r.zone i
  center j := ((j.val + 1 : ℕ) : K)
  order _ := r.s

variable {K}
section
variable [CharZero K]

lemma center_ne_zero (i : Fin r.count) (j : Fin r.m) :
    (r.sample K i).center j ≠ 0 := by
  unfold sample; dsimp
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

lemma valid (b : Bool) (i : Fin r.count) : (r.sample K i).Valid (r.ori b) where
  le_span := r.zone_le i b
  inj := by
    intro j k e
    exact Fin.ext (Nat.add_right_cancel ((Nat.cast_inj (R := K)).mp e))
  head_or_nonzero := fun _ => .inr (r.center_ne_zero _ _)
  nonneg := fun _ => r.s_pos.le
  total := by simp [sample, zone_length]

end

variable {S T : Type*} [Ring S] [Ring T] (O : Ops K S)

/-- First matching on a cell: interpolate from `j` times the
jet of the input projection, at each `j ∈ 1..m`. -/
def drift (b : Bool) (i : Fin r.count) : S :=
  ∑ j, (r.sample K i).term O (r.ori b) j *
    ((j.val + 1 : ℕ) • O.proj (r.ori b) (r.E i))

def tune (I : NonemptyInterval ℝ) (z : K) (b : Bool) (i : Fin r.count) : S :=
  O.repl (r.ori b) z (r.E i) * O.proj (r.ori b) (r.E i + I) * r.drift O b i

/-- Dial a scalar on interval `I`, and zero elsewhere on the
band except in a margin (`e`). Use with `I ≤ band`, `z ≠ 0`. -/
def dial (I : NonemptyInterval ℝ) (z : K) : S :=
  ∑ b : Bool, ∑ i, r.tune O I z b i

section
variable [CharZero K] {O}

lemma map_drift (h : O.Full) (f : S →+* T) (b : Bool) (i : Fin r.count) :
    f (r.drift O b i) = r.drift (O.map f) b i := by
  simp only [drift, map_sum, map_mul, map_nsmul, h.map_term (r.valid b i)]
  rfl

lemma map_tune (h : O.Full) (f : S →+* T) (I z b i) :
    f (r.tune O I z b i) = r.tune (O.map f) I z b i := by
  rw [tune, tune, map_mul, map_mul, r.map_drift h]
  rfl

lemma map_dial (h : O.Full) (f : S →+* T) (I z) :
    f (r.dial O I z) = r.dial (O.map f) I z := by
  simp [dial, r.map_tune h]

end

/-- Commutation with other pencils. -/
lemma commute_dial (I z) (x : S)
    (p : ∀ b J, Commute x (O.proj (r.ori b) J))
    (h : ∀ b c J, Commute x (O.repl (r.ori b) c J)) :
    Commute x (r.dial O I z) := by
  refine Commute.sum_right _ _ _ (fun b _ => Commute.sum_right _ _ _ fun i _ => ?_)
  refine ((h _ _ _).mul_right (p _ _)).mul_right ?_
  exact Commute.sum_right _ _ _ fun _ _ =>
    (Palette.commute_term (p _ _) (fun _ => h ..) _).mul_right (by
      rw [nsmul_eq_mul]
      exact .mul_right (Nat.cast_commute ..).symm (p _ _))

end Ruler

/-- Jump evaluation law on frequency range `B`, after rationalizing all coefficients.
`good` are allowed centers (globally integral at the sensor, or inverse integral). -/
structure JumpRule {K S : Type*} [Field K] [Ring S]
    (O : Ops K S) (label : K →+* S) (good : K → Prop) (B : NonemptyInterval ℝ) : Prop where
  nat (n : ℕ) : good n
  comm (a u z I) : Commute (label a) (O.repl u z I)
  shift {u : Ori} {I J} (hi : I ≤ u.span) (hj : J ≤ u.span)
    (hi' : I + B ≤ J) (hj' : J.length ≤ B.fst)
    (hb : 0 < B.fst) (hb' : B.fst ≤ u.aperture)
    (z) (nz : z ≠ 0) (hz : good z) :
    O.tay u z B.fst * ((O.repl u 1 J - label z) * O.proj u I) = 0

variable {K S : Type*} [Field K] [Ring S] {O : Ops K S}
  {label : K →+* S} {good : K → Prop} {B : NonemptyInterval ℝ}

namespace Ruler

variable (r : Ruler) (H : O.Laws (· ≠ 0))

include H in
lemma proj_sum : ∑ b : Bool, ∑ i, O.proj (r.ori b) (r.E i) = 1 := by
  have part (b : Bool) : ∑ i, O.proj (r.ori b) (r.E i) = O.proj (r.ori b) r.half :=
    NonemptyInterval.sum_cells _ r.count_pos _ (fun A B C _ _ h h' h'' => by
      rw [H.proj_eq, H.proj_eq, H.proj_eq, h, h', h'', add_comm, sub_add_sub_cancel])
  rw [Fintype.sum_bool, part, part, ← H.proj_flip (r.ori true)]
  let u := r.ori false
  change O.proj u (u.flipI r.half) + O.proj u r.half = 1
  rw [← H.proj_span u, H.proj_eq, H.proj_eq, H.proj_eq,
      ← r.half_flip false, sub_add_sub_cancel]
  simp [half,u]

variable (J : JumpRule O label good B)
variable (hb : B ≤ r.band) (len : B.length ≤ r.s / 2)

section
include H J hb len

/-- Shift reads as scalar through the indicated jet. -/
lemma key (b : Bool) (i : Fin r.count) (z : K) (nz : z ≠ 0) (hz : good z)
    (d : ℝ) (hd : d ≤ r.s) :
    let u := r.ori b
    let p := O.proj u (r.E i)
    O.tay u z d * (O.repl u 1 (r.E i + B) * p) =
      O.tay u z d * (label z * p) := by
  have lo : r.s ≤ B.fst := hb.1
  have hi : B.fst ≤ r.top - r.e := B.fst_le_snd.trans hb.2
  dsimp only
  rw [← sub_eq_zero, ← mul_sub, ← sub_mul, ← H.tay_absorb _ _ (hd.trans lo), mul_assoc,
    J.shift (r.E_le i b) (r.E_add_le i b hb) le_rfl ((r.E_add_length i len).trans lo)
      (r.s_pos.trans_le lo) (show B.fst ≤ r.w by linarith [r.le_w,r.e_pos,r.w_pos]) _ nz hz,
    mul_zero]

variable [CharZero K] (h : O.Full)
include h

lemma drift_eq (b : Bool) (i : Fin r.count) :
    r.drift O b i = O.repl (r.ori b) 1 (r.E i + B) * O.proj (r.ori b) (r.E i) := by
  let u := r.ori b
  let p := O.proj u (r.E i)
  let x := O.repl u 1 (r.E i + B) * p
  let P := r.sample K i
  have he : P.Interpolates O u (P.term O u) := h.interp (r.valid b i)
  have small : O.proj u (r.E i + B) * x = x := by
    unfold x
    rw [← mul_assoc, H.proj_repl (r.E_add_le i b hb) (.inr one_ne_zero)]
  have zon : O.proj u P.band * x = x := by
    change O.proj u (r.zone i) * x = x
    rw [← small, ← mul_assoc, H.proj_absorb u (r.E_add_le_zone i hb)]
  refine Eq.trans ?_ (he.reconstruct x zon)
  refine Finset.sum_congr rfl fun j _ => ?_
  have key : P.tay O u j * x = P.tay O u j * ((j.val + 1 : ℕ) • p) := by
    rw [nsmul_eq_mul, ← map_natCast label]
    exact r.key H J hb len b i _ (r.center_ne_zero i j) (J.nat _) _ le_rfl
  rw [key, ← mul_assoc, he.mul_tay]

lemma drift_supported (b : Bool) (i : Fin r.count) :
    O.proj (r.ori b) (r.E i + B) * r.drift O b i = r.drift O b i := by
  rw [r.drift_eq H J hb len h, ← mul_assoc, H.proj_repl (r.E_add_le i b hb) (.inr one_ne_zero)]

lemma tune_in {I} (hi : B ≤ I) (z : K) (nz : z ≠ 0) (hz : good z)
    (b : Bool) (i : Fin r.count) :
    r.tune O I z b i = label z * O.proj (r.ori b) (r.E i) := by
  let u := r.ori b
  have support : O.proj u (r.E i + I) * r.drift O b i = r.drift O b i := by
    rw [← r.drift_supported H J hb len h, ← mul_assoc, H.proj_absorb _ (r.E_add_mono i hi)]
  have length : (r.E i).length ≤ r.s := (r.E_len i).trans (by linarith [r.e_pos,r.e_le])
  rw [tune, mul_assoc, support, r.drift_eq H J hb len h,
    ← H.repl_tay (r.E_le i b) (.inr nz), mul_assoc, r.key H J hb len _ _ z nz hz _ length,
    ← mul_assoc, H.repl_tay (r.E_le i b) (.inr nz),
    ← mul_assoc, ← (J.comm ..).eq, mul_assoc, H.repl_proj (r.E_le i b) (.inr nz)]

lemma tune_away {I} (sep : r.Away I B) (z) (b : Bool) (i : Fin r.count) :
    r.tune O I z b i = 0 := by
  have disj : O.proj (r.ori b) (r.E i + I) * O.proj (r.ori b) (r.E i + B) = 0 :=
    (r.E_add_disj i sep).elim (H.proj_mul_zero _) (H.proj_mul_zero' _)
  rw [tune, mul_assoc, ← r.drift_supported H J hb len h,
    ← mul_assoc (O.proj ..), disj, zero_mul, mul_zero]

lemma dial_in {I} (hi : B ≤ I) (z : K) (nz : z ≠ 0) (hz : good z) :
    r.dial O I z = label z := by
  simp only [dial, r.tune_in H J hb len h hi z nz hz, ← Finset.mul_sum, r.proj_sum H, mul_one]

lemma dial_away {I} (sep : r.Away I B) (z) : r.dial O I z = 0 := by
  simp [dial, r.tune_away H J hb len h sep]

end
end Ruler

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
