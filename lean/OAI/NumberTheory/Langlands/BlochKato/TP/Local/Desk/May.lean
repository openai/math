module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Bound

/-! # Intrinsic divisibility -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk

variable (D : Desk) (p : Needle)

/-- Divisible by `mon p t` with lower frequency ≥ -L. Used at t ≥ 0. -/
def may (t L : ℝ) : AddSubgroup D.R :=
  (D.curb p.x L).map (AddMonoidHom.mulLeft (D.mon p t))

variable {t s L M : ℝ} {v w : D.R}

theorem mem_may : v ∈ D.may p t L ↔ ∃ u ∈ D.curb p.x L, D.mon p t * u = v :=
  Iff.rfl

theorem may_mon (t : ℝ) (h : v ∈ D.curb p.x L) : D.mon p t * v ∈ D.may p t L :=
  ⟨v,h,rfl⟩

theorem may_zero (L : ℝ) : D.may p 0 L = D.curb p.x L := by
  ext; simp [mem_may]

theorem may_mono (hs : 0 ≤ s) (hst : s ≤ t) (hl : L ≤ M) :
    D.may p t L ≤ D.may p s M := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := (D.mem_may p).mp hv
  obtain ⟨w,hw,e⟩ := D.mon_peel p hs hst
  rw [e,mul_assoc]
  exact D.may_mon p _ (D.curb_mono p.x hl (curb_mul_left (hw.curb p.x (by simp)) hu))

theorem may_le_curb (ht : 0 ≤ t) (L : ℝ) : D.may p t L ≤ D.curb p.x L := by
  rw [← D.may_zero p]
  exact D.may_mono p le_rfl ht le_rfl

variable {D p}

theorem may_mul (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : v ∈ D.may p s L) (g : w ∈ D.may p t M) :
    v*w ∈ D.may p (s+t) (L+M) := by
  obtain ⟨u,hu,rfl⟩ := (D.mem_may p).mp h
  obtain ⟨z,hz,rfl⟩ := (D.mem_may p).mp g
  obtain ⟨a,ha,e⟩ := (D.mon_add p hs ht).symm
  rw [mul_mul_mul_comm,e,mul_assoc]
  exact D.may_mon p _ (curb_mul_left (ha.ok.curb p.x (by simp)) (curb_mul hu hz))

theorem may_left (h : v ∈ D.curb p.x L) (g : w ∈ D.may p t M) :
    v*w ∈ D.may p t (L+M) := by
  obtain ⟨z,hz,rfl⟩ := (D.mem_may p).mp g
  rw [mul_left_comm]
  exact D.may_mon p _ (curb_mul h hz)

theorem may_pow (ht : 0 ≤ t) (h : v ∈ D.may p t L) (n : ℕ) :
    v^n ∈ D.may p (n*t) (n*L) := by
  induction n with
  | zero => simpa [may_zero] using D.curb_one p.x
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact may_mul (by positivity) ht ih h

theorem may_slice (ht : 0 ≤ t) (I : Band) (h : v ∈ D.may p t L) :
    D.B.slice I v ∈ D.may p t L := by
  obtain ⟨u,hu,rfl⟩ := (D.mem_may p).mp h
  rw [(D.mon_ok p ht).static.slice_mul]
  exact D.may_mon p _ (curb_slice I hu)

theorem may_part {I : Band} (ht : 0 ≤ t) (h : v ∈ D.may p t L) (hv : v ∈ D.B.part I) :
    ∃ u ∈ D.B.part I, u ∈ D.curb p.x L ∧ D.mon p t * u = v := by
  obtain ⟨u,hu,rfl⟩ := (D.mem_may p).mp h
  refine ⟨_,D.B.slice_mem_part I u,curb_slice I hu, ?_⟩
  rw [← (D.mon_ok p ht).static.slice_mul,D.B.mem_part.mp hv]

/-- If a power of v has full expected order and w too,
then the powers of v+w eventually have the expected order up to O(1). -/
theorem may_power_expand (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m)
    (hv : v ∈ D.curb p.x L) (h : v^m ∈ D.may p (m*t) (m*L))
    (hw : w ∈ D.may p t L) (k : ℕ) :
    (v+w)^(k+m) ∈ D.may p (k*t) (((k:ℝ)+m)*L) := by
  rw [add_pow]
  apply AddSubgroup.sum_mem
  intro i hi
  rw [mul_comm _ ((Nat.choose .. : ℕ) : D.R), ← nsmul_eq_mul ((k + m).choose i)]
  apply AddSubgroup.nsmul_mem
  let j := k+m-i
  have hi' : i ≤ k+m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hij : i+j = k+m := Nat.add_sub_of_le hi'
  let q := i/m
  let r := i%m
  have hi : r + m*q = i := Nat.mod_add_div i m
  have he : (r:ℝ) + m*q + j = k+m := by
    have e : r + m*q + j = k + m := by rw [hi,hij]
    exact_mod_cast e
  have hr : (r:ℝ) < m := by exact_mod_cast Nat.mod_lt i hm
  change v^i * w^j ∈ _
  rw [← hi, pow_add,pow_mul,mul_assoc]
  have g := may_left (curb_pow hv r)
    (may_mul (by positivity) (by positivity) (may_pow (by positivity) h q) (may_pow ht hw j))
  refine D.may_mono p (by positivity) ?_ ?_ g
  · calc
      _ ≤ ((m:ℝ)*q+j)*t := mul_le_mul_of_nonneg_right (by linarith only [he,hr]) ht
      _ = _ := by ring
  · apply le_of_eq
    rw [← he]
    ring

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
